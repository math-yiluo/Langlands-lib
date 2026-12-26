import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.LocalExponential.SpectralChart
import Langlands.Endoscopy.Weighted.LocalExponential.LocalRadius
import Langlands.Endoscopy.Weighted.LocalExponential.Residue
import Langlands.Endoscopy.Weighted.WeightTwoDescent
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.Endoscopy.LieKernel.WeylLinear
import Langlands.Endoscopy.LieKernel.WeylSplit
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # The Cartan and the torus of a regular point of a rational Lie algebra

For a regular point `x` of the rational Lie algebra of an affine group scheme over a
nonarchimedean local field of characteristic zero, the torus of `x` fixes the Cartan of `x`
pointwise, the vectors fixed by the torus are exactly the Cartan, and the Cartan is orthogonal,
for every invariant form, to the range of `ad x`. The last two facts come from a scaled limit of
the adjoint action of `p ^ n`-th powers of a Lie exponential of a small multiple of `x`. -/

noncomputable section

open private Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart from
  Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

namespace Langlands.Endoscopy.LieKernel.WeylCartanFacts

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction
open Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
open scoped Langlands.Endoscopy.LieKernel.Instances Matrix

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- For a fixed square matrix `M` over the local field and all sufficiently small scalars `s`,
a sum of the exponential series of `s • M` has the scaled power limit `s • M`. -/
theorem matrix_scaled_limit {d : ℕ} (M : Matrix (Fin d) (Fin d) F) :
    ∀ᶠ s in 𝓝 (0 : F), ∀ Y : Matrix (Fin d) (Fin d) F,
      HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • (s • M) ^ m) Y →
      Tendsto (fun n : ℕ => ((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
        (Y ^ (CharZeroLocalField.residueChar F ^ n) - 1)) atTop (𝓝 (s • M)) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  obtain ⟨R, hr, hr1, hrp⟩ := LocalExp.exists_radius F
  have hp := LocalExp.residue_norm_lt_one F
  have hf := LocalExp.factorial_bound (LocalExp.norm_nat_lt_one hp) hr hr1.le hrp
  let f : Matrix (Fin d) (Fin d) F →ₐ[F] ((Fin d → F) →L[F] (Fin d → F)) :=
    { toFun := fun N => LinearMap.toContinuousLinearMap (Matrix.toLin' N)
      map_one' := ContinuousLinearMap.ext fun v => by simp
      map_mul' := fun a b => ContinuousLinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]
      map_zero' := ContinuousLinearMap.ext fun v => by simp
      map_add' := fun a b => ContinuousLinearMap.ext fun v => by simp
      commutes' := fun c => ContinuousLinearMap.ext fun v => by
        simp [Algebra.algebraMap_eq_smul_one] }
  have hfi : Function.Injective f := by
    intro a b h
    have h' : Matrix.toLin' a = Matrix.toLin' b :=
      LinearMap.toContinuousLinearMap.injective h
    exact Matrix.toLin'.injective h'
  have hc : Continuous fun s : F => ‖f (s • M)‖ := by
    have he : (fun s : F => ‖f (s • M)‖) = fun s => ‖s‖ * ‖f M‖ := by
      funext s
      rw [map_smul, norm_smul]
    rw [he]
    exact continuous_norm.mul continuous_const
  have hU : {s : F | ‖f (s • M)‖ < R} ∈ 𝓝 (0 : F) :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      rw [Set.mem_ofPred_eq, zero_smul, map_zero, norm_zero]
      exact hr)
  filter_upwards [hU] with s hs Y hY
  obtain ⟨y, hy, hlim⟩ := LocalExp.forward_chart hr hr1.le hf hp f hfi hs
  rw [hY.unique hy]
  exact hlim

omit [CharZero F] in
/-- Every open set of the local field containing `0` contains a nonzero element. -/
theorem exists_ne_zero_mem {U : Set F} (hU : U ∈ 𝓝 (0 : F)) : ∃ s ∈ U, s ≠ 0 := by
  let := Langlands.LocalGalois.localNormedField F
  have h : ∀ᶠ s in 𝓝[≠] (0 : F), s ∈ U ∧ s ≠ 0 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin
  obtain ⟨s, hs, hs0⟩ := h.exists
  exact ⟨s, hs, hs0⟩

omit [CharZero F] in
/-- Two vectors of a submodule have a common nonzero multiple in a given neighbourhood of `0`. -/
theorem exists_smul_mem {E : Type*} [AddCommGroup E] [Module F E] [TopologicalSpace E]
    [ContinuousSMul F E] (p : Submodule F E) {U : Set p} (hU : IsOpen U) (h0 : 0 ∈ U)
    {v w : E} (hv : v ∈ p) (hw : w ∈ p) :
    ∃ s : F, s ≠ 0 ∧ (⟨s • v, p.smul_mem s hv⟩ : p) ∈ U ∧ (⟨s • w, p.smul_mem s hw⟩ : p) ∈ U := by
  let fa : F → p := fun s => ⟨s • v, p.smul_mem s hv⟩
  let fb : F → p := fun s => ⟨s • w, p.smul_mem s hw⟩
  have hca : Continuous fa := (continuous_id.smul continuous_const).subtype_mk _
  have hcb : Continuous fb := (continuous_id.smul continuous_const).subtype_mk _
  have ha0 : fa 0 = 0 := Subtype.ext (zero_smul F v)
  have hb0 : fb 0 = 0 := Subtype.ext (zero_smul F w)
  have hV : fa ⁻¹' U ∩ fb ⁻¹' U ∈ 𝓝 (0 : F) :=
    Filter.inter_mem ((hU.preimage hca).mem_nhds (by rw [Set.mem_preimage, ha0]; exact h0))
      ((hU.preimage hcb).mem_nhds (by rw [Set.mem_preimage, hb0]; exact h0))
  obtain ⟨s, ⟨hsa, hsb⟩, hs0⟩ := exists_ne_zero_mem hV
  exact ⟨s, hs0, hsa, hsb⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The adjoint action of the stabilizer of `x` preserves the Cartan of `x`. -/
theorem smul_mem_cartan {x : Space G} {t : rationalPoints G} (ht : t ∈ torus G x)
    {v : Space G} (hv : v ∈ Cartan G x) : t • v ∈ Cartan G x := by
  have h1 : t • x = x := ht
  have hv' : ⁅x, v⁆ = 0 := by
    have := LinearMap.mem_ker.mp hv
    rwa [LieModule.toEnd_apply_apply] at this
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply]
  have h2 := (conjugation G t).map_lie x v
  change t • ⁅x, v⁆ = ⁅t • x, t • v⁆ at h2
  rw [h1, hv'] at h2
  rw [← h2]
  change (conjugation G t) 0 = 0
  exact (conjugation G t).map_zero


/-- The torus of a regular point is commutative and has an exponential chart on an open
subgroup of the Cartan, consisting of Lie exponentials. -/
theorem exists_toralChart {x : Space G} (hx : Regular G x) :
    (∀ s t : torus G x, s * t = t * s) ∧
    ∃ e : SubgroupExp (Cartan G x) (torus G x),
      ∀ v ∈ e.src, IsLieExponential G v.val (e.f v).val :=
  Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart hx

/-- The torus of a regular point fixes its Cartan pointwise. -/
theorem smul_eq_of_mem_cartan {x : Space G} (hx : Regular G x) {t : rationalPoints G}
    (ht : t ∈ torus G x) {v : Space G} (hv : v ∈ Cartan G x) : t • v = v := by
  obtain ⟨hc, e, he⟩ := exists_toralChart hx
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hw := smul_mem_cartan ht hv
  obtain ⟨s, hs0, hsa, hsb⟩ := exists_smul_mem (Cartan G x) e.op e.src.zero_mem hv hw
  have hga := he _ hsa
  have hgb := he _ hsb
  generalize hga' : e.f ⟨s • v, (Cartan G x).smul_mem s hv⟩ = g at hga
  generalize hgb' : e.f ⟨s • (t • v), (Cartan G x).smul_mem s hw⟩ = h at hgb
  have hnat := ((Weighted.exponentialNaturality F G).2 t (s • v)).2 _ hga
  have hconj : t * g.val * t⁻¹ = g.val := by
    have h' := congrArg Subtype.val (hc ⟨t, ht⟩ g)
    rw [Subgroup.coe_mul, Subgroup.coe_mul] at h'
    rw [h', mul_inv_cancel_right]
  rw [hconj] at hnat
  have hsv : GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G t) (s • v) =
      s • (t • v) :=
    (conjugation G t).map_smul s v
  rw [hsv] at hnat
  have hgh : g = h := Subtype.ext (CartanExponentialProof.lieExponential_unique hnat hgb)
  have hab := e.inj hsa hsb (hga'.trans (hgh.trans hgb'.symm))
  have hab' : s • v = s • (t • v) := congrArg Subtype.val hab
  exact (smul_right_injective _ hs0 hab').symm

set_option maxRecDepth 8192 in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- In the natural finite Lie coordinates, the differential of the coordinate adjoint
representation at `y` is the bracket with `y`. -/
theorem coord_bracket (y w : Space G) :
    (Lie.adjointRepresentation (Lie.finiteCoordinates G)).kernelDifferential F y *ᵥ
        Lie.coordinateEquiv (Lie.finiteCoordinates G) F w =
      Lie.coordinateEquiv (Lie.finiteCoordinates G) F ⁅y, w⁆ :=
  Lie.adjointKernelDifferential_mulVec_base (Lie.finiteCoordinates G) y w

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Coordinates of a scaled difference of the adjoint action of a power. -/
theorem coord_scaled (g : rationalPoints G) (w : Space G) (k : ℕ) (q : F) :
    Lie.coordinateEquiv (Lie.finiteCoordinates G) F (q • (g ^ k • w - w)) =
      (q • (((Lie.adjointRepresentation (Lie.finiteCoordinates G)).rationalMatrix g).val ^ k -
        1)) *ᵥ Lie.coordinateEquiv (Lie.finiteCoordinates G) F w := by
  rw [map_smul, map_sub, OrbitMeasuresProof.coord_smul, map_pow, Units.val_pow_eq_pow_val, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec]

omit [CharZero F] in
/-- If scaled differences of powers of the coordinate adjoint matrix of `g` converge to the
differential at `y`, then the corresponding scaled differences of the adjoint action converge
to the bracket with `y`. -/
theorem tendsto_of_matrix {g : rationalPoints G} {y : Space G} {q : ℕ → F} {k : ℕ → ℕ}
    (h : Tendsto (fun n => q n •
      (((Lie.adjointRepresentation (Lie.finiteCoordinates G)).rationalMatrix g).val ^ k n - 1))
      atTop (𝓝 ((Lie.adjointRepresentation (Lie.finiteCoordinates G)).kernelDifferential F y)))
    (w : Space G) :
    Tendsto (fun n => q n • (g ^ k n • w - w)) atTop (𝓝 ⁅y, w⁆) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hE : Tendsto (fun n => Lie.coordinateEquiv (Lie.finiteCoordinates G) F
      (q n • (g ^ k n • w - w))) atTop
      (𝓝 (Lie.coordinateEquiv (Lie.finiteCoordinates G) F ⁅y, w⁆)) := by
    simp_rw [coord_scaled]
    rw [← coord_bracket]
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  have hcont : Continuous (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).symm :=
    IsModuleTopology.continuous_of_linearMap
      (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).symm.toLinearMap
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hcont.tendsto _).comp hE

/-- Scaled limit of the adjoint action: for `v` in the Cartan of a regular point `x`, the torus
of `x` contains an element `t` such that the scaled differences of the adjoint action of its
`p ^ n`-th powers, `p` the residue characteristic, converge to a fixed nonzero multiple of
`ad v`. -/
theorem exists_scaled_limit_of_mem {x : Space G} (hx : Regular G x) {v : Space G}
    (hv : v ∈ Cartan G x) :
    ∃ s : F, s ≠ 0 ∧ ∃ t ∈ torus G x, ∀ w : Space G,
      Tendsto (fun n : ℕ => ((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
        (t ^ (CharZeroLocalField.residueChar F ^ n) • w - w)) atTop (𝓝 (s • ⁅v, w⁆)) := by
  obtain ⟨-, e, he⟩ := exists_toralChart hx
  have hca : Continuous (fun s : F => (⟨s • v, (Cartan G x).smul_mem s hv⟩ : Cartan G x)) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hU : (fun s : F => (⟨s • v, (Cartan G x).smul_mem s hv⟩ : Cartan G x)) ⁻¹' e.src ∈
      𝓝 (0 : F) :=
    (e.op.preimage hca).mem_nhds (by
      have ha0 : (⟨(0 : F) • v, (Cartan G x).smul_mem 0 hv⟩ : Cartan G x) = 0 :=
        Subtype.ext (zero_smul F v)
      rw [Set.mem_preimage, ha0]
      exact e.src.zero_mem)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := exists_ne_zero_mem (Filter.inter_mem hU
    (matrix_scaled_limit ((Lie.adjointRepresentation (Lie.finiteCoordinates G)).kernelDifferential
      F v)))
  have hga := he _ hs1
  generalize e.f ⟨s • v, (Cartan G x).smul_mem s hv⟩ = g at hga
  have hsum := hga _ (Lie.adjointRepresentation (Lie.finiteCoordinates G))
  rw [map_smul] at hsum
  have hlim := hs2 _ hsum
  refine ⟨s, hs0, g.val, g.property, fun w => ?_⟩
  rw [← smul_lie]
  apply tendsto_of_matrix
  rw [map_smul]
  exact hlim

/-- Scaled limit of the adjoint action: the torus of a regular point `x` contains an element `t`
such that the scaled differences of the adjoint action of its `p ^ n`-th powers, `p` the residue
characteristic, converge to a fixed nonzero multiple of `ad x`. -/
theorem exists_scaled_limit {x : Space G} (hx : Regular G x) :
    ∃ s : F, s ≠ 0 ∧ ∃ t ∈ torus G x, ∀ w : Space G,
      Tendsto (fun n : ℕ => ((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
        (t ^ (CharZeroLocalField.residueChar F ^ n) • w - w)) atTop (𝓝 (s • ⁅x, w⁆)) := by
  have hxx : x ∈ Cartan G x := by
    apply LinearMap.mem_ker.mpr
    rw [LieModule.toEnd_apply_apply, lie_self]
  exact exists_scaled_limit_of_mem hx hxx

/-- The Cartan of a regular point is commutative. -/
theorem lie_eq_zero_of_mem_cartan {x : Space G} (hx : Regular G x) {v w : Space G}
    (hv : v ∈ Cartan G x) (hw : w ∈ Cartan G x) : ⁅v, w⁆ = 0 := by
  have : T2Space (Space G) := (CartanExponentialProof.lie_top (G := G)).1
  obtain ⟨s, hs0, t, ht, hlim⟩ := exists_scaled_limit_of_mem hx hv
  have h0 : ∀ n : ℕ, ((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
      (t ^ (CharZeroLocalField.residueChar F ^ n) • w - w) = 0 := fun n => by
    rw [smul_eq_of_mem_cartan hx ((torus G x).pow_mem ht _) hw, sub_self, smul_zero]
  have h := tendsto_nhds_unique (hlim w) (tendsto_const_nhds.congr (fun n => (h0 n).symm))
  exact (smul_eq_zero.mp h).resolve_left hs0

/-- The torus of a regular point is the pointwise stabilizer of its Cartan. -/
theorem mem_torus_iff {x : Space G} (hx : Regular G x) {t : rationalPoints G} :
    t ∈ torus G x ↔ ∀ v ∈ Cartan G x, t • v = v := by
  refine ⟨fun ht v hv => smul_eq_of_mem_cartan hx ht hv, fun h => h x ?_⟩
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply, lie_self]

/-- A vector fixed by the torus of a regular point lies in its Cartan. -/
theorem mem_cartan_of_fixed {x : Space G} (hx : Regular G x) {v : Space G}
    (hv : ∀ t ∈ torus G x, t • v = v) : v ∈ Cartan G x := by
  have : T2Space (Space G) := (CartanExponentialProof.lie_top (G := G)).1
  obtain ⟨s, hs0, t, ht, hlim⟩ := exists_scaled_limit hx
  have h0 : ∀ n : ℕ, ((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
      (t ^ (CharZeroLocalField.residueChar F ^ n) • v - v) = 0 := fun n => by
    rw [hv _ ((torus G x).pow_mem ht _), sub_self, smul_zero]
  have h := tendsto_nhds_unique (hlim v) (tendsto_const_nhds.congr (fun n => (h0 n).symm))
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply]
  exact (smul_eq_zero.mp h).resolve_left hs0

/-- The Cartan of a regular point is orthogonal, for an invariant form, to the range of the
adjoint action of the point. -/
theorem form_cartan_bracket {x : Space G} (hx : Regular G x) (P : Pairing G) {V : Space G}
    (hV : V ∈ Cartan G x) (w : Space G) : P.form V ⁅x, w⁆ = 0 := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨s, hs0, t, ht, hlim⟩ := exists_scaled_limit hx
  have hc : Continuous (P.form V) := IsModuleTopology.continuous_of_linearMap (P.form V)
  have h0 : ∀ n : ℕ, P.form V (((CharZeroLocalField.residueChar F : F) ^ n)⁻¹ •
      (t ^ (CharZeroLocalField.residueChar F ^ n) • w - w)) = 0 := fun n => by
    have hk := P.invariant (t ^ (CharZeroLocalField.residueChar F ^ n)) V w
    rw [smul_eq_of_mem_cartan hx ((torus G x).pow_mem ht _) hV] at hk
    rw [map_smul, map_sub, hk, sub_self, smul_zero]
  have h := tendsto_nhds_unique ((hc.tendsto _).comp (hlim w))
    (tendsto_const_nhds.congr (fun n => (h0 n).symm))
  rw [map_smul, smul_eq_zero] at h
  exact h.resolve_left hs0

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- The torus of a conjugate point is the conjugate torus. -/
theorem mem_torus_smul {y : Space G} (g t : rationalPoints G) :
    t ∈ torus G (g • y) ↔ g⁻¹ * t * g ∈ torus G y := by
  simp only [MulAction.mem_stabilizer_iff]
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The Cartan of a conjugate point is the conjugate Cartan. -/
theorem mem_cartan_smul {y : Space G} (g : rationalPoints G) (v : Space G) :
    v ∈ Cartan G (g • y) ↔ g⁻¹ • v ∈ Cartan G y := by
  have hl := (conjugation G g⁻¹).map_lie (g • y) v
  change g⁻¹ • ⁅g • y, v⁆ = ⁅g⁻¹ • g • y, g⁻¹ • v⁆ at hl
  rw [inv_smul_smul] at hl
  simp only [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply]
  rw [← hl]
  constructor
  · intro h
    rw [h]
    exact (conjugation G g⁻¹).map_zero
  · intro h
    have h' : g • (g⁻¹ • ⁅g • y, v⁆) = g • (0 : Space G) := by rw [h]
    rw [smul_inv_smul] at h'
    rw [h']
    exact (conjugation G g).map_zero

/-- Two regular points have the same Cartan exactly when they have the same torus. -/
theorem cartan_eq_iff_torus_eq {x y : Space G} (hx : Regular G x) (hy : Regular G y) :
    Cartan G y = Cartan G x ↔ torus G y = torus G x := by
  constructor
  · intro h
    ext t
    rw [mem_torus_iff hy, mem_torus_iff hx, h]
  · intro h
    ext v
    constructor
    · intro hv
      exact mem_cartan_of_fixed hx fun t ht =>
        smul_eq_of_mem_cartan hy (by rw [h]; exact ht) hv
    · intro hv
      exact mem_cartan_of_fixed hy fun t ht =>
        smul_eq_of_mem_cartan hx (by rw [← h]; exact ht) hv

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- The Cartan of `x` is the kernel of `ad x`. -/
theorem cartan_eq_ker_ad (x : Space G) :
    Cartan G x = LinearMap.ker (LieAlgebra.ad F (Space G) x) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The Cartan of a regular point and the range of `ad x` are complementary. -/
theorem isCompl_cartan_range {x : Space G} (hx : Regular G x) :
    IsCompl (Cartan G x) (LinearMap.range (LieAlgebra.ad F (Space G) x)) :=
  WeylLinear.isCompl_ker_range hx.1

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation in
/-- The self-dual measure of the Lie algebra is the image under addition of the product of the
self-dual measure of the Cartan of a regular point `x` and the self-dual measure of the range of
`ad x`, both for the restricted invariant pairing. -/
theorem dx_eq_map_add {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) {x : Space G}
    (hx : Regular G x) :
    ((P.dZ x).prod (pairingSelfDualMeasure ψ (P.pairing.form.restrict
        (LinearMap.range (LieAlgebra.ad F (Space G) x))))).map
      (fun z => (z.1 : Space G) + z.2) = P.dx := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  exact WeylSplit.map_add_prod ψ P.pairing.symmetric P.pairing.nonsingular
    (isCompl_cartan_range hx) fun v hv w hw => by
      obtain ⟨u, rfl⟩ := hw
      exact form_cartan_bracket hx P.pairing hv u

end Langlands.Endoscopy.LieKernel.WeylCartanFacts

import Langlands.Endoscopy.LieKernel.OrbitMeasures
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Coherent orbit measures from self-dual Cartan measures: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MeasureTheory.Measure MulAction
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Matrix
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances NNReal ENNReal

universe u

namespace Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

section Scalar

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The difference quotient at zero of a power series with bounded coefficients
tends to its linear coefficient. -/
theorem tendsto_slope (a : ℕ → K) {C : ℝ} (hC : ∀ k, ‖a k‖ ≤ C) (f : K → K)
    (hf : ∀ᶠ s in 𝓝 0, HasSum (fun k => s ^ k * a k) (f s)) :
    Tendsto (fun s => s⁻¹ * (f s - a 0)) (𝓝[≠] 0) (𝓝 (a 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hb : ∀ᶠ s in 𝓝[≠] (0 : K), ‖s⁻¹ * (f s - a 0) - a 1‖ ≤ C * ‖s‖ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : K), ‖s‖ ≤ 1 :=
      Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : K) one_pos) fun s hs => by
        simpa using hs
    filter_upwards [nhdsWithin_le_nhds (hf.and h1), self_mem_nhdsWithin] with s ⟨hs, hs1⟩ hs0
    have hs0' : s ≠ 0 := hs0
    have h2 := (hasSum_nat_add_iff' 2).mpr hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, pow_one,
      zero_add] at h2
    have hle : ‖∑' k, s ^ (k + 2) * a (k + 2)‖ ≤ C * ‖s‖ ^ 2 := by
      apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
      intro k
      rw [norm_mul, norm_pow, mul_comm]
      have hp : ‖s‖ ^ (k + 2) ≤ ‖s‖ ^ 2 := by
        rw [pow_add]
        calc ‖s‖ ^ k * ‖s‖ ^ 2 ≤ 1 * ‖s‖ ^ 2 := by
              gcongr
              exact pow_le_one₀ (norm_nonneg _) hs1
          _ = _ := one_mul _
      exact mul_le_mul (hC _) hp (by positivity) hC0
    have he : s⁻¹ * (f s - a 0) - a 1 = s⁻¹ * ∑' k, s ^ (k + 2) * a (k + 2) := by
      rw [h2.tsum_eq]
      field_simp
      ring
    rw [he, norm_mul, norm_inv]
    calc ‖s‖⁻¹ * ‖∑' k, s ^ (k + 2) * a (k + 2)‖ ≤ ‖s‖⁻¹ * (C * ‖s‖ ^ 2) := by gcongr
      _ = C * ‖s‖ := by
        have : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0'
        field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have : Tendsto (fun s : K => C * ‖s‖) (𝓝[≠] 0) (𝓝 (C * ‖(0 : K)‖)) :=
    ((continuous_norm.tendsto 0).const_mul C).mono_left nhdsWithin_le_nhds
  simpa using this

end Scalar

section Derivative

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Along a one-parameter family of exponentials of `s • V`, the difference quotient of the
matrices of a representation at the identity tends to the differential at `V`. -/
theorem matrix_slope {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) (V : Space G)
    (h : F → rationalPoints G) (h1 : IsLieExponential G V (h 1))
    (hs : ∀ᶠ s in 𝓝 (0 : F), IsLieExponential G (s • V) (h s)) :
    Tendsto (fun s : F => s⁻¹ • ((ρ.rationalMatrix (h s) : Matrix (Fin n) (Fin n) F) - 1))
      (𝓝[≠] 0) (𝓝 (ρ.kernelDifferential F V)) := by
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_ultrametric F
  set D := ρ.kernelDifferential F V with hD
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let a : ℕ → F := fun m => (m.factorial : F)⁻¹ * (D ^ m) i j
  have hent : ∀ (s : F) (M : Matrix (Fin n) (Fin n) F),
      HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • (ρ.kernelDifferential F (s • V)) ^ m) M →
      HasSum (fun m => s ^ m * a m) (M i j) := by
    intro s M hM
    have h' := Pi.hasSum.mp (Pi.hasSum.mp hM i) j
    convert h' using 1
    funext m
    simp only [a, D, map_smul, smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum : Summable a := by
    have h1' : IsLieExponential G ((1 : F) • V) (h 1) := by rwa [one_smul]
    have := (hent 1 _ (h1' n ρ)).summable
    simpa using this
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto a hsum.tendsto_atTop_zero)
  have key := tendsto_slope a (C := C) (fun k => hC _ ⟨k, rfl⟩)
    (fun s => (ρ.rationalMatrix (h s) : Matrix (Fin n) (Fin n) F) i j)
    (hs.mono fun s hs' => hent s _ (hs' n ρ))
  have ha0 : a 0 = (1 : Matrix (Fin n) (Fin n) F) i j := by simp [a]
  have ha1 : a 1 = D i j := by simp [a]
  rw [ha0, ha1] at key
  refine key.congr fun s => ?_
  simp [Matrix.smul_apply, Matrix.sub_apply]

variable [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 10000 in
/-- In coordinates, the rational adjoint action is the matrix of the coordinate adjoint
representation. -/
theorem coord_smul (g : rationalPoints G) (y : Space G) :
    Lie.coordinateEquiv (Lie.finiteCoordinates G) F (g • y) =
      ((Lie.adjointRepresentation (Lie.finiteCoordinates G)).rationalMatrix g :
        Matrix _ _ F) *ᵥ Lie.coordinateEquiv (Lie.finiteCoordinates G) F y := by
  have hp : MatrixRepresentation.rationalAffinePoint g = AffineWeil.sectionsCoeffEquiv F G g := by
    apply Over.OverMorphism.ext
    simp [MatrixRepresentation.rationalAffinePoint]
    exact Category.id_comp _
  rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix, hp,
    ← MatrixRepresentation.affineAction_apply]
  exact (Lie.adjointRepresentation_affineAction (Lie.finiteCoordinates G)
    (.of (CommRingCat.of F) F) (AffineWeil.sectionsCoeffEquiv F G g) y).symm

set_option maxRecDepth 10000 in
/-- The derivative of the adjoint action along a family of exponentials of `s • V` is the
bracket with `V`. -/
theorem adjoint_slope (V : Space G) (h : F → rationalPoints G)
    (h1 : IsLieExponential G V (h 1))
    (hs : ∀ᶠ s in 𝓝 (0 : F), IsLieExponential G (s • V) (h s)) (y : Space G) :
    Tendsto (fun s : F => s⁻¹ • (h s • y - y)) (𝓝[≠] 0) (𝓝 ⁅V, y⁆) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  have hm := matrix_slope ρ V h h1 hs
  have hv : Tendsto (fun s : F =>
      (s⁻¹ • ((ρ.rationalMatrix (h s) : Matrix _ _ F) - 1)) *ᵥ e y) (𝓝[≠] 0)
      (𝓝 (ρ.kernelDifferential F V *ᵥ e y)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hm
  have hb : ρ.kernelDifferential F V *ᵥ e y = e ⁅V, y⁆ :=
    Lie.adjointKernelDifferential_mulVec c F V y
  rw [hb] at hv
  have hc : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have h2 := (hc.tendsto _).comp hv
  rw [LinearEquiv.symm_apply_apply] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← coord_smul, ← map_sub, ← map_smul, LinearEquiv.symm_apply_apply]

end Derivative

section Skew

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [(𝓝[≠] (0 : K)).NeBot]
  {E : Type*} [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsModuleTopology K E]
  [Module.Finite K E]

/-- A bilinear form invariant under a family of maps is skew for their derivative at zero. -/
theorem form_slope (b : LinearMap.BilinForm K E) (g : K → E → E) (L : E → E)
    (hg : ∀ s v w, b (g s v) (g s w) = b v w)
    (hL : ∀ y, Tendsto (fun s => s⁻¹ • (g s y - y)) (𝓝[≠] 0) (𝓝 (L y))) (v w : E) :
    b (L v) w + b v (L w) = 0 := by
  let T : K → E → E := fun s y => s⁻¹ • (g s y - y)
  have hB : Continuous (fun p : E × E => b p.1 p.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left b
  have hlim : Tendsto (fun s : K => b (T s v) w + b v (T s w) + s * b (T s v) (T s w))
      (𝓝[≠] 0) (𝓝 (b (L v) w + b v (L w) + 0 * b (L v) (L w))) := by
    refine Tendsto.add (Tendsto.add ?_ ?_) (Tendsto.mul ?_ ?_)
    · exact (hB.tendsto _).comp ((hL v).prodMk_nhds tendsto_const_nhds)
    · exact (hB.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hL w))
    · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · exact (hB.tendsto _).comp ((hL v).prodMk_nhds (hL w))
  have hzero : ∀ᶠ s in 𝓝[≠] (0 : K),
      b (T s v) w + b v (T s w) + s * b (T s v) (T s w) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have hs0 : s ≠ 0 := hs0
    have hinv := hg s v w
    have ev : ∀ y, g s y = y + s • T s y := fun y => by
      simp only [T, smul_smul, mul_inv_cancel₀ hs0, one_smul, add_sub_cancel]
    rw [ev v, ev w] at hinv
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
    have h2 : s * (b (T s v) w + b v (T s w) + s * b (T s v) (T s w)) = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp h2).resolve_left hs0
  have hl := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hzero.mono fun s hs => hs.symm))
  simpa using hl

end Skew

section Cartan

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Near zero in a regular centralizer, every vector has a unique exponential in the torus. -/
theorem exp_nhds {x : Space G} (hx : Regular G x) :
    ∃ U : Set (Cartan G x), IsOpen U ∧ 0 ∈ U ∧
      ∀ V ∈ U, ∃! t : torus G x, IsLieExponential G V.val t.val := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hC := CartanExponentialProof.cartan_closed (G := G) x
  have : LocallyCompactSpace (Cartan G x) := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨dt, -, U, hU, h0, hex, -⟩ :=
    ((cartanExponentialExists G x hx).2.1 Measure.addHaar inferInstance).exists
  exact ⟨U, hU, h0, hex⟩

/-- A nonzero multiple of a vector in a regular centralizer has a family of exponentials of
its small multiples inside the torus, defined at `1` as well. -/
theorem exists_curve {x : Space G} (hx : Regular G x) {V : Space G} (hV : V ∈ Cartan G x) :
    ∃ c : F, c ≠ 0 ∧ ∃ h : F → rationalPoints G, (∀ s, h s ∈ torus G x) ∧
      IsLieExponential G (c • V) (h 1) ∧
      ∀ᶠ s in 𝓝 (0 : F), IsLieExponential G (s • (c • V)) (h s) := by
  obtain ⟨U, hU, h0, hex⟩ := exp_nhds hx
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have hnear : ∀ W : Space G, ∀ hW : W ∈ Cartan G x,
      ∀ᶠ s in 𝓝 (0 : F), (⟨s • W, (Cartan G x).smul_mem s hW⟩ : Cartan G x) ∈ U := by
    intro W hW
    have hcont : Continuous (fun s : F => (⟨s • W, (Cartan G x).smul_mem s hW⟩ : Cartan G x)) :=
      (continuous_id.smul continuous_const).subtype_mk _
    have h0' : (⟨(0 : F) • W, (Cartan G x).smul_mem 0 hW⟩ : Cartan G x) ∈ U := by
      convert h0 using 1
      ext
      simp
    exact hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0')
  have hτ : ∀ W : Cartan G x, ∃ t : torus G x, W ∈ U → IsLieExponential G W.val t.val := by
    intro W
    by_cases hW : W ∈ U
    · obtain ⟨t, ht, -⟩ := hex W hW
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => absurd h hW⟩
  choose τ hτ using hτ
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hne : ∀ᶠ s in 𝓝[≠] (0 : F), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c, hcU, hc0⟩ := (((hnear V hV).filter_mono nhdsWithin_le_nhds).and hne).exists
  have hcV : c • V ∈ Cartan G x := (Cartan G x).smul_mem c hV
  refine ⟨c, hc0, fun s => (τ ⟨s • (c • V), (Cartan G x).smul_mem s hcV⟩).val,
    fun s => (τ _).property, ?_, ?_⟩
  · have h1 : (⟨(1 : F) • (c • V), (Cartan G x).smul_mem 1 hcV⟩ : Cartan G x) ∈ U := by
      convert hcU using 1
      ext
      simp
    have := hτ _ h1
    have e : ((⟨(1 : F) • (c • V), (Cartan G x).smul_mem 1 hcV⟩ : Cartan G x) : Space G) =
        c • V := one_smul F _
    rw [e] at this
    exact this
  · refine (hnear (c • V) hcV).mono fun s hs => ?_
    have := hτ _ hs
    exact this

/-- The invariant pairing is skew for the bracket with a regular element. -/
theorem form_skew (B : Pairing G) {x : Space G} (hx : Regular G x) (v w : Space G) :
    B.form ⁅x, v⁆ w = -B.form v ⁅x, w⁆ := by
  have hxC : x ∈ Cartan G x := LinearMap.mem_ker.mpr (lie_self x)
  obtain ⟨c, hc, h, -, h1, hs⟩ := exists_curve hx hxC
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hk := form_slope B.form (fun s y => h s • y) (fun y => ⁅c • x, y⁆)
    (fun s v w => B.invariant (h s) v w) (adjoint_slope (c • x) h h1 hs) v w
  simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
  have h3 : c * (B.form ⁅x, v⁆ w + B.form v ⁅x, w⁆) = 0 := by linear_combination hk
  linear_combination (mul_eq_zero.mp h3).resolve_left hc

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- For a regular element the centralizer meets the image of its bracket only in zero. -/
theorem cartan_disjoint_range {x : Space G} (hx : Regular G x) :
    Disjoint (Cartan G x) (LinearMap.range (LieAlgebra.ad F (Space G) x)) := by
  rw [Submodule.disjoint_def]
  rintro _ hz ⟨y, rfl⟩
  have hd := hx.1
  simp only [lieDiscriminant] at hd
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not] at hd
  have h0 := LinearMap.ker_eq_bot'.mp hd (Submodule.Quotient.mk y) (by
    rw [Submodule.mapQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz)
  exact LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)

/-- The restriction of the invariant pairing to a regular centralizer is nondegenerate. -/
theorem restrict_nondegenerate (B : Pairing G) {x : Space G} (hx : Regular G x) :
    (B.form.restrict (Cartan G x)).Nondegenerate := by
  have hsep : ∀ v : Cartan G x, (∀ w : Cartan G x, B.form v.val w.val = 0) → v = 0 := by
    intro v hv
    have hs := Lie.range_sup_eq_top_of_ker_le (LieAlgebra.ad F (Space G) x) (Cartan G x) le_rfl
      (cartan_disjoint_range hx)
    have hall : ∀ w : Space G, B.form v.val w = 0 := by
      intro w
      have hw : w ∈ LinearMap.range (LieAlgebra.ad F (Space G) x) ⊔ Cartan G x :=
        hs ▸ Submodule.mem_top
      obtain ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
      have hv0 : ⁅x, v.val⁆ = 0 := LinearMap.mem_ker.mp v.property
      have h1 : B.form v.val ⁅x, u⁆ = 0 := by
        have := form_skew B hx v.val u
        rw [hv0, map_zero, LinearMap.zero_apply] at this
        linear_combination this
      have h2 : B.form v.val z = 0 := hv ⟨z, hz⟩
      rw [map_add, LieAlgebra.ad_apply, h1, h2, add_zero]
    exact Subtype.ext (B.nonsingular.1 v.val hall)
  refine ⟨fun v hv => hsep v hv, fun v hv => hsep v fun w => ?_⟩
  rw [B.symmetric.eq]
  exact hv w

end Cartan

section Measures

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
theorem mem_cartan {a V : Space G} : V ∈ Cartan G a ↔ ⁅a, V⁆ = 0 := LinearMap.mem_ker

omit [CharZero F] in
/-- The rational points of a regular centralizer commute, being the rational points of
a torus. -/
theorem torus_comm {x : Space G} (hx : Regular G x) (a b : torus G x) : a * b = b * a := by
  obtain ⟨_, S, t, ht, hr⟩ := hx
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ ht.1
  obtain ⟨f, _⟩ := (stabilizerStatement G x).2 t ht.2.1 hr
  let : IsCommMonObj S.toGrp.X := S.comm
  apply f.symm.injective
  rw [map_mul, map_mul, mul_comm]

omit [CharZero F] in
/-- Every left-invariant measure on a regular centralizer is right-invariant. -/
theorem torus_right {x : Space G} (hx : Regular G x) (dt : Measure (torus G x))
    [dt.IsMulLeftInvariant] : dt.IsMulRightInvariant := ⟨fun y => by
  have h : (fun z : torus G x => z * y) = fun z => y * z := funext fun z => torus_comm hx z y
  rw [h, map_mul_left_eq_self]⟩

/-- If the torus of a regular point fixes `a`, its Lie centralizer commutes with `a`. -/
theorem cartan_le {x a : Space G} (hx : Regular G x) (h : torus G x ≤ torus G a) :
    Cartan G x ≤ Cartan G a := by
  intro V hV
  obtain ⟨c, hc, k, hk, h1, hs⟩ := exists_curve hx hV
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : T2Space (Space G) := (CartanExponentialProof.lie_top (G := G)).1
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hT := adjoint_slope (c • V) k h1 hs a
  have hfix : ∀ s, k s • a = a := fun s => MulAction.mem_stabilizer_iff.mp (h (hk s))
  simp only [hfix, sub_self, smul_zero] at hT
  have h0 := tendsto_nhds_unique tendsto_const_nhds hT
  rw [smul_lie] at h0
  have h2 : ⁅V, a⁆ = 0 := (smul_eq_zero.mp h0.symm).resolve_left hc
  rw [mem_cartan, ← lie_skew, h2, neg_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
theorem sendsTorus_symm {x y : Space G} {g : rationalPoints G} (hS : SendsTorus G x y g) :
    SendsTorus G y x g⁻¹ := fun t => by
  have h := hS (g⁻¹ * t * g⁻¹⁻¹)
  have e : g * (g⁻¹ * t * g⁻¹⁻¹) * g⁻¹ = t := by group
  rw [e] at h
  exact h.symm

/-- Conjugation by an element sending one regular torus to another carries the Lie
centralizers along. -/
theorem smul_mem_cartan {x y : Space G} (hx : Regular G x) {g : rationalPoints G}
    (hS : SendsTorus G x y g) {V : Space G} (hV : V ∈ Cartan G x) : g • V ∈ Cartan G y := by
  have hle : torus G x ≤ torus G (g⁻¹ • y) := fun t ht => by
    have h1 : (g * t * g⁻¹) • y = y := (hS t).mp ht
    rw [MulAction.mem_stabilizer_iff]
    calc t • g⁻¹ • y = (g⁻¹ * (g * t * g⁻¹)) • y := by
          rw [smul_smul]
          congr 1
          group
      _ = g⁻¹ • y := by rw [← smul_smul, h1]
  have hV' := mem_cartan.mp (cartan_le hx hle hV)
  have hl := (RationalLie.conjugation G g).map_lie (g⁻¹ • y) V
  change g • ⁅g⁻¹ • y, V⁆ = ⁅g • g⁻¹ • y, g • V⁆ at hl
  have hz : g • (0 : Space G) = 0 := (RationalLie.conjugation G g).map_zero
  rw [smul_inv_smul, hV', hz] at hl
  exact mem_cartan.mpr hl.symm

/-- The linear identification of the Lie centralizers given by conjugation. -/
def cartanEquiv {x y : Space G} (hx : Regular G x) (hy : Regular G y) {g : rationalPoints G}
    (hS : SendsTorus G x y g) : Cartan G x ≃ₗ[F] Cartan G y where
  toFun V := ⟨g • V.val, smul_mem_cartan hx hS V.property⟩
  invFun W := ⟨g⁻¹ • W.val, smul_mem_cartan hy (sendsTorus_symm hS) W.property⟩
  map_add' V W := Subtype.ext ((RationalLie.conjugation G g).map_add V.val W.val)
  map_smul' c V := Subtype.ext ((RationalLie.conjugation G g).map_smul c V.val)
  left_inv V := Subtype.ext (inv_smul_smul g V.val)
  right_inv W := Subtype.ext (smul_inv_smul g W.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- The identification of the two tori given by conjugation. -/
def torusEquiv {x y : Space G} {g : rationalPoints G} (hS : SendsTorus G x y g) :
    torus G x ≃ₜ* torus G y where
  toFun t := ⟨g * t.val * g⁻¹, (hS t).mp t.property⟩
  invFun t := ⟨g⁻¹ * t.val * g, (hS _).mpr (by simp [mul_assoc])⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem map_apply_homeo {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] (e : α ≃ₜ β) (m0 : Measure α)
    (s : Set β) : m0.map e s = m0 (e ⁻¹' s) :=
  e.toMeasurableEquiv.map_apply s

theorem map_apply_mulEquiv {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [Mul α] [Mul β] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] (e : α ≃ₜ* β)
    (m0 : Measure α) (s : Set β) : m0.map e s = m0 (e ⁻¹' s) :=
  e.toHomeomorph.toMeasurableEquiv.map_apply s

/-- Conjugation transports the exponential comparison between the two Lie centralizers
and the two tori. -/
theorem cartanExponential_transport {x y : Space G} (g : rationalPoints G)
    (φ : Cartan G x ≃ₜ Cartan G y) (hφ : ∀ V, (φ V).val = g • V.val)
    (κ : torus G x ≃ₜ* torus G y) (hκ : ∀ t, (κ t).val = g * t.val * g⁻¹)
    {dV : Measure (Cartan G x)} {dt : Measure (torus G x)} (h : CartanExponential G x dV dt) :
    CartanExponential G y (dV.map φ) (dt.map κ) := by
  have hnat : ∀ (a : rationalPoints G) (X : Space G) (t : rationalPoints G),
      IsLieExponential G X t → IsLieExponential G (a • X) (a * t * a⁻¹) := fun a X t ht =>
    ((exponentialNaturality F G).2 a X).2 t ht
  have hφs : ∀ W, (φ.symm W).val = g⁻¹ • W.val := fun W => by
    rw [← inv_smul_smul g (φ.symm W).val, ← hφ, φ.apply_symm_apply]
  have hφ0 : φ 0 = 0 := Subtype.ext (by
    rw [hφ]
    exact (RationalLie.conjugation G g).map_zero)
  have hφs0 : φ.symm 0 = 0 := by rw [← hφ0, φ.symm_apply_apply]
  obtain ⟨U, hU, h0, hex, hm⟩ := h
  refine ⟨φ.symm ⁻¹' U, hU.preimage φ.symm.continuous, by simpa [hφs0] using h0,
    fun V' hV' => ?_, fun W hW hWo h0W => ?_⟩
  · obtain ⟨t, ht, -⟩ := hex _ hV'
    have hexp : IsLieExponential G V'.val (κ t).val := by
      have := hnat g _ _ ht
      rw [← hφ (φ.symm V'), φ.apply_symm_apply, ← hκ] at this
      exact this
    exact ⟨κ t, hexp, fun t' ht' =>
      Subtype.ext (CartanExponentialProof.lieExponential_unique ht' hexp)⟩
  · have hWs : φ ⁻¹' W ⊆ U := fun V hV => by simpa using hW hV
    have hWo' : IsOpen (φ ⁻¹' W) := hWo.preimage φ.continuous
    have h0' : (0 : Cartan G x) ∈ φ ⁻¹' W := by simpa [hφ0] using h0W
    rw [map_apply_homeo, map_apply_mulEquiv, hm _ hWs hWo' h0']
    congr 1
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨V, hV, hVt⟩
      refine ⟨φ V, hV, ?_⟩
      have := hnat g _ _ hVt
      rw [← hφ, ← hκ] at this
      exact this
    · rintro ⟨V', hV', hVt⟩
      refine ⟨φ.symm V', by simpa using hV', ?_⟩
      have := hnat g⁻¹ _ _ hVt
      have e : g⁻¹ * (g * t.val * g⁻¹) * g⁻¹⁻¹ = t.val := by group
      rw [hκ, e, ← hφs] at this
      exact this

/-- The self-dual measure of a regular centralizer is an additive Haar measure. -/
theorem selfDual_haar (ψ : UnitaryAdditiveCharacter F) (B : Pairing G) {x : Space G}
    (hx : Regular G x) :
    (selfDualMeasure (fun v w : Cartan G x => ψ.complex (B.form v.val w.val))).IsAddHaarMeasure := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : IsFiniteDimensionalOverLocalField F (Cartan G x) := ⟨inferInstance, inferInstance⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  have := IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  have := IsFiniteDimensionalOverLocalField.secondCountableTopology (h := hfd)
  have := IsFiniteDimensionalOverLocalField.compactOpenExhaustion (h := hfd)
  have hB : (B.form.restrict (Cartan G x)).IsSymm := ⟨fun v w => B.symmetric.eq v.val w.val⟩
  exact isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ hB (restrict_nondegenerate B hx))

/-- Conjugation carries the self-dual measure of one regular centralizer to the other. -/
theorem selfDual_map (ψ : UnitaryAdditiveCharacter F) (B : Pairing G) {x y : Space G}
    (hx : Regular G x) (hy : Regular G y) {g : rationalPoints G} (hS : SendsTorus G x y g) :
    (selfDualMeasure (fun v w : Cartan G x => ψ.complex (B.form v.val w.val))).map
        (cartanEquiv hx hy hS) =
      selfDualMeasure (fun v w : Cartan G y => ψ.complex (B.form v.val w.val)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hBx : (B.form.restrict (Cartan G x)).IsSymm := ⟨fun v w => B.symmetric.eq v.val w.val⟩
  have hBy : (B.form.restrict (Cartan G y)).IsSymm := ⟨fun v w => B.symmetric.eq v.val w.val⟩
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ _ hBx hBy
    (restrict_nondegenerate B hx) (restrict_nondegenerate B hy) (cartanEquiv hx hy hS)
    (LinearEquiv.refl F _) (fun v w => B.invariant g v.val w.val)
    (by rw [LinearEquiv.det_refl, map_one])

end Measures

end Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

namespace Langlands.Endoscopy.LieKernel

open OrbitMeasuresProof

/-- **Coherent orbit measures from self-dual Cartan measures.** For a connected reductive
group, an invariant symmetric nondegenerate pairing stays nondegenerate on every regular
Lie centralizer, and the torus measures matched with the self-dual centralizer measures
through the exponential form, with compatible quotient measures, a coherent system. -/
theorem orbitMeasures : OrbitMeasuresStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ B
  refine ⟨fun x hx => restrict_nondegenerate B hx, fun dg => ?_⟩
  have hex := fun x (hx : Regular G x) =>
    (cartanExponentialExists G x hx).2.1 _ (selfDual_haar ψ B hx)
  choose dt hdt hE using fun x (hx : Regular G x) => (hex x hx).exists
  have hR : ∀ x (hx : Regular G x), (dt x hx).IsMulRightInvariant := fun x hx => by
    have := hdt x hx
    exact torus_right hx (dt x hx)
  have hq : ∀ x (hx : Regular G x), haveI := hR x hx
      ∃ ν, QuotientIntegration.IsCompatible (torus G x) dg.val (dt x hx) ν := by
    intro x hx
    have := hdt x hx
    have := hR x hx
    have : dg.val.IsHaarMeasure := dg.property
    exact quotient_exists hG dg.val x (dt x hx)
  choose ν hν using hq
  let m : Measures G dg := fun x hx =>
    { closed := (stabilizerStatement G x).1
      dh := dt x hx
      haar := hdt x hx
      rightInv := hR x hx
      ν := ν x hx
      compat := hν x hx }
  refine ⟨m, ?_, fun x hx => ⟨selfDual_haar ψ B hx, hE x hx⟩⟩
  intro x y hx hy g hS
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G y)
  let φ : Cartan G x ≃ₜ Cartan G y :=
    { toEquiv := (cartanEquiv hx hy hS).toEquiv
      continuous_toFun :=
        IsModuleTopology.continuous_of_linearMap (cartanEquiv hx hy hS).toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap (cartanEquiv hx hy hS).symm.toLinearMap }
  let κ := torusEquiv hS
  have hEy := cartanExponential_transport g φ (fun _ => rfl) κ (fun _ => rfl) (hE x hx)
  have hmap : (selfDualMeasure (fun v w : Cartan G x => ψ.complex (B.form v.val w.val))).map φ =
      selfDualMeasure (fun v w : Cartan G y => ψ.complex (B.form v.val w.val)) :=
    selfDual_map ψ B hx hy hS
  rw [hmap] at hEy
  have hκH : ((dt x hx).map κ).IsHaarMeasure := by
    have := hdt x hx
    exact ContinuousMulEquiv.isHaarMeasure_map (dt x hx) κ
  have huniq : (dt x hx).map κ = dt y hy := (hex y hy).unique ⟨hκH, hEy⟩ ⟨hdt y hy, hE y hy⟩
  show (dt x hx).map (fun t => g * t.val * g⁻¹) = (dt y hy).map Subtype.val
  have hκm : Measurable κ := κ.continuous.measurable
  rw [← huniq, Measure.map_map continuous_subtype_val.measurable hκm]
  rfl

end Langlands.Endoscopy.LieKernel

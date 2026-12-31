import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.TemperedModCenterHaarProof
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Endoscopy.MW.PointedSpaceProof

/-! # Transport of twisted series along conjugate parabolic charts -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Langlands.AlgebraicGeometry.PointTopology Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C D : Chart X}

/-- Conjugation from `D` to `C`. The image of the origin of `D` has coordinate `b`. -/
structure ChartMove (C D : Chart X) where
  e : D.N.G ≅ C.N.G
  g : rationalPoints X.G
  b : rationalPoints C.N.G
  levi : ∀ m, C.Q.L.chart.i (rationalPoints.map e.hom m) = g * D.Q.L.chart.i m * g⁻¹
  radical : ∀ u, g * u * g⁻¹ ∈ C.Q.L.chart.U ↔ u ∈ D.Q.L.chart.U
  origin : C.Q.L.chart.j b = g * D.Q.L.z * (rationalPoints.mapEquiv X.α g)⁻¹
  twist : D.N.α.hom ≫ e.hom = e.hom ≫ (adjointAt C.N.α b).hom

namespace ChartMove
variable (a : ChartMove C D)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints C.N.G
local notation "N₀" => rationalPoints D.N.G
local notation "α₀" => rationalPoints.mapEquiv X.α

private def equiv : N₀ ≃ₜ* M₀ where
  toMulEquiv := rationalPoints.mapEquiv a.e
  continuous_toFun := continuous_rationalPointMap F a.e.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F a.e.inv.hom.hom

private theorem omega (m : N₀) : D.N.D.ω m = C.N.D.ω (a.equiv m) := by
  rw [D.Q.measures.character, C.Q.measures.character]
  change X.D.ω (D.Q.L.chart.i m) = X.D.ω (C.Q.L.chart.i (rationalPoints.map a.e.hom m))
  rw [a.levi, map_mul, map_mul, map_inv, mul_comm (X.D.ω a.g), mul_inv_cancel_right]

private theorem twisted (m : N₀) :
    a.equiv (rationalPoints.mapEquiv D.N.α m) * a.b =
      a.b * rationalPoints.mapEquiv C.N.α (a.equiv m) := by
  have h : a.equiv (rationalPoints.mapEquiv D.N.α m) =
      (rationalTwist C.N.α).ad a.b (a.equiv m) := by
    rw [rationalTwist_ad_eq]
    change rationalPoints.map a.e.hom (rationalPoints.map D.N.α.hom m) =
      rationalPoints.map _ (rationalPoints.map a.e.hom m)
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, a.twist]
  rw [h, rationalTwist_ad_eq, ← rationalPoints.mapEquiv_apply, MW.OriginChange.mapRat, inv_mul_cancel_right]

private def fixed (χ : FixedCharacter C.N.α) : FixedCharacter D.N.α :=
  ⟨characterRestrict a.e.hom χ.val, by
    have hχ : C.N.α.hom ≫ χ.val.toMul = χ.val.toMul := congrArg Additive.toMul χ.property
    apply Additive.toMul.injective
    rw [characterRestrict_apply, characterRestrict_apply, ← Category.assoc, a.twist]
    simp only [adjointAt, Iso.trans_hom, Category.assoc, rationalCharacters.comp_innerIso_hom, hχ]⟩

private def heights : HeightImage D.N.α →+ HeightImage C.N.α where
  toFun y := ⟨fun χ => y.val (a.fixed χ), by
    obtain ⟨m, hm⟩ := y.property
    refine ⟨Additive.ofMul (a.equiv m.toMul), ?_⟩
    rw [← hm]
    funext χ
    exact (localHeight_restrict a.e.hom m.toMul χ.val).symm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def proj : D.lattice →+ C.lattice :=
  C.d.toAddMonoidHom.comp (a.heights.comp D.d.symm.toAddMonoidHom)

private theorem proj_point (m : N₀) :
    a.proj (D.d ((twistedHeight D.N.α).height m)) =
      C.d ((twistedHeight C.N.α).height (a.equiv m)) := by
  simp only [proj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  apply C.d.congr_arg
  apply Subtype.ext
  funext χ
  change ((twistedHeight D.N.α).height m).val (a.fixed χ) =
    ((twistedHeight C.N.α).height (rationalPoints.map a.e.hom m)).val χ
  rw [twistedHeight_val, twistedHeight_val, ← localHeight_restrict]
  rfl

private abbrev pull {M N : SourceSpace F} (e : rationalPoints N.G ≃ₜ* rationalPoints M.G)
    (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) : SmoothRep.{0,0,u} ℂ (rationalPoints N.G) :=
  SmoothRep.of (π.representation.comp e.toMonoidHom)
    (isSmooth_comp e.toMonoidHom e.continuous π.isSmooth)

private theorem tempered (τ : TemperedOmega.{u} C.N) :
    TemperedConstituents D.N (pull (M := C.N) (N := D.N) a.equiv τ.π) := by
  let : MeasurableSpace (M₀ ⧸ Subgroup.center _) := borel _
  let : BorelSpace (M₀ ⧸ Subgroup.center _) := ⟨rfl⟩
  let : MeasurableSpace (N₀ ⧸ Subgroup.center _) := borel _
  let : BorelSpace (N₀ ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B R i p hi hp hR
  let B' := pull (M := D.N) (N := C.N) a.equiv.symm B
  let R' := pull (M := D.N) (N := C.N) a.equiv.symm R
  let j : B'.representation.IntertwiningMap τ.π.representation := {
    toLinearMap := i.toLinearMap
    isIntertwining' := fun g => by
      have h := i.isIntertwining' (a.equiv.symm g)
      change _ = (τ.π.representation (a.equiv (a.equiv.symm g))).comp i.toLinearMap at h
      rw [ContinuousMulEquiv.apply_symm_apply] at h
      exact h }
  let q : B'.representation.IntertwiningMap R'.representation := {
    toLinearMap := p.toLinearMap
    isIntertwining' := fun g => p.isIntertwining' (a.equiv.symm g) }
  have ht := τ.tempered B' R' j q hi hp
    ((Clifford.isIrreducible_comp_iff_of_surjective a.equiv.symm.toMonoidHom
      a.equiv.symm.surjective R.representation).mpr hR)
  have h := isTemperedModCenter_comp_continuousMulEquiv R'.representation a.equiv Measure.haar
    ((isTemperedModCenter_iff_haar R'.representation Measure.haar _).mp ht)
  have he : R'.representation.comp a.equiv.toMonoidHom = R.representation := by
    ext g v
    change R.representation (a.equiv.symm (a.equiv g)) v = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rwa [he] at h

private theorem irr (S : Series.{u} C) :
    (pull (M := C.N) (N := D.N) a.equiv S.τ.π).IsIrreducible :=
  (Clifford.isIrreducible_comp_iff_of_surjective a.equiv.toMonoidHom
    a.equiv.surjective S.τ.π.representation).mpr S.irr

private def act (S : Series.{u} C) : S.τ.π ≃ₗ[ℂ] S.τ.π :=
  LinearEquiv.ofLinearMap (S.τ.π.representation a.b) (S.τ.π.representation a.b⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

private def pair (S : Series.{u} C) : TemperedOmega.{u} D.N where
  π := pull (M := C.N) (N := D.N) a.equiv S.τ.π
  admissible := isAdmissible_comp_continuousMulEquiv _ a.equiv S.τ.admissible
  length := SmoothRep.hasFiniteLength_of_isIrreducible (a.irr S)
  A := S.τ.A.trans (a.act S)
  intertwines m v := by
    let ρ := S.τ.π.representation
    change ρ (a.equiv (rationalPoints.mapEquiv D.N.α m)) (ρ a.b (S.τ.A v)) =
      (D.N.D.ω m : ℂ) • ρ a.b (S.τ.A (ρ (a.equiv m) v))
    rw [← Module.End.mul_apply, ← map_mul, a.twisted, map_mul, Module.End.mul_apply,
      a.omega, S.τ.intertwines, map_smul]
  unitary := by
    obtain ⟨h, hh⟩ := S.τ.unitary
    refine ⟨{
      toInnerProductCore := h.toInnerProductCore
      invariant := fun m => h.invariant (a.equiv m) }, fun v w => ?_⟩
    exact (h.invariant a.b _ _).trans (hh v w)
  tempered := a.tempered S.τ

set_option maxHeartbeats 600000 in
private def onU : D.Q.L.chart.U ≃ₜ* C.Q.L.chart.U where
  toFun u := ⟨_, (a.radical u.val).mpr u.property⟩
  invFun v := ⟨a.g⁻¹ * v.val * a.g, (a.radical _).mp (by rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]; exact v.property)⟩
  left_inv u := Subtype.ext (by change a.g⁻¹ * (a.g * u.val * a.g⁻¹) * a.g = u.val; group)
  right_inv v := Subtype.ext (by change a.g * (a.g⁻¹ * v.val * a.g) * a.g⁻¹ = v.val; group)
  map_mul' u v := Subtype.ext (by
    change a.g * (u.val * v.val) * a.g⁻¹ = a.g * u.val * a.g⁻¹ * (a.g * v.val * a.g⁻¹)
    group)
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private theorem j (m : N₀) : C.Q.L.chart.j (a.equiv m * a.b) =
    a.g * D.Q.L.chart.j m * (α₀ a.g)⁻¹ := by
  have h : C.Q.L.chart.j (a.equiv m * a.b) =
      C.Q.L.chart.i (rationalPoints.map a.e.hom m) * C.Q.L.chart.j a.b := C.Q.L.chart.left _ _
  rw [h, a.levi, a.origin, D.Q.L.origin]
  group

set_option maxHeartbeats 800000 in
private theorem root (m : N₀) : C.Q.L.chart.root (a.equiv m * a.b) = D.Q.L.chart.root m := by
  let : LocallyCompactSpace C.Q.L.chart.U := C.Q.L.chart.closed.locallyCompactSpace
  let : SecondCountableTopology C.Q.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace D.Q.L.chart.U := D.Q.L.chart.closed.locallyCompactSpace
  let A := C.Q.L.chart.adU (a.equiv m * a.b)
  let B := D.Q.L.chart.adU m
  have h : A ∘ a.onU = a.onU ∘ B := by
    funext u
    apply Subtype.ext
    change (C.Q.L.chart.adU _ (a.onU u)).val = a.g * (D.Q.L.chart.adU m u).val * a.g⁻¹
    rw [C.Q.L.chart.restrict, D.Q.L.chart.restrict, rationalTwist_ad_eq, rationalTwist_ad_eq,
      ← rationalPoints.mapEquiv_apply, ← rationalPoints.mapEquiv_apply,
      MW.OriginChange.mapRat, MW.OriginChange.mapRat, a.j,
      show (a.onU u).val = a.g * u.val * a.g⁻¹ from rfl, map_mul, map_mul, map_inv]
    group
  let ν := D.Q.L.chart.du.map a.onU
  have : ν.IsHaarMeasure := a.onU.isHaarMeasure_map _
  have me : Measurable a.onU := a.onU.continuous.measurable
  have hA : Measurable A := A.continuous.measurable
  have hB : Measurable B := B.continuous.measurable
  have he : ν.map A = ((D.Q.L.chart.root m : ℝ≥0∞) ^ 2)⁻¹ • ν := by
    unfold ν
    rw [Measure.map_map hA me, h, ← Measure.map_map me hB]
    unfold B
    rw [D.Q.L.chart.modulus, Measure.map_smul _ me.aemeasurable]
  have hh := (C.Q.L.chart.modulus (a.equiv m * a.b)).symm.trans
    (ParabolicChart.change_haar ν C.Q.L.chart.du hA he)
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique C.Q.L.chart.du
  simpa only [ENNReal.coe_pow] using hh

variable {r : RealTorus C.lattice →+ RealTorus D.lattice} (hr : DualProjection a.proj r)
  (s : RealTorus C.lattice)

include hr in
private theorem factor (m : N₀) :
    inducingFactor D.Q D.d (r s) m = inducingFactor C.Q C.d s (a.equiv m) := by
  have h1 : (D.Q.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (D.Q.L.chart.positive 1).ne'
  have h2 : (C.Q.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (C.Q.L.chart.positive 1).ne'
  have hb := a.root 1
  rw [map_one, one_mul] at hb
  rw [inducingFactor, inducingFactor, hr, a.proj_point]
  congr 1
  rw [div_eq_div_iff h1 h2, ← hb, ← a.root]
  exact_mod_cast StageNormalization.root_mul C.Q (a.equiv m) a.b

private theorem par (m : N₀) (u : D.Q.L.chart.U) (x : G₀) :
    a.g * (D.Q.L.chart.i m * u.val * x) =
      C.Q.L.chart.i (a.equiv m) * (a.onU u).val * (a.g * x) := by
  change _ = C.Q.L.chart.i (rationalPoints.map a.e.hom m) * (a.g * u.val * a.g⁻¹) * (a.g * x)
  rw [a.levi]
  group

variable (S : Series.{u} C)

set_option maxHeartbeats 800000 in
private def translate (hr : DualProjection a.proj r) :
    sections C.Q C.d S.τ s ≃ₗ[ℂ] sections D.Q D.d (a.pair S) (r s) where
  toFun f := ⟨fun x => f.val (a.g * x), by
    refine ⟨f.property.1.comp_continuous (continuous_const.mul continuous_id), ?_⟩
    intro m u x
    dsimp only
    rw [a.par, f.property.2, a.factor hr]
    rfl⟩
  invFun f := ⟨fun x => f.val (a.g⁻¹ * x), by
    refine ⟨f.property.1.comp_continuous (continuous_const.mul continuous_id), ?_⟩
    intro n v x
    obtain ⟨m, rfl⟩ := a.equiv.surjective n
    obtain ⟨u, rfl⟩ := a.onU.surjective v
    obtain ⟨y, rfl⟩ := (Group.mulLeft_bijective a.g).surjective x
    dsimp only
    rw [← a.par, inv_mul_cancel_left, inv_mul_cancel_left, f.property.2, a.factor hr]
    rfl⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.val (mul_inv_cancel_left a.g x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (inv_mul_cancel_left a.g x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem origin_at {M : SourceSpace F} (L : SourceLevi X M)
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (d : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (R : ∀ t, sections L d τ 0 ≃ₗ[ℂ] sections L d τ t)
    (P : InducedAction Λ G₀ (sections L d τ 0)) (h : Induces L d τ R P)
    (t : RealTorus Λ) (f : sections L d τ 0) (m : rationalPoints M.G) (x : G₀) :
    (R t (P.origin t f)).val (L.L.chart.j m * α₀ x) =
      ((X.D.ω x : ℂ) * (L.L.chart.root m : ℂ) * phase (d ((twistedHeight M.α).height m)) t) •
        τ.π.representation m (τ.A ((R t f).val x)) := by
  have hh := h.2 t 1 f _ m x (mul_one _)
  rw [map_one, Module.End.one_apply] at hh
  exact hh

set_option maxHeartbeats 1200000 in
include hr in
private theorem trace_eq
    (R : ∀ t, sections D.Q D.d (a.pair S) 0 ≃ₗ[ℂ] sections D.Q D.d (a.pair S) t)
    (P : InducedAction D.lattice G₀ (sections D.Q D.d (a.pair S) 0))
    (h : Induces D.Q D.d (a.pair S) R P) :
    inducingTrace (M := X) S.action s =
      (X.D.ω a.g : ℂ) • phase (C.d ((twistedHeight C.N.α).height a.b)) s •
        inducingTrace (M := X) P (r s) := by
  obtain ⟨U, -, hU⟩ := S.induces
  let A := ((U s).trans (a.translate s S hr)).trans (R (r s)).symm
  have eval (f : sections C.Q C.d S.τ 0) (x : G₀) :
      (R (r s) (A f)).val x = (U s f).val (a.g * x) := by
    unfold A
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have inter (g : G₀) : A.toLinearMap.comp (S.action.ρ s g) =
      (P.ρ (r s) g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply (R (r s)).injective
    apply Subtype.ext
    funext x
    change (R (r s) (A (S.action.ρ s g f))).val x = (R (r s) (P.ρ (r s) g (A f))).val x
    rw [eval, h.1, hU.1, eval, mul_assoc]
  let B := Representation.Equiv.mk A inter
  let c := (X.D.ω a.g : ℂ) * phase (C.d ((twistedHeight C.N.α).height a.b)) s
  have hA : B.toLinearEquiv.conj (S.action.origin s) = c • P.origin (r s) := by
    apply LinearMap.ext
    intro v
    obtain ⟨f, rfl⟩ := A.surjective v
    change A (S.action.origin s (A.symm (A f))) = c • P.origin (r s) (A f)
    rw [A.symm_apply_apply]
    apply (R (r s)).injective
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := ((rationalTwist X.α).right_bijective (D.Q.L.chart.j 1)).2 y
    change (R (r s) (A (S.action.origin s f))).val (D.Q.L.chart.j 1 * α₀ x) =
      (R (r s) (c • P.origin (r s) (A f))).val (D.Q.L.chart.j 1 * α₀ x)
    have hx : a.g * (D.Q.L.chart.j 1 * α₀ x) = C.Q.L.chart.j a.b * α₀ (a.g * x) := by
      rw [a.origin, D.Q.L.origin, map_one, one_mul, map_mul]; group
    have hb := a.root 1
    rw [map_one, one_mul] at hb
    have hz : (twistedHeight D.N.α).height 1 = 0 := by
      change 0 + (twistedHeight D.N.α).linear 0 = 0
      rw [map_zero, add_zero]
    rw [eval, hx, origin_at _ _ _ _ _ hU, map_smul, Submodule.coe_smul_of_tower,
      Pi.smul_apply, origin_at _ _ _ _ _ h, eval, map_one, Module.End.one_apply,
      hz, map_zero, show phase (0 : D.lattice) (r s) = 1 by simp [phase],
      mul_one, hb, smul_smul, map_mul, Units.val_mul]
    unfold c
    congr 1
    ring
  have hh := BaseChange.twistedDistribution_eq_of_equivalent X.D.dg
    (S.action.admissible s) (P.admissible (r s)) B (S.action.origin s)
  rw [hA, BaseChange.twistedDistribution_smul] at hh
  rw [smul_smul]
  exact hh.symm

include a in
/-- The trace comparison uses the same pair at every parameter. -/
theorem transport [CharZero F] (hX : AdmissibleCharacter X) :
    ∃ T : Series.{u} D, Pullback (inducingTrace (M := X) S.action) (inducingTrace (M := X) T.action) := by
  obtain ⟨r, hr, -⟩ := existsUnique_dualProjection D.full a.proj
  have h := twistedInduction.{u,0,0} D.Q D.d (a.pair S) hX D.full
  obtain ⟨R, hR, -⟩ := h.1
  obtain ⟨P, hP, -⟩ := (h.2 R hR).1
  refine ⟨⟨a.pair S, a.irr S, P, R, hR, hP⟩, (X.D.ω a.g : ℂ), 0, a.proj, r,
    C.d ((twistedHeight C.N.α).height a.b), hr, fun t => ?_⟩
  rw [zero_add]
  exact a.trace_eq hr t S R P hP

end ChartMove
end Langlands.Stabilization.Local.WeightedPadic.Generation

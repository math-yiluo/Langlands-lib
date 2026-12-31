import Langlands.Stabilization.Local.WeightedPadic.FiniteInductionModel
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian

/-! # Finite-length induction in the zero-parameter chart -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Langlands.AlgebraicGeometry.PointTopology Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))

local notation "G₀" => rationalPoints M.G
local notation "N₀" => rationalPoints N.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "β₀" => rationalPoints.mapEquiv N.α

namespace Model

local notation "D₀" => isSemidirectDecomposition_pointImage Q.L.incl Q.L.levi Q.L.radical
    Q.L.parabolic.isClosedSubgroup Q.L.unipotent Q.L.decomposition
local notation "C₀" => isClosed_pointImage_comp Q.L.incl Q.L.radical
    Q.L.parabolic.isClosedSubgroup (IsUnipotentRadical.isClosedSubgroup (And.left Q.L.unipotent))
local notation "E₀" => leviPointsEquiv Q.L.incl Q.L.levi Q.L.parabolic Q.L.rational

private theorem half (U : Subgroup G₀) (hu : Q.L.chart.U = U)
    (hU : IsClosed (U : Set G₀)) (H : Subgroup G₀)
    (hH : H ≤ Subgroup.normalizer (U : Set G₀)) (b : H) (m : N₀)
    (hm : b.val = Q.L.chart.i m) :
    (HaarModulus.closedHalfCharacter U hU H hH b : ℂ) =
      (Q.L.chart.root m : ℂ) / Q.L.chart.root 1 := by
  subst U
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  let n : Subgroup.normalizer (Q.L.chart.U : Set G₀) := ⟨b.val, hH b.property⟩
  have hn : HaarModulus.normalizerConj Q.L.chart.U n = TemperedInduction.ordinaryAd Q m := by
    ext a : 1
    apply Subtype.ext
    change b.val * a.val * b.val⁻¹ = (TemperedInduction.ordinaryAd Q m a).val
    rw [hm, ← TemperedInduction.ordinaryAd_mul, mul_inv_cancel_right]
  rw [HaarModulus.closedHalfCharacter_eq, HaarModulus.halfCharacter_apply,
    HaarModulus.restrictCharacter_apply, HaarModulus.normalizerCharacter_apply, hn]
  have he : (letI : MeasurableSpace Q.L.chart.U := borel Q.L.chart.U
             letI : BorelSpace Q.L.chart.U := ⟨rfl⟩
             mulEquivHaarChar (TemperedInduction.ordinaryAd Q m)) =
      mulEquivHaarChar (TemperedInduction.ordinaryAd Q m) := by
    congr 1
    · exact BorelSpace.measurable_eq.symm
    · apply proof_irrel_heq
  rw [he, TemperedInduction.char_ordinaryAd, NNReal.sqrt_sq]
  simp

section Ordinary
variable [NonarchimedeanGroup (rationalPoints M.G)]
local notation "σ₀" => inducingRepresentation D₀ C₀ (SmoothRep.pullback (ContinuousMulEquiv.symm E₀) π)

private theorem normalized (q : pointImage Q.L.incl) (m : N₀)
    (hm : (D₀).projection q = E₀ m) (v : π) :
    σ₀ q v = ((Q.L.chart.root m : ℂ) / Q.L.chart.root 1) • π.representation m v := by
  change (HaarModulus.closedHalfCharacter _ C₀ _ (D₀).le_normalizer q : ℂ) •
    π.representation ((E₀).symm ((D₀).projection q)) v = _
  rw [closedHalfCharacter_eq_comp_projection D₀ C₀
    (isUnimodularModulus_pointImage_radical Q.L.incl Q.L.radical
      Q.L.parabolic.isClosedSubgroup Q.L.unipotent.1), MonoidHom.comp_apply, hm,
    ContinuousMulEquiv.symm_apply_apply, half Q _ Q.L.range (C₀) _ (D₀).levi_le_normalizer _ m
      (Q.L.points m).symm]

private theorem covariance (f : G₀ → π) :
    Covariant Q π f ↔ ∀ (q : pointImage Q.L.incl) x, f (q.val * x) = σ₀ q (f x) := by
  constructor
  · intro hf q x
    let m := (E₀).symm ((D₀).projection q)
    have hm : (D₀).projection q = E₀ m := ((E₀).apply_symm_apply _).symm
    have h : ((D₀).projection q).val = Q.L.chart.i m := by rw [hm]; exact (Q.L.points m).symm
    let a : Q.L.chart.U := ⟨(Q.L.chart.i m)⁻¹ * q.val, by
      rw [← h, Q.L.range]
      exact (D₀).projection_inv_mul_mem q⟩
    have hq : Q.L.chart.i m * a.val = q.val := mul_inv_cancel_left _ _
    rw [normalized Q π q m hm, ← hq, hf]
  · intro hf m a x
    let u : pointImage (Q.L.radical ≫ Q.L.incl) := ⟨a.val,
      (le_of_eq Q.L.range) a.property⟩
    let q : pointImage Q.L.incl := ⟨E₀ m, (D₀).levi_le (E₀ m).property⟩ *
      ⟨u, (D₀).unipotent_le u.property⟩
    have hq : q.val = Q.L.chart.i m * a.val := congrArg (· * a.val) (Q.L.points m).symm
    rw [← hq, hf, normalized Q π q m ((D₀).projection_mul (E₀ m) u)]

private theorem ordinary (hπ : π.HasFiniteLength) :
    ∃ (τ : SmoothRep.{0,0,u} ℂ G₀) (ev : G₀ → τ →ₗ[ℂ] π),
      τ.IsAdmissible ∧ τ.HasFiniteLength ∧ SectionModel Q π τ ev := by
  let τ := (leviInductionFunctor Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic
    Q.L.unipotent Q.L.rational Q.L.decomposition).obj π
  have hτ : τ.HasFiniteLength := leviInductionFiniteLength F M.G M.D.reductive _ _ _ Q.L.incl
    Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition π hπ
  let ev (x : G₀) : τ →ₗ[ℂ] π :=
    { toFun := fun w => Induction.eval (pointImage Q.L.incl) σ₀ w x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨τ, ev, rationalPointsFiniteLengthAdmissible F M.G M.D.reductive τ hτ, hτ,
    fun w h => Subtype.ext (Subtype.ext (funext h)), fun _ _ _ => rfl, ?_, ?_⟩
  · intro w
    exact (covariance Q π _).mpr w.val.property
  · intro f hf J hJ
    exact ⟨Induction.smoothFunctionOf (pointImage Q.L.incl) σ₀ f ((covariance Q π f).mp hf)
      J (fun k x => hJ x k.val k.property), fun _ => rfl⟩

end Ordinary

open private CompactInduction.point CompactInduction.point_mul CompactInduction.point_par
  CompactInduction.omega_lc CompactInduction.root_auto CompactInduction.root_ne from
  Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof

variable (τ : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))
  (ev : rationalPoints M.G → τ →ₗ[ℂ] π) (h : SectionModel Q π τ ev)
  (A : Module.End ℂ π)
  (hA : ∀ m v, π.representation (rationalPoints.mapEquiv N.α m) (A v) =
    (N.D.ω m : ℂ) • A (π.representation m v))

include h hA in
private theorem transport (w : τ) :
    ∃ z : τ, ∀ x, ev (CompactInduction.point Q x) z = ((M.D.ω x : ℂ) * Q.L.chart.root 1) • A (ev x w) := by
  let f : G₀ → π := fun y =>
    let x := (CompactInduction.point Q).symm y
    ((M.D.ω x : ℂ) * Q.L.chart.root 1) • A (ev x w)
  have hf (x : G₀) : f (CompactInduction.point Q x) = ((M.D.ω x : ℂ) * Q.L.chart.root 1) • A (ev x w) := by
    simp only [f, Homeomorph.symm_apply_apply]
  have hc : Covariant Q π f := by
    intro n b y
    obtain ⟨m, rfl⟩ := (β₀).surjective n
    obtain ⟨a, rfl⟩ := (Q.L.chart.adU 1).surjective b
    obtain ⟨x, rfl⟩ := (CompactInduction.point Q).surjective y
    have hi : M.D.ω (Q.L.chart.i m) = N.D.ω m := by rw [Q.measures.character]; rfl
    have hu : M.D.ω a.val = 1 := Q.measures.radical a.property
    have hcov := h.2.2.1 w m a x
    dsimp only at hcov
    rw [← CompactInduction.point_par, hf, hf, hcov, map_mul, map_mul, hi, hu, mul_one,
      Units.val_mul, CompactInduction.root_auto Q, map_smul, map_smul, hA]
    simp only [smul_smul]
    congr 1
    ring
  obtain ⟨K, hK⟩ := τ.property w
  have he : Continuous (α₀).symm := continuous_rationalPointMap F M.α.inv.hom.hom
  have ho := (K.isOpen.inter ((CompactInduction.omega_lc M).isOpen_fiber 1)).preimage he
  have h1 : (1 : G₀) ∈ (α₀).symm ⁻¹' ((K : Set G₀) ∩ {k | (M.D.ω k : ℂ) = 1}) := by simp
  obtain ⟨J, hJ⟩ := (TemperedInduction.openBasis M).is_nonarchimedean _ (ho.mem_nhds h1)
  have hr : ∀ y j, j ∈ J → f (y * j) = f y := by
    intro y j hj
    obtain ⟨x, rfl⟩ := (CompactInduction.point Q).surjective y
    let k := (α₀).symm j
    have hk : τ.representation k w = w := hK ⟨k, (hJ hj).1⟩
    have hw : (M.D.ω k : ℂ) = 1 := (hJ hj).2
    have hj' : α₀ k = j := (α₀).apply_symm_apply _
    rw [← hj', ← CompactInduction.point_mul, hf, hf, ← h.2.1, hk, map_mul, Units.val_mul, hw, mul_one]
  obtain ⟨z, hz⟩ := h.2.2.2 f hc J hr
  exact ⟨z, fun x => (hz _).trans (hf x)⟩

include h hA in
private theorem operator :
    ∃ B : Module.End ℂ τ,
      (∀ g w, τ.representation (α₀ g) (B w) = (M.D.ω g : ℂ) • B (τ.representation g w)) ∧
      ∀ w m x, ev ((rationalTwist M.α).right (Q.L.chart.j m) x) (B w) =
        ((M.D.ω x : ℂ) * Q.L.chart.root m) • π.representation m (A (ev x w)) := by
  have hext (v w : τ) (hw : ∀ x, ev (CompactInduction.point Q x) v = ev (CompactInduction.point Q x) w) : v = w := by
    apply sub_eq_zero.mp
    apply h.1
    intro y
    obtain ⟨x, rfl⟩ := (CompactInduction.point Q).surjective y
    rw [map_sub, hw, sub_self]
  choose T hT using transport Q π τ ev h A hA
  let B : Module.End ℂ τ :=
    { toFun := T
      map_add' := by
        intro v w
        apply hext
        intro x
        rw [hT, map_add, map_add, smul_add, map_add, hT, hT]
      map_smul' := by
        intro c w
        apply hext
        intro x
        simp only [RingHom.id_apply, map_smul, hT]
        exact smul_comm _ _ _ }
  have hB (w : τ) (x : G₀) : ev (CompactInduction.point Q x) (B w) =
      ((M.D.ω x : ℂ) * Q.L.chart.root 1) • A (ev x w) := hT w x
  refine ⟨B, ?_, ?_⟩
  · intro g w
    apply hext
    intro x
    rw [h.2.1, ← CompactInduction.point_mul, hB, map_smul, hB, h.2.1, map_mul, Units.val_mul, smul_smul]
    congr 1
    ring
  · intro w m x
    have he : (rationalTwist M.α).right (Q.L.chart.j m) x =
        Q.L.chart.i m * (1 : Q.L.chart.U).val * CompactInduction.point Q x := by
      change Q.L.chart.j m * α₀ x = _
      rw [Q.L.origin, Subgroup.coe_one, mul_one, mul_assoc]
      rfl
    have hcov := h.2.2.1 (B w) m 1 (CompactInduction.point Q x)
    dsimp only at hcov
    rw [he, hcov, hB, map_smul, smul_smul]
    congr 1
    have hn := CompactInduction.root_ne Q 1
    field_simp

end Model

/-- Smooth sections give finite-length induction, with the operator transported
through the origin even for a noninvertible input operator. -/
theorem finiteInductionModel : FiniteInductionModel.{u} := by
  intro F _ _ _ _ _ M N Q π hπ A hA
  let : NonarchimedeanGroup (rationalPoints M.G) := TemperedInduction.openBasis M
  obtain ⟨τ, ev, ha, hl, h⟩ := Model.ordinary Q π hπ
  obtain ⟨B, hB, he⟩ := Model.operator Q π τ ev h A hA
  exact ⟨τ, ev, B, ha, hl, h, hB, he⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation

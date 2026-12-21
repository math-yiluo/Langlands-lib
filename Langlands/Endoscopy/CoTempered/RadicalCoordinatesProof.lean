import Langlands.Endoscopy.CoTempered.RadicalCoordinates
import Langlands.Endoscopy.CoTempered.RadicalComparisonProof

/-! # Weyl integral tests on the common radical -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General GenericIntertwining MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe g m n

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}

private def outerChart (R : Reflection O) : N ≃ₜ R.maximalDomain := by
  have hle : movedRadical N R.w ≤ movedRadical R.fine.N R.w :=
    Subgroup.comap_mono (NestedParabolic.unipotent_le R.fine.radical)
  have unique : ∀ a b : N, QuotientGroup.rightRel ((movedRadical N R.w).subgroupOf N) a b →
      id a = id b := by
    intro a b h
    rw [QuotientGroup.rightRel_apply] at h
    have hm : (b : G) * (a : G)⁻¹ ∈ movedRadical N R.w := h
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp R.opposite
      (N.mul_mem b.property (N.inv_mem a.property)) (hle hm))).symm
  exact { toFun := R.maximalPoint
          invFun := Quotient.lift id unique
          left_inv := fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
          continuous_toFun := continuous_quotient_mk'
          continuous_invFun := continuous_id.quotient_lift unique }

section
variable (D : Parabolic G) (w : Lift D D) (π : SmoothRep.{0,g,m} ℂ D.M)

private theorem invariant (h : IsUnimodularModulus D.N D.closed)
    (f : D.sections π.representation) (u : D.N) (g : G) :
    f.1.1 ((u : G) * g) = f.1.1 g := by
  have he := normalizedInductionFunctor_covariant D.split D.closed π f
    ⟨u, D.split.unipotent_le u.property⟩ g
  rw [closedHalfCharacter_unipotent D.split D.closed h u,
    D.split.projection_unipotent, map_one, Units.val_one, one_smul] at he
  exact he

private theorem realizes_one (h : IsUnimodularModulus D.N D.closed)
    [MeasurableSpace N] [BorelSpace N] [MeasurableSpace w.domain] [BorelSpace w.domain]
    (i : N → D.N) (hi : ∀ u, (i u : G) = u.val)
    (e : N ≃ₜ w.domain) (he : ∀ u, e u = Quotient.mk _ (i u))
    (μ : Measure N) (ν : Measure w.domain) (hp : MeasurePreserving e μ ν)
    (J : (D.ind π.representation).IntertwiningMap (D.ind (w.act π.representation))) :
    w.Realizes π.representation ν J ↔
      ∀ (f : D.sections π.representation), HasIntegral π.representation μ
        (fun u : N => f.1.1 (w.rep⁻¹ * u.val)) ((J f).1.1 1) := by
  have test (f : D.sections π.representation) (x : G) :
      HasWeylIntegral π.representation D.N D.N w.rep ν (D.eval π.representation f) x
        ((J f).1.1 x) ↔ HasIntegral π.representation μ
          (fun u : N => f.1.1 (w.rep⁻¹ * u.val * x)) ((J f).1.1 x) := by
    let H := QuotientIntegration.descend ((movedRadical D.N w.rep).subgroupOf D.N)
      (fun y : D.N => f.1.1 (w.rep⁻¹ * y * x)) (by
        intro a y
        let n : D.N := ⟨w.rep⁻¹ * (a.val : G) * (w.rep⁻¹)⁻¹, a.property⟩
        change f.1.1 (w.rep⁻¹ * ((a.val : G) * y) * x) = _
        rw [show w.rep⁻¹ * ((a.val : G) * y) * x =
          (n : G) * (w.rep⁻¹ * y * x) by simp [n, mul_assoc], invariant D π h])
    refine (hasWeylIntegral_iff_of_formula H (fun _ => rfl)).trans ?_
    refine (hasIntegral_measurePreserving_equiv_iff (ρ := π.representation)
      e.toMeasurableEquiv hp H _).trans ?_
    have heq : (fun u => H (e.toMeasurableEquiv u)) =
        fun u : N => f.1.1 (w.rep⁻¹ * u.val * x) := by
      funext u
      change H (e u) = _
      rw [he, ← hi u]
      rfl
    rw [heq]
  constructor
  · intro hJ f
    simpa only [mul_one] using (test f 1).mp (hJ f 1)
  · intro hJ f x
    apply (test f x).mpr
    have hx := hJ ((D.ind π.representation) x f)
    rw [Representation.IntertwiningMap.isIntertwining] at hx
    change HasIntegral π.representation μ (fun u : N => f.1.1 (w.rep⁻¹ * u.val * x))
      ((J f).1.1 (1 * x)) at hx
    rwa [one_mul] at hx
end

set_option maxHeartbeats 800000 in
theorem radicalCoordinates : RadicalCoordinatesStatement.{g,m,n} := by
  intro G _ _ _ _ P L N O R _ _ _ _ _ _ μ
  have hs (u : N) : R.Same u (R.liftRadical u) := by
    change (u : G) * (u : G)⁻¹ ∈ L ⊓ R.fine.N
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨e, he, hp⟩ := radicalComparison.{g,g} R
  have hc (u : N) : e (R.maximalPoint u) = R.refinedPoint u := he _ _ (hs u)
  have hmax : MeasurePreserving R.maximalPoint μ (R.maximalMeasure μ) :=
    ⟨(outerChart R).continuous.measurable, rfl⟩
  have href : MeasurePreserving R.refinedPoint μ (R.refinedMeasure μ) := by
    refine ⟨?_, rfl⟩
    rw [show R.refinedPoint = e ∘ R.maximalPoint from (funext hc).symm]
    exact e.continuous.measurable.comp hmax.measurable
  have htr : MeasurePreserving e (R.maximalMeasure μ) (R.refinedMeasure μ) :=
    hp μ _ _ id R.liftRadical hs hmax href
  refine ⟨hs, hmax, href, ⟨e, hc, htr⟩, ?_, ?_⟩
  · intro π J
    exact realizes_one (Reflection.outer O) R.onOuter π O.unimodular id (fun _ => rfl)
      (outerChart R) (fun _ => rfl) μ _ hmax J
  · intro σ J
    exact realizes_one R.inner R.onInner σ R.fine.unimodular R.liftRadical (fun _ => rfl)
      ((outerChart R).trans e) hc μ _ (htr.comp hmax) J

end Langlands.Endoscopy.CoTempered.MainDiagram

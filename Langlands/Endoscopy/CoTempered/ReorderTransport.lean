import Langlands.Representation.Aubert.General.SemidirectRestriction
import Langlands.Representation.Aubert.General.RationalLeviDecomposition
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport
import Langlands.Representation.Plancherel.StandardIntertwiningFullDomainTransport
import Langlands.Representation.Plancherel.StandardIntertwiningModulus

/-! # Changing the group model for reordering integrals -/

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.ReorderTransport
open Aubert.General Aubert.General.GroupTransport Induction Plancherel Plancherel.StandardIntertwining

universe g r s
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {G H : Type g} [Group G] [Group H] {P Q M U V : Subgroup G}
  {P' Q' M' U' V' : Subgroup H}

/-- A subgroup containing the entire radical inherits the parabolic splitting. -/
theorem split (d : IsSemidirectDecomposition P M U) {K : Subgroup G} (i : U ≤ K) :
    IsSemidirectDecomposition (P.subgroupOf K) (M.subgroupOf K) (U.subgroupOf K) := by
  have h := (d.restrict (Q := P ⊓ K) inf_le_left (le_inf d.unipotent_le i)).subgroupOf inf_le_right
  have p : (P ⊓ K).subgroupOf K = P.subgroupOf K := by
    ext x
    exact and_iff_left x.property
  have m : (M ⊓ (P ⊓ K)).subgroupOf K = M.subgroupOf K := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, d.levi_le h, x.property⟩⟩
  rwa [p, m] at h

variable [TopologicalSpace G] [TopologicalSpace H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]
  [NonarchimedeanGroup G] [NonarchimedeanGroup H]
  (e : H ≃ₜ* G) (hP : ∀ x : H, x ∈ P' ↔ e x ∈ P)
  (hM : ∀ x : H, x ∈ M' ↔ e x ∈ M)
  (hU : ∀ x : H, x ∈ U' ↔ e x ∈ U) (hV : ∀ x : H, x ∈ V' ↔ e x ∈ V)
  (d : IsSemidirectDecomposition P M U) (c : IsClosed (U : Set G))
  (t : IsSemidirectDecomposition Q M V) (b : IsClosed (V : Set G))
  (d' : IsSemidirectDecomposition P' M' U') (c' : IsClosed (U' : Set H))
  (t' : IsSemidirectDecomposition Q' M' V') (b' : IsClosed (V' : Set H))

variable [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
  [MeasurableSpace (U'.subgroupOf V')] [BorelSpace (U'.subgroupOf V')]

include hM hU hV in
/-- The two radical characters and the intersection character transport together. -/
theorem squared (sq : SquaredModulusCompatibility d' c' t' b') :
    SquaredModulusCompatibility d c t b := by
  apply (squaredModulusCompatibility_iff d c t b).mpr
  intro m
  obtain ⟨z, rfl⟩ := (subgroupEquiv e hM).surjective m
  have h := (squaredModulusCompatibility_iff d' c' t' b').mp sq z
  have hi : ∀ x : H, x ∈ U' ⊓ V' ↔ e x ∈ U ⊓ V := fun x => and_congr (hU x) (hV x)
  rwa [closedRestrictCharacter_transport e hU hM c c' d.levi_le_normalizer
      d'.levi_le_normalizer z,
    closedRestrictCharacter_transport e hV hM b b' t.levi_le_normalizer t'.levi_le_normalizer z,
    closedRestrictCharacter_transport e hi hM (c.inter b) (c'.inter b')
      (levi_le_normalizer_intersection d t) (levi_le_normalizer_intersection d' t') z] at h

variable [MeasurableSpace (QuotientSpace (U := U) V)] [BorelSpace (QuotientSpace (U := U) V)]
  [MeasurableSpace (QuotientSpace (U := U') V')] [BorelSpace (QuotientSpace (U := U') V')]
  (ν : Measure (QuotientSpace (U := U) V)) (ν' : Measure (QuotientSpace (U := U') V'))
  (hν : MeasurePreserving (ambientEquivQuotient e hU hV) ν' ν)
  (A : SmoothRep.{0,g,r} ℂ M) (W : SmoothRep.{0,g,s} ℂ M')
  (Φ : W.representation.Equiv (SmoothRep.pullback (subgroupEquiv e hM) A).representation)

include hP hM hU in
private theorem action (p : P') : leviInflatedInducingRepresentation d c A (subgroupEquiv e hP p) =
    leviInflatedInducingRepresentation d' c' (SmoothRep.pullback (subgroupEquiv e hM) A) p := by
    change (HaarModulus.closedHalfCharacter U c M d.levi_le_normalizer
      (d.projection (subgroupEquiv e hP p)) : ℂ) • A.representation (d.projection (subgroupEquiv e hP p)) =
      (HaarModulus.closedHalfCharacter U' c' M' d'.levi_le_normalizer (d'.projection p) : ℂ) •
        A.representation (subgroupEquiv e hM (d'.projection p))
    rw [closedHalfCharacter_transport e hU hM c c' d.levi_le_normalizer d'.levi_le_normalizer,
      projection_transport d d' e hP hM hU]

/-- The section equivalence for induction inflated from the Levi after the half twist. -/
def sections : (DynamicNormalization.leviTwistedInductionFunctor d c).obj A ≃ₗ[ℂ]
    (DynamicNormalization.leviTwistedInductionFunctor d' c').obj
      (SmoothRep.pullback (subgroupEquiv e hM) A) := by
  let A' := SmoothRep.pullback (subgroupEquiv e hM) A
  let E := precomposeSmoothInducedGroupEquiv (σ := leviInflatedInducingRepresentation d c A)
    (τ := leviInflatedInducingRepresentation d' c' A') e (subgroupEquiv e hP).toMulEquiv
    (fun _ => rfl) (action e hP hM hU d c d' c' A)
  exact E.toLinearEquiv

theorem sections_eval (f : (DynamicNormalization.leviTwistedInductionFunctor d c).obj A) (x : H) :
    eval P' (leviInflatedInducingRepresentation d' c' (SmoothRep.pullback
      (subgroupEquiv e hM) A)) (sections e hP hM hU d c d' c' A f) x =
    eval P (leviInflatedInducingRepresentation d c A) f (e x) := rfl

omit [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
  [MeasurableSpace (U'.subgroupOf V')] [BorelSpace (U'.subgroupOf V')] in
include hP hν Φ in
/-- Transfer full convergence, allowing different realizations of the inducing module. -/
theorem full (conv : domain d' c' V' W ν' = ⊤) : domain d c V A ν = ⊤ := by
  let A' := SmoothRep.pullback (subgroupEquiv e hM) A
  have htop : domain d' c' V' A' ν' = ⊤ :=
    domain_eq_top_of_equiv (A := W) (B := A') d' c' V' ν' Φ conv
  exact (domain_eq_top_ambientEquiv_iff e hU hV d d' c c' (subgroupEquiv e hM) A ν ν' hν
    (sections e hP hM hU d c d' c' A) (sections_eval e hP hM hU d c d' c' A)).mp htop

include hP hν Φ in
/-- Common inputs for the two vertical arrows after changing group models. -/
theorem transfer (sq : SquaredModulusCompatibility d' c' t' b')
    (conv : domain d' c' V' W ν' = ⊤) :
    SquaredModulusCompatibility d c t b ∧ domain d c V A ν = ⊤ :=
  ⟨squared e hM hU hV d c t b d' c' t' b' sq,
    full e hP hM hU hV d c d' c' ν ν' hν A W Φ conv⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.ReorderTransport

import Langlands.Endoscopy.CoTempered.EvenSystem

/-! # Restriction of normalized parabolic functors on full even orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even.FullSystem
open CoTempered Aubert.General GenericIntertwining GenericIntertwining.Component
open EvenOrthogonal (StandardFlag FullCut)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

section Flags
variable (s : StandardFlag m d)

abbrev outer := fullParabolic fullParabolicStatement F s
abbrev inner := specialParabolic fullParabolicStatement s

/-- Restrict the inducing representation through the Levi intersection. -/
abbrev restrictLevi (σ : SmoothRep.{0,u,v} ℂ (outer s).M) : SmoothRep.{0,u,v} ℂ (inner s).M :=
  ComponentFunctors.res (D := outer s) (fullN_le_special s) σ

/-- The Haar modulus on the intersection Levi is the original one. -/
theorem modulus (g : (inner s).M) :
    HaarModulus.closedRestrictCharacter (inner s).N (inner s).closed (inner s).M
        (inner s).split.levi_le_normalizer g =
      HaarModulus.closedRestrictCharacter (outer s).N (outer s).closed (outer s).M
        (outer s).split.levi_le_normalizer ((special m d).subtype.subgroupComap (outer s).M g) :=
  ComponentFunctors.modulus (D := outer s) (fullN_le_special s) (isOpen_special F m d) g

/-- The normalized Jacquet comparison preserves the coinvariant representatives. -/
def jacquet (π : SmoothRep.{0,u,v} ℂ (fullPoints m d)) :
    Representation.Equiv
      ((jacquetFunctor (inner s).split (inner s).closed).obj
        (SmoothRep.restrictSubgroup (special m d) π)).representation
      (restrictLevi s ((jacquetFunctor (outer s).split (outer s).closed).obj π)).representation :=
  ComponentFunctors.jacquet (D := outer s) (fullN_le_special s) (isOpen_special F m d) π

theorem jacquet_mk (π : SmoothRep.{0,u,v} ℂ (fullPoints m d)) (v : π) :
    jacquet s π (Jacquet.Localization.mk (π.representation.comp (special m d).subtype)
      (inner s).N 1 v) = Jacquet.Localization.mk π.representation (outer s).N 1 v := rfl

/-- For a flag with no essential wing, restriction of normalized induction is one induction. -/
def stableInd (hs : s.wing = none ∨ s.cuts.last = m) (σ : SmoothRep.{0,u,v} ℂ (outer s).M) :
    Representation.Equiv
      (((normalizedInductionFunctor (outer s).split (outer s).closed).obj σ).representation.comp
        (special m d).subtype)
      ((normalizedInductionFunctor (inner s).split (inner s).closed).obj
        (restrictLevi s σ)).representation := by
  have he : (index m d).ε ∈ (outer s).M :=
    (exists_reflection_full (F := F) (m := m) (d := d)).choose_spec.2 s hs
  exact ComponentFunctors.covered (D := outer s) (fullN_le_special s) (reflection m d)
    (isOpen_special F m d) (fun h => (index m d).not_mem (h ((outer s).split.levi_le he))) σ

/-- For an essential wing there are two pieces, exchanged by the reflection. -/
theorem wingInd (hw : s.wing ≠ none) (hl : s.cuts.last ≠ m)
    (σ : SmoothRep.{0,u,v} ℂ (outer s).M) :
    let A := ((normalizedInductionFunctor (outer s).split (outer s).closed).obj σ).representation
    let B := ((normalizedInductionFunctor (inner s).split (inner s).closed).obj
      (restrictLevi s σ)).representation
    ∃ j : B.IntertwiningMap (A.comp (special m d).subtype),
      Tempered.ConjugatePieces (special m d) (index m d).ε A B j :=
  ComponentFunctors.contained (D := outer s) (fullN_le_special s) (isOpen_special F m d)
    (reflection m d) (fullP_le_special_full s hw hl) σ

end Flags

/-- At any positive cut, the same real twist and unitary test occur for the full group
exactly when they occur for a simple constituent on its special orthogonal component. -/
theorem occursTwist_iff (i : FullCut m d) {D : CoTempered.RationalRealization F.Carrier (special m d)}
    (R : (component i).inside.CutData D)
    (π : SmoothRep.{0,u,max (u+1) v} ℂ (fullPoints m d)) (hi : π.IsIrreducible)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear i.size F.Carrier) → Prop) (s : ℝ) :
    (levi i).OccursTwist F.canonicalLocalFieldData π A s ↔
      ∃ X : SmoothRep.{0,u,max (u+1) v} ℂ (special m d), X.IsIrreducible ∧
        SmoothRep.IsSubquotient X (SmoothRep.restrictSubgroup (special m d) π) ∧
        (component i).inside.OccursTwist F.canonicalLocalFieldData X A s :=
  (component i).occursTwist_iff_constituent (index m d) (isOpen_special F m d)
    (isClosed_fullM i.std) R F.canonicalLocalFieldData rfl π hi A s

end Langlands.Endoscopy.ClassicalTits.Even.FullSystem

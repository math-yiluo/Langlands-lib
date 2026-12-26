import Langlands.Stabilization.Geometric.LevelEvaluation

/-! # The induction hypothesis on the auxiliary terms of (10.12) -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace CoefficientCase

/-- A fixed choice of auxiliary setting and coefficients, with the identification
of stable bases induced by equality of those settings. -/
def Carries (A : CoefficientCase.{u,v,w,r} F) (e : A.C.proper.reps.Index)
    (B : CoefficientCase.{u,v,w,r} F) (t : ↥B.D.Δ ≃ ↥(A.C.proper.aux e).basis.Δ) : Prop :=
  ∃ C : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis, A.Uses e C ∧
    ∃ h : B = A.auxiliary e C,
      t = Equiv.cast (congrArg (fun Z : CoefficientCase.{u,v,w,r} F => ↥Z.D.Δ) h)

namespace Enlargement

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {Y : A.Enlargement S} {e : A.C.proper.reps.Index} {e' : Y.C.proper.reps.Index}

/-- The coefficient problem at the enlarged place set. -/
def asCase (Z : A.Enlargement S) : CoefficientCase.{u,v,w,r} F :=
  ⟨A.G, A.Z, A.ζ, S, Z.T, Z.D, Z.C⟩

/-- Simultaneous use of the same auxiliary extension, enlarged basis, product,
unit and coefficient recursion in the transfer and the smaller expansion. -/
def AuxiliaryEnlargement.Fits (Q : Y.AuxiliaryEnlargement e e')
    {B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis}
    (Z : (A.auxiliary e B).Enlargement S) (u : Z.P.tests) : Prop :=
  ∃ C : CoefficientFamilies.{u,v,w,r} Q.D,
    let Z' : (A.auxiliary e B).Enlargement S := ⟨Q.T, Q.D, C, Q.P, Q.I⟩
    Y.asCase.Carries e' Z'.asCase Q.transport ∧
      (⟨Z, u⟩ : Σ R : (A.auxiliary e B).Enlargement S, R.P.tests) = ⟨Z', Q.unit⟩

/-- Elliptic induction on a quasi-split group and admissibility at the
indices meeting the enlarged test. -/
def EllipticAt (Z : A.Enlargement S) (u : Z.P.tests) (f : A.T.space) : Prop :=
  (∀ h, ∀ δ ∈ Z.C.ΔEell, Z.D.admissibleΔE δ → δ ∉ Z.C.Δell → Z.C.bEll h δ = 0) ∧
  ∀ δ ∈ Z.C.ΔEell, Z.D.endoscopic δ (Z.P.tensor f u) ≠ 0 → Z.D.admissibleΔE δ

end Enlargement
end CoefficientCase

/-- Evaluation on one smaller quasi-split group of the difference on p. 139.
The transfer on the original places is fixed before choosing the threshold. -/
def AuxiliaryLevelStatement : Prop :=
  EndoscopicLevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} (e : A.C.proper.reps.Index)
    {B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis}, A.Uses e B →
    ∀ {L : OrbitalLevis (A.auxiliary e B)} (W : L.WeylOrders) (X : ∀ S, A.V ⊆ S → L.Level S)
      (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
      (sM : ∀ S (h : A.V ⊆ S) j, ((X S h).sub j).I.Stable → ℂ),
    (∀ j, (L.levi j).RestrictionLaws) → (A.C.proper.aux e).tests.DiscreteIndices L.ΔE →
    B.Covers .orbital L.ΓE L.ΔE →
    (∀ δ ∈ L.ΔE, δ ∉ L.Δ → B.b (A.C.proper.aux e).quasiSplit δ = 0) →
    (∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).StableFormulaAt W (A.C.proper.aux e).quasiSplit hM (sM S h) δ) →
    ∀ g : (A.C.proper.aux e).tests.space, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).EvaluationInputs g → (X S h).full.EllipticAt (X S h).unit g →
      ∀ (Y : A.Enlargement S) (u : Y.P.tests) (f : A.T.space) (H : Y.LevelTransfers u f),
      H.g e = g → (H.Q e).Fits (X S h).full (X S h).unit →
      ∀ t : ∀ j, (L.levi j).M.T.space, (∀ j, (L.levi j).constantTerm g (t j)) →
      (X S h).StableInputs t (sM S h) →
      H.gap e = (X S h).stableProper W t hM (sM S h)

end Langlands.Stabilization.Geometric

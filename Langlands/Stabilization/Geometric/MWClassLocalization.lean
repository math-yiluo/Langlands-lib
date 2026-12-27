import Langlands.Stabilization.Geometric.MWUnitTransfer

/-! # Localizing the ordinary restrictions inside a geometric part -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor Langlands.FiniteTensor
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric GeometricRange Descent.GeometricCoefficients
open Descent.StableCorrespondence

namespace Geometric.RealizedTransfer

def SameMultiplier {ι : Type} {A B : OrbitalFamily.{0,0,0} ι} (M : MatchingFamily A B)
    (U : Finset ι) (x x' : A.At U) (y y' : B.At U) : Prop :=
  ∀ j : ∀ i : ↥U, (M.atPlace i).regular, ∃ a : ℂ,
    B.orbitalAt U (fun i => (j i).val) y' = a * B.orbitalAt U (fun i => (j i).val) y ∧
    productFunctional (fun i : ↥U => (M.atPlace i).row (j i)) x' =
      a * productFunctional (fun i : ↥U => (M.atPlace i).row (j i)) x

variable {F : Type} [Field F] [NumberField F] {L : Setting F} {Z : GlobalCentralTorus L.G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {c : ProperClass L V} (R : RealizedTransfer D c)

/-- An original matching pair and cutoff tests on which each of the two
regular rows acquires the same multiplier. -/
def CutRows (s t : T.space) (g k : R.tests.space) : Prop :=
  ∃ (x x' : R.setup.source.At V) (y y' : R.setup.target.At V),
    R.src x = s ∧ R.src x' = t ∧ g - R.tgt y ∈ R.basis.stablyNull ∧
    k - R.tgt y' ∈ R.basis.stablyNull ∧
    R.data.matrix.family.MatchesAt (blocks V) x y ∧
    SameMultiplier R.data.matrix.family (blocks V) x x' y y'

end Geometric.RealizedTransfer

namespace Geometric.AuxiliaryTransfer

/-- The two test pairs are given in the same realized coordinates. -/
inductive CutRows {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} :
    {G : GlobalKGroup F} → {Z : GlobalCentralTorus G} → {ζ : Z.Character} →
    {T : GeometricTests ζ V} → {D : DistributionBasis ζ V T} →
    (E : AuxiliaryTransfer D) → T.space → T.space → E.tests.space → E.tests.space → Prop where
  | realized {L : Setting F} {Z : GlobalCentralTorus L.G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (R : RealizedTransfers (S := L) D) (e : ProperClass L V) {s t : T.space}
      {g k : (R.entry e).tests.space} (H : (R.entry e).CutRows s t g k) :
      CutRows (R.proper.aux e) s t g k

end Geometric.AuxiliaryTransfer

namespace Descent.GeometricCoefficients.System

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i : S.Inner)

/-- Rational invariant expansions and individual child expansions on uncut
tests. The cutoffs act on their finitely many rows by retaining a label
or killing the row. The transfer conditions use regular orbital rows. -/
structure ClassLocalization (O : (S.input i.val).Class)
    (A : CoefficientCase.{0,0,0,0} F) (P : Finset (A.ζ.Part A.V))
    (raw : (S.input i.val).ordinary.Q → A.T.space) (cut : A.T.space → A.T.space) where
  level : V = A.V
  label : A.ζ.SS A.V → Option ↥(rationalClasses O)
  rational : ∀ (C : ↥(rationalClasses O)) f,
    (S.input i.val).coeff ⟨C.val, Set.image_subset_range _ _ C.property⟩ f =
      ∑ p ∈ P, ∑ γ ∈ (A.C.invariant orbital p).support,
        if label (A.D.semisimple ⟨p,γ⟩) = some C then
          A.C.invariant orbital p γ * (A.D.A p γ).val (raw f) else 0
  retain : ∀ f, ∀ p ∈ P, ∀ γ ∈ (A.C.invariant orbital p).support,
    (A.D.A p γ).val (cut (raw f)) =
      if label (A.D.semisimple ⟨p,γ⟩) = none then 0 else (A.D.A p γ).val (raw f)
  σ : (S.family i.val).J ≃ A.C.proper.reps.Index
  weight : ∀ j, Coefficient.mwCoefficient ((S.family i.val).term j).globalData =
    (A.C.proper.aux (σ j)).weight
  original : ∀ j, (S.input (S.child i.val j).val).ordinary.Q →ₗ[ℂ]
    (A.C.proper.aux (σ j)).tests.space
  localize : ∀ j, Module.End ℂ (A.C.proper.aux (σ j)).tests.space
  lowerLabel : ∀ j, A.C.proper.Pair →
    Option ↥(endoscopicClasses ((S.family i.val).term j).charts O)
  childExpansion : ∀ j (B : ↥(endoscopicClasses ((S.family i.val).term j).charts O)) g,
    S.SA (S.child i.val j) B.val g =
      ∑ p ∈ P, ∑ x ∈ (A.C.lowerFibre orbital p).support,
        if lowerLabel j x.val.1 = some B then
          A.C.lowerFibre orbital p x * A.auxiliaryAt (σ j) (original j g) x.val.1 else 0
  lowerRetain : ∀ j g, ∀ p ∈ P, ∀ x ∈ (A.C.lowerFibre orbital p).support,
    A.auxiliaryAt (σ j) (localize j (original j g)) x.val.1 =
      if lowerLabel j x.val.1 = none then 0 else A.auxiliaryAt (σ j) (original j g) x.val.1
  regular : ∀ j f, AuxiliaryTransfer.CutRows (A.C.proper.aux (σ j)) (raw f) (cut (raw f))
    (original j (S.lowerTest i j f)) (localize j (original j (S.lowerTest i j f)))

end Descent.GeometricCoefficients.System

/-- Simultaneous restriction at the original set of places using a common
test cutoff and separate local transfer coordinates for each entry. -/
def MWClassLocalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (S : System.{u} F V)
    (i j : S.Inner) (O : (S.input i.val).Class) (R : (S.input j.val).Class), HEq O R →
    ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D₁ D₂ : DistributionBasis ζ V T}
      (C₁ : CoefficientFamilies.{0,0,0,0} D₁) (C₂ : CoefficientFamilies.{0,0,0,0} D₂)
      (P : Finset (ζ.Part V)) (a : (S.input i.val).ordinary.Q → T.space)
      (b : (S.input j.val).ordinary.Q → T.space) (cut : T.space → T.space),
    let A : CoefficientCase.{0,0,0,0} F := ⟨G,Z,ζ,V,T,D₁,C₁⟩
    let B : CoefficientCase.{0,0,0,0} F := ⟨G,Z,ζ,V,T,D₂,C₂⟩
    (∀ f g, HEq f g → a f = b g) →
    S.ClassLocalization i O A P a cut → S.ClassLocalization j R B P b cut →
    ∀ f g, HEq f g → ∃ t : T.space,
      Nonempty (S.RestrictionFromUnits i O A P f t) ∧
      Nonempty (S.RestrictionFromUnits j R B P g t)

end Langlands.Stabilization

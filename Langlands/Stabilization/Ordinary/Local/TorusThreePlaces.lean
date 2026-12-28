import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.Stabilization.Ordinary.Local.TorusLocalVanishing

/-! # Vanishing on a torus with three identified completions -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u z w

namespace FullCompletion

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (P Q : FullCompletion F E) (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Local torus points over the lower field. -/
abbrev Points := affinePoints T.toGrp (CommAlgCat.of F (P.v.adicCompletion F))

/-- Evaluate a splitting-field character after extending a local point. -/
def value (x : P.Points T) (ψ : characterLattice (baseChanged F E T)) :=
  letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  characterValuesAt F E (P.v.adicCompletion F) (P.w.1.adicCompletion E) T x ψ

/-- A character description of the regular locus. -/
def locus {I : Type z} (χ : I → characterLattice (baseChanged F E T)) : Set (P.Points T) :=
  {x | ∀ i, P.value T x (χ i) ≠ 1}

/-- The local functions agree on regular points corresponding under the
identification of split character values. -/
def Agree (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E)
    {I : Type z} (χ : I → characterLattice (baseChanged F E T))
    (a : P.Points T → ℂ) (b : Q.Points T → ℂ) : Prop :=
  ∀ (x : P.Points T) (y : Q.Points T), y ∈ Q.locus T χ →
    (∀ ψ, Units.map f.toMonoidHom (P.value T x ψ) = Q.value T y ψ) → a x = b y

/-- Completion of a rational point. -/
abbrev loc := GaloisPoint.extend F (P.v.adicCompletion F) T.toGrp

end FullCompletion

/-- The sum and inversion identities on the regular loci imply local
vanishing at the first of three isomorphic full completions. -/
def TorusThreePlacesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (P Q U : FullCompletion F E)
      (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E)
      (g : P.w.1.adicCompletion E ≃+* U.w.1.adicCompletion E),
      P.Compatible Q f → P.Compatible U g →
      P.v ≠ Q.v → P.v ≠ U.v → Q.v ≠ U.v →
    ∀ (V : Finset (FinitePlace F)) (W : Finset (FinitePlace E)),
      P.v ∈ V → Q.v ∈ V → U.v ∈ V → P.w.1 ∉ W → Q.w.1 ∉ W → U.w.1 ∉ W →
      (∀ v ∈ W, v.under (𝓞 F) ∈ V) →
    ∀ (I : Type z) [Finite I] (χ : I → characterLattice (baseChanged F E T)),
      (∀ i, χ i ≠ 0) →
      letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F (P.v.adicCompletion F))
      ∀ (a : P.Points T → ℂ) (b : Q.Points T → ℂ) (c : U.Points T → ℂ),
        ContinuousOn a (P.locus T χ) → P.Agree Q T f χ a b → P.Agree U T g χ a c →
        (∀ x ∈ P.locus T χ, a x + a x⁻¹ = 0) →
      ∀ (J : Type w) [Fintype J] (r : J → affinePoints T.toGrp (CommAlgCat.of F F) → ℂ),
        (∀ j, IsRetainedTerm F E T W χ (r j)) →
        (∀ y, (∀ i, rationalCharacter F E T (χ i) y ≠ 1) →
          (∀ v : FinitePlace E, Outside V v → ∀ ψ,
            v.valuation E (rationalCharacter F E T ψ y : E) = 1) →
          a (P.loc T y) + b (Q.loc T y) + c (U.loc T y) + ∑ j, r j y = 0) →
        ∀ x ∈ P.locus T χ, a x = 0

end Langlands.Stabilization.Ordinary.Local

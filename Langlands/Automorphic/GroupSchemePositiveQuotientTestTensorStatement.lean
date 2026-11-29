import Langlands.Automorphic.GroupSchemeNormOneProduct
import Langlands.Automorphic.GroupSchemePositiveQuotientTestLiftStatement
import Langlands.HarmonicAnalysis.Basic

/-! # Compactly supported tensors on the positive split-centre quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped BigOperators CategoryTheory.MonObj CompactlySupported ContDiff Manifold

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis

set_option maxRecDepth 1024 in
/-- A compactly supported quotient test is exactly a finite sum of products of smooth
compactly supported infinite factors and Schwartz–Bruhat finite factors. One such
sum uses the actual infinite slices and the indicators of finitely many finite cosets. -/
def GroupSchemePositiveQuotientTestTensorStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom]
    {d m : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (A : NormOneLieAtlas F G hsmooth m)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral i),
    letI := A.chartedSpace
    let D := normOneProduct F G T i hi I e hc
    ∀ f : C_c(normOneSubgroup F G, ℂ),
      let IsTest := IsPositiveQuotientTestFunction F G T i hi I e hc f
      (IsTest ↔
        ∃ (n : ℕ) (a : Fin n → C_c(infiniteNormOneSubgroup F G, ℂ))
          (b : Fin n → SchwartzBruhat (FiniteAdelicGroupPoints F G)),
          (∀ j, ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (a j)) ∧
          ∀ x y, f (D (x, y)) = ∑ j, a j x * b j y) ∧
      (IsTest →
        ∃ (L : OpenSubgroup (FiniteAdelicGroupPoints F G))
          (S : Finset (FiniteAdelicGroupPoints F G ⧸ L.toSubgroup)),
          IsCompact (L : Set (FiniteAdelicGroupPoints F G)) ∧
          (∀ q ∈ S,
            HasCompactSupport (fun x => f (D (x, q.out))) ∧
            ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => f (D (x, q.out)))) ∧
          ∀ x y, f (D (x, y)) = ∑ q ∈ S,
            f (D (x, q.out)) *
              Set.indicator
                {b | (QuotientGroup.mk b : FiniteAdelicGroupPoints F G ⧸ L.toSubgroup) = q}
                (fun _ => (1 : ℂ)) y)

end Langlands.Automorphic.GroupSchemeFunctions

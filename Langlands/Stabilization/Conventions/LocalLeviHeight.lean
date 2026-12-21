import Langlands.Endoscopy.Weighted.TwistedHeight
import Langlands.Endoscopy.Weighted.LocalVertices
import Langlands.Endoscopy.Weighted.WeightHull

/-! # Local heights in logarithmic and valuation units -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.Weighted GMFamily

universe u v w

local instance heightPointTopology {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) :=
  Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X

/-- Every element of the unipotent factor in a twisted chamber comes from
a unipotent group mapping to the ordinary parabolic. -/
def matchesUnipotent {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    {L : LocalFieldIntegralModel F G} {i : M ⟶ G} (P : LocalParabolic L i)
    (N : Subgroup (rationalPoints G)) : Prop :=
  ∃ (U : GroupScheme (Spec (CommRingCat.of F))) (_ : IsUnipotent U) (j : U ⟶ P.P),
    N ≤ (rationalPoints.map (j ≫ P.p)).range

/-- The ordinary local parabolic uses valuation units. Its projection gives
the twisted logarithmic height after scaling by the logarithm of the residue
cardinality. Compare the two weights for a matching list of chambers. -/
def LocalLeviHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] (_hG : IsConnectedReductive G)
    (_hM : IsConnectedReductive M) (X : Type v) (B : TwistedSpace (rationalPoints G) X)
    (U : TwistedUnit B) (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    (D : TwistedHeightData B U M R a) (δ : M ≅ M) (i : M ⟶ G),
    (∀ m, D.θ m = rationalPoints.map δ.hom m) → D.embedM = rationalPoints.map i →
    let c := Real.log (LocalField.residueCardinality F : ℝ)
    (∀ χ : rationalCharacters M, characterRestrict δ.hom χ = χ ↔
      ∀ m, rationalCharacterEval χ (D.θ m) = rationalCharacterEval χ m) ∧
    (∀ (C : Finset E), C ∈ parabolics R a → ∀ P : LocalParabolic D.ambient i,
      matchesUnipotent P (D.N C) → ∀ g : rationalPoints G,
      D.height g C = c • D.project (P.height g) ∧
      (∀ χ : fixedCharacters M D.θ, D.pair χ (D.height g C) = c * P.height g χ.val) ∧
      (δ = Iso.refl M → ∀ χ : rationalCharacters M,
        ∃ h : ∀ m, rationalCharacterEval χ (D.θ m) = rationalCharacterEval χ m,
          D.pair ⟨χ, h⟩ (D.height g C) = c * P.height g χ)) ∧
    (IsRootSet R → IsLeviSpace R a → ∀ (L : LocalParabolics D.ambient i)
      (e : ↥(parabolics R a) ≃ Fin (L.n + 1)),
      (∀ C, matchesUnipotent (L.chart (e C)) (D.N C.val)) →
      ∀ g : rationalPoints G, IsPositiveOrthogonalSet R a (-(D.height g)) →
      twistedWeight R a (D.height g) =
        ((c ^ Module.finrank ℝ (relativeSpace R a) * projectedWeight (relativeSpace R a)
          (fun j => ((L.vertex D.project g j : a) : E)) : ℝ) : ℂ))

end Langlands.Stabilization.Conventions

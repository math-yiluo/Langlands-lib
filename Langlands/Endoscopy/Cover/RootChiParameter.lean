import Langlands.Endoscopy.Cover.ChiParameter
import Langlands.GroupScheme.Reductive.RootDatum

/-! # The χ-data cochain on the roots of a maximal torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor

universe u v w

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {I : Type v}

/-- Root pairings on the lattices of a torus over its splitting field. -/
abbrev SplitPairing (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) :=
  RootPairing I ℤ (splitCharacters F K T)
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))

local instance coverBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The root datum of the given inclusion after base change. -/
def IsSplitPairingOf (i : T.toGrp ⟶ G) (P : SplitPairing F K T I) : Prop :=
  IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P

variable {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)

/-- Apply reciprocity on the stabilizer of the root. Only values on that subgroup enter. -/
def weilChi (χ : splitCharacters F K T → Kˣ → ℂˣ) (α : splitCharacters F K T) (w : W) : ℂˣ :=
  χ α (art (plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) α) w)

variable {i : T.toGrp ⟶ G} (D : CoverDatum F K T ↥(rootFinset K i))
  (P : SplitPairing F K T I) (b : P.Base)

/-- Positivity for the Borel subgroup of the dual group. -/
def IsBaseGauge (p : D.Gauge) : Prop := ∀ a, a ∈ p.pos ↔ basePositive P b a.val

/-- The classical and signed-set lists use the same roots and Weil elements. -/
def MatchesChiChoice (A : D.WeilChoice q) (Λ : Finset (splitCharacters F K T))
    (S : splitCharacters F K T → Finset W) (v₀ v₁ : splitCharacters F K T → W) : Prop :=
  Λ = A.reps.map (Function.Embedding.subtype _) ∧
    ∀ a ∈ A.reps, S a.val = A.trans a ∧ v₀ a.val = A.v₀ a ∧ v₁ a.val = A.v₁ a

/-- Comparison of choices in both directions and equality of cochains in the base gauge. -/
def RootChiFormulas [Fintype I] [TopologicalSpace K] : Prop :=
  let ρ := characterLattice.galoisRepresentation F K T
  let R := pairingRootFinset P
  let π := q.toMonoidHom
  R = rootFinset K i ∧ (∃! p, IsBaseGauge D P b p) ∧
  (∀ A : D.WeilChoice q, ∃ Λ S v₀ v₁,
    IsChiChoice π ρ R Λ S v₀ v₁ ∧ MatchesChiChoice q D A Λ S v₀ v₁) ∧
  (∀ Λ S v₀ v₁, IsChiChoice π ρ R Λ S v₀ v₁ →
    ∃ A : D.WeilChoice q, MatchesChiChoice q D A Λ S v₀ v₁) ∧
  ∀ χ, IsChiDatum ρ R χ → IsContinuousChiDatum ρ R χ →
    IsContinuousWeilChiDatum π ρ R (weilChi q art χ) ∧
    ∀ p, IsBaseGauge D P b p → ∀ A Λ S v₀ v₁, MatchesChiChoice q D A Λ S v₀ v₁ → ∀ w,
      AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w) =
        chiCochain π ρ P.toLinearMap R (weilChi q art χ) (basePositive P b) Λ S v₀ v₁ w

end

/-- In the root case the signed-set formula recovers the cochain of LS §§2.5–2.6. -/
def RootChiParameterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [TopologicalSpace K] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q) (art : Subgroup W → W → Kˣ),
    let D := CoverDatum.ofRoots hG hi hT
    D.IsArtinFamily q art → RootChiFormulas q art D P b

end Langlands.Endoscopy.Cover

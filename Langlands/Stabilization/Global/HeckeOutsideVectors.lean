import Langlands.Stabilization.Global.HeckeRamified
import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage

/-! # Enlarging the set of places to include a representation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global
universe u i r k z d a₁ b₁ c₁ y

/-- Compact averaging gives outside fixed vectors at sufficiently large
levels. Cofinality for individual data then covers every spectral index. -/
def HeckeOutsideVectorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G},
  (∀ {M : HaarData (AdelicGroupPoints F G)} {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (R : TestAction.{z} M Q) (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    Nontrivial R.V → D.CompatibleLevels L →
    ∀ᶠ S : Finset (Place F) in atTop, (∀ v, Sum.inl v ∈ S) →
      ∀ {τ : HeckeData.Symmetries F G} (B : D.ProductAt τ S),
        (∀ p ∉ finitePlacesIn S, B.K p ≤ L p) → ∃ x : R.V, x ≠ 0 ∧ R.Fixed B.outsideUnits x) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {A : FamilySystem.{u,i,r} D L a}
    (E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A)
    (level : ∀ e : A.E, ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F (A.group e) (.inr p)))
    (P : FamilySystem.PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y,k,z} E → Prop),
    (∀ e, (A.H e).CompatibleLevels (level e)) →
    (∀ (e : A.E) (V : Finset (Place F)), ∃ K, P K ∧ V ⊆ K.S ∧ Nonempty K.TensorModel ∧
      ∃ he : e ∈ K.U, ∀ p ∉ finitePlacesIn K.S, (K.B.target ⟨e,he⟩).K p ≤ level e p) →
    ∀ (l : E.I) (V : Finset (Place F)), ∃ K, P K ∧ V ⊆ K.S ∧ l ∈ K.active

end Langlands.Stabilization.Global

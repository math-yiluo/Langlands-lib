import Langlands.Geometry.Perverse.PureConstituents
import Langlands.Geometry.Perverse.FiniteLengthProof
import Langlands.Geometry.Perverse.WeightFiltrationProof
import Langlands.Geometry.Perverse.ArithmeticExtVanishingProof
import Langlands.Geometry.Perverse.FilteredWeightBoundsProof
import Langlands.Geometry.Perverse.GeometricSplittingProof

/-! # Weight filtrations by induction on simple constituents -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section Constituents

variable {C : Type*} [Category* C] [Abelian C] {P : C → Prop} {A B : C}

theorem OnSimpleSubquotients.of_mono (h : OnSimpleSubquotients P B) (f : A ⟶ B) [Mono f] :
    OnSimpleSubquotients P A := by
  intro T S i p hi hp
  exact h T S (i ≫ f) p inferInstance hp

theorem OnSimpleSubquotients.of_epi (h : OnSimpleSubquotients P A) (f : A ⟶ B) [Epi f] :
    OnSimpleSubquotients P B := by
  intro T S i p hi hp
  exact h (pullback f i) S (pullback.fst f i) (pullback.snd f i ≫ p) inferInstance inferInstance

/-- In a length category an isomorphism-invariant, extension-closed property
containing zero passes from the simple constituents to the whole object. -/
theorem LengthInduction.of_simple_subquotients (h : LengthInduction C)
    (Q : C → Prop) (hz : ∀ K, IsZero K → Q K)
    (hs : ∀ K, Simple K → P K → Q K) (hi : ∀ K L, (K ≅ L) → Q K → Q L)
    (he : ∀ S : ShortComplex C, S.ShortExact → Q S.X₁ → Q S.X₃ → Q S.X₂) :
    ∀ A, OnSimpleSubquotients P A → Q A := by
  refine h (fun K ↦ OnSimpleSubquotients P K → Q K) (fun K hK _ ↦ hz K hK)
    (fun K hK hp ↦ hs K hK (hp K K (𝟙 K) (𝟙 K) inferInstance inferInstance hK))
    (fun K L e ih hp ↦ hi K L e (ih (hp.of_mono e.hom))) ?_
  intro S hS ih₁ ih₃ hp
  have := hS.mono_f
  have := hS.epi_g
  exact he S hS (ih₁ (hp.of_mono S.f)) (ih₃ (hp.of_epi S.g))

end Constituents

attribute [local instance 30000] adicDerived

set_option maxHeartbeats 1000000 in
/-- Purity of the simple constituents gives a filtration with nondecreasing weights. -/
theorem PureConstituents.filtration {k : Type u} [Field k] [Fintype k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] {ι : PadicAlgCl ℓ →+* ℂ}
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {A : Heart ℓ X.left} (hp : PureConstituents ι X A) : ArithmeticWeightFiltration ι X 0 A.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let P : ObjectProperty (Db ℓ X.left) := ArithmeticWeightFiltration ι X 0
  obtain ⟨hf, hz, hi, he⟩ := weightFiltration k ℓ X ι 0 ((arithmeticExtVanishing k ℓ X ι).2 0)
  have hlen := finiteLength k (.inl inferInstance) ℓ Fact.out X.left X.hom
  refine hlen.of_simple_subquotients (fun K ↦ P K.obj)
    (fun K hK ↦ P.prop_of_isZero ((isZero_heart_iff ℓ K).mp hK)) ?_
    (fun K L e ↦ P.prop_of_iso ((heart ℓ X.left).ι.mapIso e)) ?_ A hp
  · intro K _ hK
    apply (hf K.obj).mp
    exact ⟨0, ⟨K.property.1⟩, ⟨K.property.2⟩, hK⟩
  · intro S hS h₁ h₃
    obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ h S).mp hS
    exact P.ext_of_isTriangulatedClosed₂ _ hδ h₁ h₃

set_option maxHeartbeats 1400000 in
/-- Apply the filtration criterion in the heart and in each perverse degree,
then deduce graded purity and geometric splitting for a pure complex. -/
theorem pureConstituents : PureConstituentsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro Y h h' ι
  refine ⟨fun _ hA ↦ hA.filtration, ?_⟩
  intro K hK
  have hf : FilteredPerverseCohomology ι X K := fun i ↦ (hK i).filtration
  refine ⟨hf, fun w hp ↦ ?_⟩
  have hg := (filteredWeightBounds k ℓ X ι K hf w).2.2.1.mp hp
  exact ⟨hg, (geometricSplitting k ℓ X ι w K hg).2.2⟩

end Langlands.Geometry.Perverse

import Langlands.Ngo.Nonstandard.StableDirectImage
import Langlands.Geometry.Perverse.GeometricBoundsProof

/-! # Extending the stable comparison across the elliptic boundary -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U Y : Scheme.{u}}

/-- All simple constituents have support meeting the open. Their supports
can be proper closed subsets. -/
def FactorsMeet (j : U ⟶ Y) (B : Heart ℓ Y) : Prop :=
  OnSimpleSubquotients (fun T => (closedSupport ℓ T.obj ∩ Set.range j.base).Nonempty) B

theorem factorsMeet_iff (F : Type u) [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (a : Y ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ Y) [IsOpenImmersion j] (hj : PreservesHeart ℓ j) (B : Heart ℓ Y) :
    FactorsMeet j B ↔ NoBoundarySubquotients (restrictHeart ℓ j hj) B := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian Y := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne Y a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, _, _, _, _, _, r, _⟩ := openIntermediate F hF ℓ hne Y U a j
  have := r.isLeftAdjoint
  constructor
  · intro h
    apply noBoundarySubquotients_of_simple (finiteLength F hF ℓ hne Y a)
    intro A S i p hi hp hs
    exact (meets_support_iff j hj S).mp (h A S i p hi hp hs)
  · intro h A S i p hi hp hs
    exact (meets_support_iff j hj S).mpr fun hz => Simple.not_isZero S (h i p hi hp hz)

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

section Geometric

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

theorem geometric_preservesHeart : PreservesHeart ℓ X.hom.geometricFiberProj := by
  intro K
  obtain ⟨h, h'⟩ := ((geometricBounds k ℓ X).2 K.obj).2 0
  exact ⟨h.mp K.property.1, h'.mp K.property.2⟩

/-- For each geometric simple constituent test the inverse image of the
elliptic open inside the geometric fibre. -/
def GeometricFactorsMeet (j : U ⟶ X.left) [IsOpenImmersion j] (B : Heart ℓ X.left) : Prop :=
  FactorsMeet (X.hom.geometricFiberProj ⁻¹ᵁ j.opensRange).ι
    ((restrictHeart ℓ X.hom.geometricFiberProj (geometric_preservesHeart X)).obj B)

/-- Geometric support control implies the arithmetic condition. -/
theorem GeometricFactorsMeet.arithmetic {j : U ⟶ X.left} [IsOpenImmersion j]
    {B : Heart ℓ X.left} (h : GeometricFactorsMeet X j B) : FactorsMeet j B := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hk : IsFiniteOrGeometric k := .inl inferInstance
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hne : ringChar (AlgebraicClosure k) ≠ ℓ := Fact.out
  let Z := geometricFiberOver X
  let p := X.hom.geometricFiberProj
  let V := p ⁻¹ᵁ j.opensRange
  have : TopologicalSpace.NoetherianSpace X.hom.geometricFiber :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace Z.left)
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨hj, _⟩ := openIntermediate k hk ℓ Fact.out X.left U X.hom j
  obtain ⟨hr, _⟩ := openIntermediate _ hE ℓ hne Z.left V.toScheme Z.hom V.ι
  apply (factorsMeet_iff k hk Fact.out X.hom j hj B).mpr
  have hp : PreservesHeart ℓ p := geometric_preservesHeart X
  apply noBoundarySubquotients_of_cover j hj (fun _ : Unit => p) (fun _ => hp)
    (fun _ => V.ι) (fun _ => hr) (fun x => ⟨(), p.surjective x⟩) (fun _ v => v.property)
    (hasMiddleCut k hk ℓ Fact.out X.left X.hom 0)
    (fun _ => hasMiddleCut _ hE ℓ hne Z.left Z.hom 0)
  exact fun _ => (factorsMeet_iff _ hE hne Z.hom V.ι hr _).mp h

end Geometric

open Counting

section Extension

private theorem extend_of_noBoundary {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {J : C ⥤ D} {I : D ⥤ C} {B : C} {S : D}
    (hi : IsOpenIntermediate J I) (hb : NoBoundarySubquotients J B)
    (h : Semisimplification (J.obj B) S) : Semisimplification B (I.obj S) := by
  have : J.IsRightAdjoint := by
    obtain ⟨_, _, _, l, _⟩ := hi
    exact l.isRightAdjoint
  have := J.additive_of_preserves_binary_products
  exact lift_semisimplification hi hb h

variable {j : U ⟶ Y} [IsOpenImmersion j] {hj : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y}

/-- For a sheaf whose simple factors meet the open, intermediate extension
of the semisimplification on the open gives a semisimplification on the base. -/
theorem FactorsMeet.extend (a : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (hi : IsOpenIntermediate (restrictHeart ℓ j hj) I)
    {B : Heart ℓ Y} (hb : FactorsMeet j B) {K S : Heart ℓ U}
    (e : (restrictHeart ℓ j hj).obj B ≅ K) (h : Semisimplification K S) :
    Semisimplification B (I.obj S) := by
  have hk : IsFiniteOrGeometric k := .inl inferInstance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian Y := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle k hk ℓ Fact.out Y a
  let := abelianMiddle k hk ℓ Fact.out U (j ≫ a)
  exact extend_of_noBoundary hi ((factorsMeet_iff k hk Fact.out a j hj B).mp hb)
    (h.iso e.symm (Iso.refl _))

end Extension

section Stable

variable {X Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    {D : PerverseAction.{u,v} ℓ X} {E : PerverseAction.{u,w} ℓ X}
    {j : X.left ⟶ Z.left} [IsOpenImmersion j] {hj : PreservesHeart ℓ j}
    {I : Heart ℓ X.left ⥤ Heart ℓ Z.left} {K L : ℤ → Heart ℓ X.left}
    (h : StableComparison D E) (hK : D.Stable K) (hL : E.Stable L)
    (hi : IsOpenIntermediate (restrictHeart ℓ j hj) I)

include h hK hL hi

omit [IsSeparated Z.hom] in
/-- Compare extended gradings through identifications on the elliptic open
and support control for the actual extensions. -/
theorem StableComparison.extend {B C : ℤ → Heart ℓ Z.left}
    (e : ∀ i, (restrictHeart ℓ j hj).obj (B i) ≅ K i)
    (f : ∀ i, (restrictHeart ℓ j hj).obj (C i) ≅ L i)
    (hb : ∀ i, FactorsMeet j (B i)) (hc : ∀ i, FactorsMeet j (C i)) : GradedComparison B C := by
  intro i
  obtain ⟨S, hk, hl⟩ := h.graded hK hL i
  exact ⟨I.obj S, (hb i).extend Z.hom hi (e i) hk, (hc i).extend Z.hom hi (f i) hl⟩

variable (hb : ∀ i, GeometricFactorsMeet Z j (I.obj (K i)))
    (hc : ∀ i, GeometricFactorsMeet Z j (I.obj (L i)))
include hb hc

/-- The arithmetic comparison on the larger base with geometric hypotheses
on the intermediate extensions of the fine summands. -/
theorem StableComparison.fineExtension :
    GradedComparison (fun i => I.obj (K i)) (fun i => I.obj (L i)) := by
  obtain ⟨e⟩ := hi.1.1
  exact h.extend hK hL hi (fun i => e.app (K i)) (fun i => e.app (L i))
    (fun i => (hb i).arithmetic Z) (fun i => (hc i).arithmetic Z)

/-- The two stalk traces agree at every base point, including the boundary.
Allow a common shift in each degree and sum over any finite range. -/
theorem StableComparison.fineTrace_eq (n : ℕ) (y : Z.hom.fieldPoints (FiniteField.galoisExtension k n))
    (s : Finset ℤ) (shift : ℤ → ℤ) :
    ∑ i ∈ s, arithmeticTrace ℓ Z n y ((I.obj (K i)).obj⟦shift i⟧) =
    ∑ i ∈ s, arithmeticTrace ℓ Z n y ((I.obj (L i)).obj⟦shift i⟧) := by
  apply Finset.sum_congr rfl
  intro i _
  exact arithmeticTrace_shift_of_common ℓ Z n y (shift i) (h.fineExtension hK hL hi hb hc i)

end Stable

end Langlands.Ngo.Nonstandard

import Langlands.Geometry.Perverse.LisseDualImage
import Langlands.Geometry.Perverse.DualImageLocalization
import Langlands.Geometry.Perverse.SimpleLisseRealizationProof
import Langlands.Geometry.Perverse.SimpleStratumProof
import Langlands.Geometry.Perverse.FiniteLengthProof
import Langlands.Geometry.Perverse.PerverseExtensionsProof

/-! # The dual of every Weil realization is realizable -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

set_option maxHeartbeats 1200000 in
private lemma shiftedDualModel [IsAffine X.left] [IrreducibleSpace X.left]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (M : Modules ℓ X.left)
    (hM : ProEtale.IsLocallyFree (coeff ℓ X.left) M) (hi : IrreducibleLisse ℓ M) :
    hasDualModel ℓ X (shiftedLisse ℓ d M hM) := by
  let E := adicSheafEquivCondensedMod ℓ X.left
  let G : LisseSheaf ℓ X.left := ⟨E.inverse.obj M, hi.adic.1⟩
  let L := lisseComplex ℓ X.left G
  have hL : hasDualModel ℓ X L := irreducibleDualImage X d G hi.adic
  let e : L⟦(d : ℤ)⟧ ≅ shiftedLisse ℓ d M hM := ObjectProperty.isoMk _
    (((boundedConstructible (coeff ℓ X.left)).ι.commShiftIso (d : ℤ)).app L ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso
        ((DerivedCategory.singleFunctor _ 0).mapIso (E.counitIso.app M)) ≪≫
      ((DerivedCategory.singleFunctors (Modules ℓ X.left)).shiftIso
        (d : ℤ) (-(d : ℤ)) 0 (by omega)).app M)
  exact (hasDualModel ℓ X).prop_of_iso e ((hasDualModel ℓ X).le_shift (d : ℤ) L hL)

omit [IsSeparated X.hom] in
set_option maxHeartbeats 1400000 in
private lemma fromSimple (P : ObjectProperty (Db ℓ X.left))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hs : ∀ A : Heart ℓ X.left, Simple A → P A.obj) (K : Db ℓ X.left) : P K := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have hA : ∀ A : Heart ℓ X.left, P A.obj := by
    have hlen := finiteLength k (.inl inferInstance) ℓ Fact.out X.left X.hom
    refine hlen (fun A ↦ P A.obj)
      (fun A hA ↦ P.prop_of_isZero ((isZero_heart_iff ℓ A).mp hA)) hs
      (fun _ _ e ↦ P.prop_of_iso ((heart ℓ X.left).ι.mapIso e)) ?_
    intro S hS h₁ h₃
    obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ h S).mp hS
    exact P.ext_of_isTriangulatedClosed₂ _ hδ h₁ h₃
  have he : ExtensionStable P := ⟨inferInstance, inferInstance, inferInstance⟩
  exact ((perverseExtensions k (.inl inferInstance) ℓ Fact.out X.left X.hom K).2 P he
    (fun i ↦ P.le_shift (-i) _ (hA ((perverseCohomology ℓ X.left h i).obj K)))).1

omit [Fintype k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
private lemma boundary_lt {Y U Z : Scheme.{u}} (f : Y ⟶ X.left) [IsClosedImmersion f]
    (C : TopologicalSpace.Closeds X.left) (hf : Set.range f.base ⊆ C)
    (i : Z ⟶ Y) [IsClosedImmersion i] (j : U ⟶ Y) [Nonempty U]
    (hd : Disjoint (Set.range j.base) (Set.range i.base)) :
    (⟨Set.range (i ≫ f).base, (i ≫ f).isClosedEmbedding.isClosed_range⟩ :
      TopologicalSpace.Closeds X.left) < C := by
  refine lt_of_le_not_ge (fun _ ⟨z, hz⟩ ↦ hf ⟨i z, hz⟩) fun h ↦ ?_
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  obtain ⟨z, hz⟩ := h (hf ⟨j u, rfl⟩)
  exact Set.disjoint_left.mp hd ⟨u, rfl⟩ ⟨z, f.isClosedEmbedding.injective hz⟩

omit [IsSeparated X.hom] in
set_option maxHeartbeats 2200000 in
private lemma byClosedSupport (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (C : TopologicalSpace.Closeds X.left) :
    ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (g : Z ⟶ X) [IsClosedImmersion g.left],
      Set.range g.left.base ⊆ C → ∀ K : Db ℓ Z.left, hasDualModel ℓ Z K := by
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  intro Z _ _ _ g _ hg
  apply fromSimple Z (hasDualModel ℓ Z)
  intro A hA
  obtain ⟨Y, i, hi, r, b, _, _, _, U, d, _, ha, hu, hd, h, I, B, M, hM,
    hI, _, hm, ⟨e⟩, ⟨v⟩⟩ := simpleStratum k (.inl inferInstance) ℓ Fact.out Z.left Z.hom A
  let W := Over.mk (i ≫ Z.hom)
  let f : W ⟶ Z := Over.homMk i
  have : LocallyOfFiniteType W.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ Z.hom))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (i ≫ Z.hom))
  have : IsSeparated W.hom := inferInstanceAs (IsSeparated (i ≫ Z.hom))
  have : IsClosedImmersion f.left := hi
  let j := overRestrictι W U
  let t := overClosedComplement j
  have : IsAffine (overRestrict W U).left := ha
  have : IrreducibleSpace (overRestrict W U).left := hu
  have : SmoothOfRelativeDimension d (overRestrict W U).hom := hd
  have hc : IsCompl (Set.range j.left.base) (Set.range t.left.base) :=
    (isCompl_range_overClosedComplement j).symm
  refine (hasDualModel ℓ Z).prop_of_iso ((heart ℓ Z.left).ι.mapIso v.symm)
    (hasDualModel.push f r (K := (I.obj B).obj) ?_)
  refine hasDualModel.openClosed j t hc (I.obj B).obj ?_ ?_
  · obtain ⟨u⟩ := hI.1.1
    exact (hasDualModel ℓ (overRestrict W U)).prop_of_iso
      (((heart ℓ U.toScheme).ι.mapIso (u.app B)) ≪≫ e).symm
      (shiftedDualModel (overRestrict W U) d M hM hm)
  · have : IsClosedImmersion (t ≫ f ≫ g).left := by
      rw [Over.comp_left, Over.comp_left]
      infer_instance
    have hlt := boundary_lt X (f.left ≫ g.left) C
      (fun _ ⟨y, hy⟩ ↦ hg ⟨f.left.base y, hy⟩) t.left j.left hc.disjoint
    exact ih _ hlt _ (t ≫ f ≫ g) subset_rfl _

/-- The essential image of the arithmetic realization is closed under Weil duality. -/
theorem dualImage (K : Db ℓ X.left) : hasDualModel ℓ X K := by
  have : IsClosedImmersion (𝟙 X : X ⟶ X).left := by rw [Over.id_left]; infer_instance
  exact byClosedSupport X ℓ ⊤ X (𝟙 X) (Set.subset_univ _) K

end Langlands.Geometry.Perverse.WeightAmplification

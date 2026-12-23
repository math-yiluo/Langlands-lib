import Langlands.Geometry.Perverse.AffineUpper
import Langlands.Geometry.Perverse.AffineArtinProof
import Langlands.Geometry.Perverse.SupportDimensionProof
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.MiddleTruncationProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.TStructure
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-! # Affine right t-exactness by relative Artin vanishing -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open DerivedCategory DerivedCategory.TStructure

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

/-- Both parts of an ordinary cut inherit an upper middle perverse bound. -/
lemma le_ordinary_parts [TopologicalSpace.NoetherianSpace Y]
    (T : Triangle (Db ℓ Y)) (ht : T ∈ distTriang _) (b n : ℤ)
    (ha : T.obj₁.obj.IsLE (b - 1)) (hc : T.obj₃.obj.IsGE b) (h : le ℓ Y n T.obj₂) :
    le ℓ Y n T.obj₁ ∧ le ℓ Y n T.obj₃ := by
  let Q := ProEtale.boundedConstructible (coeff ℓ Y)
  constructor
  · intro x i hi
    by_cases hbi : i < b
    · have : IsIso ((homologyFunctor _ i).map T.mor₁.hom) :=
        @isIso_homologyFunctor_map_mor₁_of_isLE_of_isGE _ _ _ _
          (Q.ι.mapTriangle.obj T) ht b i hbi ha hc
      let e := asIso ((homologyFunctor _ i).map T.mor₁.hom)
      exact h x i fun hz ↦ hi (((fiber ℓ Y x).mapIso e).isZero_iff.mpr hz)
    · exact (hi ((fiber ℓ Y x).map_isZero (isZero_of_isLE T.obj₁.obj (b - 1) i (by omega)))).elim
  · intro x i hi
    by_cases hbi : b ≤ i
    · have : IsIso ((homologyFunctor _ i).map T.mor₂.hom) :=
        @isIso_homologyFunctor_map_mor₂_of_isLE_of_isGE _ _ _ _
          (Q.ι.mapTriangle.obj T) ht b i hbi ha hc
      let e := asIso ((homologyFunctor _ i).map T.mor₂.hom)
      exact h x i fun hz ↦ hi (((fiber ℓ Y x).mapIso e).isZero_iff.mp hz)
    · exact (hi ((fiber ℓ Y x).map_isZero (isZero_of_isGE T.obj₃.obj b i (by omega)))).elim

/-- Split off the last ordinary degree in the bounded constructible category. -/
private lemma ordinaryStep [TopologicalSpace.NoetherianSpace Y]
    (K : Db ℓ Y) (a b : ℤ) (ha : K.obj.IsGE a) (hb : K.obj.IsLE b) :
    ∃ (A B : Db ℓ Y) (f : A ⟶ K) (g : K ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _ ∧ A.obj.IsGE a ∧ A.obj.IsLE (b - 1) ∧
        B.obj.IsGE b ∧ B.obj.IsLE b := by
  let Q := ProEtale.boundedConstructible (coeff ℓ Y)
  let A : Db ℓ Y := ⟨_, (ordinary_truncations ℓ K (b - 1)).1⟩
  let B : Db ℓ Y := ⟨_, (ordinary_truncations ℓ K b).2⟩
  let δ := (t.truncGEδLE (b - 1) b (by omega)).app K.obj
  refine ⟨A, B, ObjectProperty.homMk ((t.truncLEι (b - 1)).app K.obj),
    ObjectProperty.homMk ((t.truncGEπ b).app K.obj),
    ObjectProperty.homMk (δ ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app A), ?_,
    inferInstanceAs (t.IsGE ((t.truncLE (b - 1)).obj K.obj) a),
    inferInstanceAs (t.IsLE ((t.truncLE (b - 1)).obj K.obj) (b - 1)),
    inferInstanceAs (t.IsGE ((t.truncGE b).obj K.obj) b),
    inferInstanceAs (t.IsLE ((t.truncGE b).obj K.obj) b)⟩
  change Triangle.mk ((t.truncLEι (b - 1)).app K.obj) ((t.truncGEπ b).app K.obj)
    ((δ ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app A) ≫
    (Q.ι.commShiftIso (1 : ℤ)).hom.app A) ∈ distTriang _
  rw [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id δ]
  exact t.triangleLEGE_distinguished (b - 1) b (by omega) K.obj

/-- To preserve the upper bound at a fixed cut, a triangulated functor need only
preserve it on objects with one possible nonzero ordinary cohomology sheaf. -/
lemma le_of_ordinary_degrees [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace X] (hx : HasMiddleCut ℓ X 0)
    (P : Db ℓ Y ⥤ Db ℓ X) [P.CommShift ℤ] [P.IsTriangulated] (n : ℤ)
    (hs : ∀ (K : Db ℓ Y) (b : ℤ), b ≤ n → K.obj.IsGE b → K.obj.IsLE b →
      le ℓ Y n K → le ℓ X n (P.obj K)) (K : Db ℓ Y) (hK : le ℓ Y n K) :
    le ℓ X n (P.obj K) := by
  obtain ⟨a, ha⟩ := K.property.1.1
  suffices aux : ∀ (r : ℕ) (b : ℤ) (L : Db ℓ Y), b ≤ n → L.obj.IsGE (b - r) → L.obj.IsLE b →
      le ℓ Y n L → le ℓ X n (P.obj L) from
    aux (n - a).toNat n K le_rfl (t.isGE_of_ge _ _ a (by omega)) (ordinary_of_le ℓ K n hK) hK
  intro r
  induction r with
  | zero =>
    intro b L hb hl hu hL
    exact hs L b hb (by simpa using hl) hu hL
  | succ r ih =>
    intro b L hb hl hu hL
    obtain ⟨A, B, f, g, h, ht, ha, ha', hc, hc'⟩ := ordinaryStep ℓ L _ b hl hu
    let T := Triangle.mk f g h
    obtain ⟨hA, hB⟩ := le_ordinary_parts ℓ T ht b n ha' hc hL
    have ha'' : A.obj.IsGE (b - 1 - r) := t.isGE_of_ge _ _ (b - ↑(r + 1)) (by omega)
    let s := middleTStructure ℓ X hx
    exact (s.isLE₂ _ (P.map_distinguished T ht) n
      ⟨ih (b - 1) A (by omega) ha'' ha' hA⟩ ⟨hs B b hb hc hc' hB⟩).le

/-- Pullback to a subscheme preserves concentration in one ordinary degree. -/
lemma pull_concentrated [TopologicalSpace.NoetherianSpace Z] (i : Z ⟶ Y) [IsImmersion i]
    (K : Db ℓ Y) (b : ℤ) (hl : K.obj.IsGE b) (hu : K.obj.IsLE b) :
    ((pull ℓ i).obj K).obj.IsGE b ∧ ((pull ℓ i).obj K).obj.IsLE b := by
  let L := (pull ℓ i).obj K
  have hz (q : ℤ) (h : IsZero ((ordinary ℓ Y q).obj K)) : IsZero ((ordinary ℓ Z q).obj L) :=
    (isZero_iff_fibers ℓ _ (ordinary_constructible ℓ L q)).mpr fun z ↦
      (isZero_stalk_pull_iff ℓ i K z q).mp ((fiber ℓ Y (i z)).map_isZero h)
  exact ⟨(isGE_iff L.obj b).mpr fun q hq ↦ hz q ((isGE_iff K.obj b).mp hl q hq),
    (isLE_iff L.obj b).mpr fun q hq ↦ hz q ((isLE_iff K.obj b).mp hu q hq)⟩

/-- Compute direct image on any closed subscheme containing the support. -/
def pushFromClosedSupport [TopologicalSpace.NoetherianSpace Y]
    (i : Z ⟶ Y) [IsClosedImmersion i] (f : Y ⟶ X) (r : PushStable ℓ i)
    (s : PushStable ℓ f) (p : PushStable ℓ (i ≫ f))
    (K : Db ℓ Y) (hc : closedSupport ℓ K ⊆ Set.range i.base) :
    (push ℓ f s).obj K ≅ (push ℓ (i ≫ f) p).obj ((pull ℓ i).obj K) := by
  have := (closedSupport_subset_iff_isIso ℓ i r K).mp hc
  refine (push ℓ f s).mapIso (asIso ((pullPush ℓ i r).unit.app K)) ≪≫ ?_
  exact ObjectProperty.isoMk _ ((rightDerivedLowerStarComp (Profinite.padicAlgClRingObj ℓ)
    i f).app ((pull ℓ i).obj K).obj)

private lemma affineSingle (hArtin : AffineArtinStatement.{u})
    {k : Type u} [Field k] (hk : IsFiniteOrGeometric k) (hne : ringChar k ≠ ℓ)
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] [TopologicalSpace.NoetherianSpace Y]
    (s : PushStable ℓ f) (n : ℤ) (K : Db ℓ Y) (b : ℤ) (hb : b ≤ n) (hl : K.obj.IsGE b)
    (hu : K.obj.IsLE b) (hK : le ℓ Y n K) : le ℓ X n ((push ℓ f s).obj K) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closedSupport ℓ K, isClosed_closure⟩
  let i := I.subschemeι
  have hc : Set.range i.base = closedSupport ℓ K := by
    rw [show i = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : TopologicalSpace.NoetherianSpace I.subscheme :=
    i.isClosedEmbedding.isInducing.noetherianSpace
  have hd : topologicalKrullDim I.subscheme ≤ ((n - b).toNat : ℕ∞) := by
    rw [i.isClosedEmbedding.isEmbedding.topologicalKrullDim_eq_range, hc]
    exact dim_closedSupport_le ℓ (f ≫ a) K b n hl hK
  let r := pushStable_of_separated ℓ hne (f ≫ a) i
  let p := pushStable_of_separated ℓ hne a (i ≫ f)
  let e := pushFromClosedSupport ℓ i f r s p K hc.ge
  obtain ⟨hl', hu'⟩ := pull_concentrated ℓ i K b hl hu
  have h := hArtin k hk ℓ hne X I.subscheme a (i ≫ f) p ((pull ℓ i).obj K) b
    (n - b).toNat hl' hu' hd
  rw [show b + ((n - b).toNat : ℤ) = n by omega] at h
  exact (le ℓ X n).prop_of_iso e.symm h

/-- Relative Artin vanishing in a single ordinary degree gives right
t-exactness for every bounded constructible complex. -/
theorem affineUpper_of_artin (hArtin : AffineArtinStatement.{u}) : AffineUpperStatement.{u} := by
  intro k _ hk ℓ _ hne X Y a _ _ _ f _ _ s K n hK
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Y := ⟨⟩
  let : (pull ℓ f).CommShift ℤ := by unfold pull; infer_instance
  have : (pull ℓ f).IsTriangulated := by unfold pull; infer_instance
  let := (pullPush ℓ f s).rightAdjointCommShift ℤ
  have := (pullPush ℓ f s).commShift_of_leftAdjoint ℤ
  have := (pullPush ℓ f s).isTriangulated_rightAdjoint
  exact le_of_ordinary_degrees ℓ (hasMiddleCut k hk ℓ hne X a 0) (push ℓ f s) n
    (affineSingle ℓ hArtin hk hne a f s n) K hK

/-- Affine direct image preserves the upper middle perverse bound at every cut. -/
theorem affineUpper : AffineUpperStatement.{u} := affineUpper_of_artin affineArtin

end Langlands.Geometry.Perverse

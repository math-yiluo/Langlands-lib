import Langlands.Geometry.Perverse.DualizingVanishingProof
import Langlands.Geometry.Perverse.IntegralSupportProof
import WeilConjectures.TraceFormula.KunnethVerdier
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The upper middle bound on external products -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing DerivedCategory.TStructure
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]

section

variable {X S T W : Scheme.{u}}

private lemma pullCompLE (f : S ⟶ T) (g : T ⟶ X) (K : Db ℓ X) (m : ℤ) :
    ((pull ℓ (f ≫ g)).obj K).obj.IsLE m ↔
      ((pull ℓ f).obj ((pull ℓ g).obj K)).obj.IsLE m := by
  let e : ((pull ℓ (f ≫ g)).obj K).obj ≅ ((pull ℓ f).obj ((pull ℓ g).obj K)).obj :=
    (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) f g).app K.obj
  exact ⟨fun _ ↦ t.isLE_of_iso e m, fun _ ↦ t.isLE_of_iso e.symm m⟩

private lemma pullSquareLE (j : W ⟶ T) (p : T ⟶ X) (r : W ⟶ S) (i : S ⟶ X)
    (e : j ≫ p = r ≫ i) (K : Db ℓ X) (m : ℤ) (h : ((pull ℓ i).obj K).obj.IsLE m) :
    ((pull ℓ j).obj ((pull ℓ p).obj K)).obj.IsLE m := by
  rw [← pullCompLE, e, pullCompLE]
  exact isLE_pull ℓ r _ _ h

private lemma pullTensorLE [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (j : W ⟶ Y.left) (A B : Db ℓ Y.left) (m n : ℤ)
    (ha : ((pull ℓ j).obj A).obj.IsLE m) (hb : ((pull ℓ j).obj B).obj.IsLE n) :
    ((pull ℓ j).obj (A ⊗ B)).obj.IsLE (m + n) := by
  let e : ((pull ℓ j).obj A).obj ⊗ ((pull ℓ j).obj B).obj ≅
      ((pull ℓ j).obj (A ⊗ B)).obj :=
    Functor.Monoidal.μIso L((j)^*⟦Profinite.padicAlgClRingObj ℓ⟧) A.obj B.obj
  have : t.IsLE (((pull ℓ j).obj A).obj ⊗ ((pull ℓ j).obj B).obj) (m + n) :=
    DerivedCategory.isLE_tensor ((pull ℓ j).obj A).obj ((pull ℓ j).obj B).obj m n
  exact t.isLE_of_iso e _

private lemma smoothPiece [PerfectField k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (K : Db ℓ X) {n : ℤ} (hK : le ℓ X n K) (x : X) :
    ∃ (S : Scheme.{u}) (j : S ⟶ X) (d : ℕ), x ∈ Set.range j.base ∧
      SmoothOfRelativeDimension d (j ≫ a) ∧ ((pull ℓ j).obj K).obj.IsLE (n - d) := by
  let C : TopologicalSpace.Closeds X := ⟨closure {x}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have hi : Set.range i.base = closure {x} := by
    rw [show i = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IrreducibleSpace I.subscheme := by
    rw [i.isClosedEmbedding.toIsEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hi]
    exact isIrreducible_singleton.closure
  obtain ⟨U, d, _, hir, hs, hl⟩ := genericLissity k ℓ _ (i ≫ a) ((pull ℓ i).obj K)
  have : IrreducibleSpace U.toScheme := hir
  obtain ⟨y, hy⟩ : x ∈ Set.range i.base := hi.symm ▸ subset_closure (Set.mem_singleton x)
  obtain ⟨z⟩ : Nonempty U := inferInstance
  have hyz : y ⤳ z.val := by
    apply i.isClosedEmbedding.isInducing.specializes_iff.mp
    rw [hy, specializes_iff_mem_closure, ← hi]
    exact Set.mem_range_self _
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ i ≫ a) d
  refine ⟨U.toScheme, U.ι ≫ i, d, ⟨⟨y, hyz.mem_open U.isOpen z.property⟩, hy⟩, ?_, ?_⟩
  · rwa [Category.assoc]
  · apply (pullCompLE ℓ U.ι i K _).mpr
    have : IrreducibleSpace (Over.mk (U.ι ≫ i ≫ a)).left := hir
    apply (lisseSupportBound k ℓ (Over.mk (U.ι ≫ i ≫ a)) d hd _ hl n).mp
    exact le_pull ℓ U.ι _ _ (le_pull ℓ i _ _ hK)

private lemma leAtImage (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    (j : W ⟶ X) [LocallyOfFiniteType j] (K : Db ℓ X)
    {n : ℤ} (hK : le ℓ W n ((pull ℓ j).obj K)) (w : W) (q : ℤ)
    (hq : ¬ IsZero ((stalk ℓ X (j w) q).obj K)) :
    q ≤ n ∧ topologicalKrullDim (closure ({j w} : Set X)) ≤ ((n - q).toNat : ℕ∞) := by
  obtain ⟨hq', hd⟩ := hK w q (fun h ↦ hq ((stalkZero_pull_iff ℓ j K w q).mpr h))
  exact ⟨hq', (Scheme.Hom.topologicalKrullDim_closure_singleton_apply_le a j w).trans hd⟩

/-- Smooth pullback increases the upper middle bound by at most the relative dimension. -/
lemma le_pull_smooth [PerfectField k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (p : T ⟶ X) (e : ℕ) [SmoothOfRelativeDimension e p]
    (K : Db ℓ X) {n : ℤ} (hK : le ℓ X n K) : le ℓ T (n + e) ((pull ℓ p).obj K) := by
  intro z
  obtain ⟨S, i, d, hi, hs, h⟩ := smoothPiece ℓ a K hK (p z)
  have hz : z ∈ Set.range (pullback.fst p i) := by
    rw [Scheme.Pullback.range_fst]
    exact hi
  obtain ⟨w, rfl⟩ := hz
  have := SmoothOfRelativeDimension.smooth e p
  have := SmoothOfRelativeDimension.smooth d (i ≫ a)
  have := locallyOfFiniteType_of_comp i a
  have hd := topologicalKrullDim_le_of_smoothOfRelativeDimension
    (pullback.snd p i ≫ i ≫ a) (e + d)
  apply leAtImage ℓ (p ≫ a) (pullback.fst p i) _ _ w
  apply le_of_ordinary ℓ _ _ (e + d) hd
  rw [show n + e - ↑(e + d) = n - d by omega]
  exact pullSquareLE ℓ _ _ _ i pullback.condition K _ h

/-- An étale pullback preserves the upper middle bound at zero. -/
lemma le_pull_etale [PerfectField k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (p : T ⟶ X) [Etale p]
    (K : Db ℓ X) (hK : le ℓ X 0 K) : le ℓ T 0 ((pull ℓ p).obj K) := by
  simpa only [Nat.cast_zero, add_zero] using le_pull_smooth ℓ a p 0 K hK

end

variable [PerfectField k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 1500000 in
theorem externalUpper (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (A B : Db ℓ X.left)
    (ha : le ℓ X.left 0 A) (hb : le ℓ X.left 0 B) :
    le ℓ (X ⨯ X).left 0 (externalProduct ℓ (X := X) (Y := X) A B) := by
  intro z
  let p := (prod.fst : X ⨯ X ⟶ X).left
  let q := (prod.snd : X ⨯ X ⟶ X).left
  obtain ⟨S, i, d, hi, hs, hA⟩ := smoothPiece ℓ X.hom A ha (p z)
  obtain ⟨T, j, e, hj, ht, hB⟩ := smoothPiece ℓ X.hom B hb (q z)
  let f := i ≫ X.hom
  let g := j ≫ X.hom
  let u := pullback.map f g X.hom X.hom i j (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have h := isPullback_prod_left X X
  have hz : h.isoPullback.hom z ∈ Set.range u := by
    unfold u
    rw [Scheme.Pullback.range_map]
    change pullback.fst X.hom X.hom (h.isoPullback.hom z) ∈ Set.range i ∧
      pullback.snd X.hom X.hom (h.isoPullback.hom z) ∈ Set.range j
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.isoPullback_hom_fst,
      h.isoPullback_hom_snd]
    exact ⟨hi, hj⟩
  let v := u ≫ h.isoPullback.inv
  obtain ⟨w, hw⟩ := hz
  have hv : v w = z := by
    rw [show v = u ≫ h.isoPullback.inv from rfl, Scheme.Hom.comp_apply, hw,
      ← Scheme.Hom.comp_apply, h.isoPullback.hom_inv_id]
    rfl
  have hp : v ≫ p = pullback.fst f g ≫ i := by
    unfold v p u
    rw [Category.assoc, h.isoPullback_inv_fst, pullback.map, pullback.lift_fst]
  have hq : v ≫ q = pullback.snd f g ≫ j := by
    unfold v q u
    rw [Category.assoc, h.isoPullback_inv_snd, pullback.map, pullback.lift_snd]
  have hd := topologicalKrullDim_le_of_smoothOfRelativeDimension (pullback.fst f g ≫ f) (e + d)
  have : LocallyOfFiniteType (v ≫ (X ⨯ X).hom) := by
    rw [prod_hom_eq, ← Category.assoc, hp, Category.assoc]
    have := SmoothOfRelativeDimension.smooth (e + d) (pullback.fst f g ≫ f)
    exact inferInstanceAs (LocallyOfFiniteType (pullback.fst f g ≫ f))
  have := locallyOfFiniteType_of_comp v (X ⨯ X).hom
  rw [← hv]
  apply leAtImage ℓ (X ⨯ X).hom v _ _ w
  apply le_of_ordinary ℓ _ 0 (e + d) hd
  rw [show (0 : ℤ) - ↑(e + d) = (0 - d : ℤ) + (0 - e : ℤ) by omega]
  exact pullTensorLE ℓ (X ⨯ X) v _ _ _ _ (pullSquareLE ℓ v p _ i hp A _ hA)
    (pullSquareLE ℓ v q _ j hq B _ hB)

end Langlands.Geometry.Perverse.WeightAmplification

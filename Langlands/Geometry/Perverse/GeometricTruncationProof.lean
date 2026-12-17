import Langlands.Geometry.Perverse.GeometricTruncation
import Langlands.Geometry.Perverse.GeometricBoundsProof

/-! # Geometric comparison for perverse truncation and cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

section Comparison

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure C) (s : TStructure D) (P : C ⥤ D) [P.CommShift ℤ] [P.IsTriangulated]
  (hL : ∀ (K : C) (n : ℤ), t.IsLE K n → s.IsLE (P.obj K) n)
  (hG : ∀ (K : C) (n : ℤ), t.IsGE K n → s.IsGE (P.obj K) n)

include hL hG

/-- Compare upper truncations by applying the target truncation to the first arrow. -/
theorem compareTruncLE (n : ℤ) :
    ∃ e : t.truncLE n ⋙ P ≅ P ⋙ s.truncLE n, ∀ K,
      e.hom.app K ≫ (s.truncLEι n).app (P.obj K) = P.map ((t.truncLEι n).app K) := by
  let α : t.truncLE n ⋙ P ⟶ P := Functor.whiskerRight (t.truncLEι n) P
  let β := Functor.whiskerLeft (t.truncLE n ⋙ P) (s.truncLEι n)
  let γ := Functor.whiskerRight α (s.truncLE n)
  have hβ : ∀ K, IsIso (β.app K) := fun K ↦
    (s.isLE_iff_isIso_truncLEι_app n _).mp (hL ((t.truncLE n).obj K) n inferInstance)
  have hγ : ∀ K, IsIso (γ.app K) := fun K ↦
    s.isIso₁_truncLE_map_of_isGE _ (P.map_distinguished _
      (t.triangleLEGE_distinguished n (n + 1) rfl K)) n (n + 1) rfl
      (hG ((t.truncGE (n + 1)).obj K) _ inferInstance)
  have := NatIso.isIso_of_isIso_app β
  have := NatIso.isIso_of_isIso_app γ
  refine ⟨(asIso β).symm ≪≫ asIso γ, fun K ↦ ?_⟩
  rw [← cancel_epi (β.app K)]
  change (asIso β).hom.app K ≫ ((asIso β).inv.app K ≫ γ.app K) ≫ _ = _
  rw [Category.assoc, (asIso β).hom_inv_id_app_assoc]
  exact (s.truncLEι n).naturality (α.app K)

/-- Compare lower truncations by applying the target truncation to the second arrow. -/
theorem compareTruncGE (n : ℤ) :
    ∃ e : t.truncGE n ⋙ P ≅ P ⋙ s.truncGE n, ∀ K,
      P.map ((t.truncGEπ n).app K) ≫ e.hom.app K = (s.truncGEπ n).app (P.obj K) := by
  let α : P ⟶ t.truncGE n ⋙ P := Functor.whiskerRight (t.truncGEπ n) P
  let β := Functor.whiskerLeft (t.truncGE n ⋙ P) (s.truncGEπ n)
  let γ := Functor.whiskerRight α (s.truncGE n)
  have hβ : ∀ K, IsIso (β.app K) := fun K ↦
    (s.isGE_iff_isIso_truncGEπ_app n _).mp (hG ((t.truncGE n).obj K) n inferInstance)
  have hγ : ∀ K, IsIso (γ.app K) := fun K ↦
    s.isIso₂_truncGE_map_of_isLE _ (P.map_distinguished _
      (t.triangleLEGE_distinguished (n - 1) n (by omega) K)) (n - 1) n (by omega)
      (hL ((t.truncLE (n - 1)).obj K) _ inferInstance)
  have := NatIso.isIso_of_isIso_app β
  have := NatIso.isIso_of_isIso_app γ
  refine ⟨asIso β ≪≫ (asIso γ).symm, fun K ↦ ?_⟩
  rw [← cancel_mono (γ.app K)]
  change (_ ≫ β.app K ≫ (asIso γ).inv.app K) ≫ (asIso γ).hom.app K = _
  rw [Category.assoc, Category.assoc, (asIso γ).inv_hom_id_app, Category.comp_id]
  exact (s.truncGEπ n).naturality (α.app K)

/-- Transport both truncations at zero and the cohomological shift. -/
theorem compareShiftTrunc (n : ℤ) :
    Nonempty (shiftFunctor C n ⋙ t.truncGELE 0 0 ⋙ P ≅
      P ⋙ shiftFunctor D n ⋙ s.truncGELE 0 0) := by
  obtain ⟨eL, _⟩ := compareTruncLE t s P hL hG 0
  obtain ⟨eG, _⟩ := compareTruncGE t s P hL hG 0
  let e : t.truncGELE 0 0 ⋙ P ≅ P ⋙ s.truncGELE 0 0 :=
    Functor.isoWhiskerLeft (t.truncLE 0) eG ≪≫ Functor.isoWhiskerRight eL (s.truncGE 0)
  exact ⟨Functor.isoWhiskerLeft (shiftFunctor C n) e ≪≫
    Functor.isoWhiskerRight (P.commShiftIso n) (s.truncGELE 0 0)⟩

end Comparison

attribute [local instance 30000] adicDerived

theorem geometricTruncation : GeometricTruncationStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : TopologicalSpace.NoetherianSpace X.hom.geometricFiber :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (geometricFiberOver X).left)
  let Y := geometricFiberOver X
  let P := pull ℓ X.hom.geometricFiberProj
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let h' := hasMiddleCut (AlgebraicClosure k)
    (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom 0
  let t := middleTStructure ℓ X.left h
  let s := middleTStructure ℓ Y.left h'
  have hL : ∀ K n, t.IsLE K n → s.IsLE (P.obj K) n :=
    fun K n hK ↦ ⟨(((geometricBounds k ℓ X).2 K).2 n).1.mp hK.le⟩
  have hG : ∀ K n, t.IsGE K n → s.IsGE (P.obj K) n :=
    fun K n hK ↦ ⟨(((geometricBounds k ℓ X).2 K).2 n).2.mp hK.ge⟩
  exact fun n ↦ ⟨compareTruncLE t s P hL hG n, compareTruncGE t s P hL hG n,
    compareShiftTrunc t s P hL hG n⟩

end Langlands.Geometry.Perverse

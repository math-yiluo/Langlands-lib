import Langlands.Geometry.Perverse.TStructure

/-! # Middle t-structure and cohomology from the degree-zero cut -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

instance leClosed (n : ℤ) : (le ℓ X n).IsClosedUnderIsomorphisms where
  of_iso e hK x i hn := hK x i fun h ↦ hn (h.of_iso ((stalk ℓ X x i).mapIso e).symm)

instance geClosed (n : ℤ) : (ge ℓ X n).IsClosedUnderIsomorphisms where
  of_iso e hK A hA f := by
    rw [← cancel_mono e.inv, zero_comp]
    exact hK A hA _

theorem le_mono {n m : ℤ} (h : n ≤ m) : le ℓ X n ≤ le ℓ X m := by
  intro K hK x i hi
  obtain ⟨hi', hd⟩ := hK x i hi
  exact ⟨hi'.trans h, hd.trans (Nat.cast_le.mpr (by omega))⟩

theorem ge_mono {n m : ℤ} (h : n ≤ m) : ge ℓ X m ≤ ge ℓ X n := by
  intro K hK A hA
  exact hK A (le_mono ℓ X (sub_le_sub h (le_refl 1)) _ hA)

variable [TopologicalSpace.NoetherianSpace X]

/-- The cohomological shift on ordinary fibres adds the shift index to the degree. -/
def stalkShiftIso (K : Db ℓ X) (x : X) (a i : ℤ) :
    (stalk ℓ X x i).obj (K⟦a⟧) ≅ (stalk ℓ X x (a + i)).obj K :=
  (ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ X x).mapIso
    ((DerivedCategory.homologyFunctor (Modules ℓ X) i).mapIso
      (((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso a).app K) ≪≫
    ((DerivedCategory.homologyFunctor (Modules ℓ X) 0).shiftIso a i (a + i) rfl).app K.obj)

theorem le_shift (n a n' : ℤ) (h : a + n' = n) (K : Db ℓ X) (hK : le ℓ X n K) :
    le ℓ X n' (K⟦a⟧) := by
  intro x i hi
  obtain ⟨hi', hd⟩ := hK x (a + i) fun hz ↦ hi (hz.of_iso (stalkShiftIso ℓ X K x a i))
  rw [show n - (a + i) = n' - i by omega] at hd
  exact ⟨by omega, hd⟩

theorem ge_shift (n a n' : ℤ) (h : a + n' = n) (K : Db ℓ X) (hK : ge ℓ X n K) :
    ge ℓ X n' (K⟦a⟧) := by
  intro A hA f
  apply (shiftFunctor (Db ℓ X) (-a)).map_eq_zero_iff.mp
  let e : (K⟦a⟧)⟦-a⟧ ≅ K := (shiftEquiv (Db ℓ X) a).unitIso.symm.app K
  rw [← cancel_mono e.hom, zero_comp]
  exact hK _ (le_shift ℓ X (n' - 1) (-a) (n - 1) (by omega) A hA) _

private theorem liftTriangle {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] (A K B : P.FullSubcategory)
    (f : A.obj ⟶ K.obj) (g : K.obj ⟶ B.obj) (h : B.obj ⟶ A.obj⟦(1 : ℤ)⟧)
    (hd : Triangle.mk f g h ∈ distTriang C) :
    ∃ (f' : A ⟶ K) (g' : K ⟶ B) (h' : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ distTriang P.FullSubcategory := by
  refine ⟨ObjectProperty.homMk f, ObjectProperty.homMk g,
    ObjectProperty.homMk (h ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app A), ?_⟩
  change Triangle.mk f g ((h ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app A) ≫
    (P.ι.commShiftIso (1 : ℤ)).hom.app A) ∈ distTriang C
  rw [Category.assoc, Iso.inv_hom_id_app]
  change Triangle.mk f g (h ≫ 𝟙 (A.obj⟦(1 : ℤ)⟧)) ∈ distTriang C
  rwa [Category.comp_id]

/-- Construct the middle t-structure given the triangle at the cut between zero and one. -/
def middleTStructure (h₀ : HasMiddleCut ℓ X 0) : Triangulated.TStructure (Db ℓ X) where
  le := le ℓ X
  ge := ge ℓ X
  le_shift := le_shift ℓ X
  ge_shift := ge_shift ℓ X
  zero' A _ f hA hB := hB A (by simpa using hA) f
  le_zero_le := le_mono ℓ X (by decide)
  ge_one_le := ge_mono ℓ X (by decide)
  exists_triangle_zero_one K := by
    obtain ⟨A, B, hA, hB, f, g, h, hd⟩ := h₀ K
    exact ⟨A, B, hA, hB, liftTriangle (ProEtale.boundedConstructible (coeff ℓ X))
      A K B f g h hd⟩

/-- All cuts follow by shifting the triangle at zero. -/
theorem hasMiddleCut_of_zero (h₀ : HasMiddleCut ℓ X 0) (n : ℤ) : HasMiddleCut ℓ X n := by
  intro K
  obtain ⟨A, B, hA, hB, f, g, h, hd⟩ := (middleTStructure ℓ X h₀).exists_triangle K n (n + 1) rfl
  let F := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  exact ⟨A, B, hA, hB, F.map f, F.map g, F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app A, hd⟩

/-- Perverse cohomology in degree `n` is degree-zero truncation after shifting by `n`. -/
def perverseCohomology (h₀ : HasMiddleCut ℓ X 0) (n : ℤ) : Db ℓ X ⥤ Heart ℓ X :=
  (heart ℓ X).lift (shiftFunctor (Db ℓ X) n ⋙ (middleTStructure ℓ X h₀).truncGELE 0 0)
    fun K ↦ by
      let t := middleTStructure ℓ X h₀
      change t.heart ((t.truncGELE 0 0).obj (K⟦n⟧))
      exact (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩

/-- The underlying bounded constructible complex of perverse cohomology. -/
def perverseCohomologyCompιIso (h₀ : HasMiddleCut ℓ X 0) (n : ℤ) :
    perverseCohomology ℓ X h₀ n ⋙ (heart ℓ X).ι ≅
      shiftFunctor (Db ℓ X) n ⋙ (middleTStructure ℓ X h₀).truncGELE 0 0 := Iso.refl _

theorem middleStructure : MiddleStructureStatement.{u} := by
  intro ℓ _ X _ h₀
  exact ⟨middleTStructure ℓ X h₀, rfl, rfl, hasMiddleCut_of_zero ℓ X h₀,
    fun n ↦ ⟨perverseCohomology ℓ X h₀ n, ⟨perverseCohomologyCompιIso ℓ X h₀ n⟩⟩⟩

end Langlands.Geometry.Perverse

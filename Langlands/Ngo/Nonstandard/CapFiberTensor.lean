import Langlands.Ngo.Nonstandard.CapEvaluation

/-! # Transport of ordinary cap pairings on fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {T M N : Modules ℓ X}

namespace capSections

/-- A module pairing evaluated on the two geometric fibres. -/
def value (x : X) (f : T ⊗ M ⟶ N) :
    (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj M →ₗ[PadicAlgCl ℓ]
      (fiber ℓ X x).obj N :=
  ((pairing f).exists_unique x).exists.choose

theorem value_germ (x : X) (f : T ⊗ M ⟶ N) (U : X.ProEt)
    (a : (residueProEtalePoint X x).fiber.obj U) (p : T.X.obj.obj (op U)) (q : M.X.obj.obj (op U)) :
    value x f (condensedQbarGerm ℓ X x T U a p) (condensedQbarGerm ℓ X x M U a q) =
      condensedQbarGerm ℓ X x N U a ((capSections f).app (op U) (p ⊗ₜ[ℤ] q)) :=
  ((pairing f).exists_unique x).exists.choose_spec U a p q

theorem value_map (x : X) {T' M' N' : Modules ℓ X} {f : T ⊗ M ⟶ N} {f' : T' ⊗ M' ⟶ N'}
    (l : T ⟶ T') (r : M ⟶ M') (s : N ⟶ N') (h : (l ⊗ₘ r) ≫ f' = f ≫ s)
    (v : (fiber ℓ X x).obj T) (w : (fiber ℓ X x).obj M) :
    value x f' ((fiber ℓ X x).map l v) ((fiber ℓ X x).map r w) =
      (fiber ℓ X x).map s (value x f v w) := by
  obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T M v w
  rw [map_germ, map_germ, value_germ, value_germ, map_germ]
  exact congrArg (fun z => condensedQbarGerm ℓ X x N' U a z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (naturality l r s h) (op U)) (p ⊗ₜ[ℤ] q))

theorem value_tensor (x : X) (f : T ⊗ M ⟶ N)
    (v : (fiber ℓ X x).obj T) (w : (fiber ℓ X x).obj M) :
    (fiber ℓ X x).map f (value x (𝟙 (T ⊗ M)) v w) = value x f v w := by
  have e := value_map x (f := 𝟙 (T ⊗ M)) (f' := f) (𝟙 T) (𝟙 M) f (by simp) v w
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at e
  exact e.symm

variable {x : X} {y : Y} {F : Modules ℓ X ⥤ Modules ℓ Y} [F.LaxMonoidal]

/-- The evaluation comparison is compatible with forming elementary tensors
of module germs. This condition is independent of the complexes and action. -/
def PreservesTensors {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] {x : X} {y : Y}
    {F : Modules ℓ X ⥤ Modules ℓ Y} [F.LaxMonoidal]
    (θ : fiber ℓ X x ≅ F ⋙ fiber ℓ Y y) : Prop :=
  ∀ (T M : Modules ℓ X) (v : (fiber ℓ X x).obj T) (w : (fiber ℓ X x).obj M),
    θ.hom.app (T ⊗ M) (value x (𝟙 (T ⊗ M)) v w) =
      value y (Functor.LaxMonoidal.μ F T M) (θ.hom.app T v) (θ.hom.app M w)

/-- A tensor-compatible comparison transports every commuting square of pairings. -/
theorem PreservesTensors.transport {θ : fiber ℓ X x ≅ F ⋙ fiber ℓ Y y} (ht : PreservesTensors θ)
    {T' M' N' : Modules ℓ Y} {f : T ⊗ M ⟶ N} {f' : T' ⊗ M' ⟶ N'}
    (l : F.obj T ⟶ T') (r : F.obj M ⟶ M') (s : F.obj N ⟶ N')
    (h : (l ⊗ₘ r) ≫ f' = Functor.LaxMonoidal.μ F T M ≫ F.map f ≫ s)
    (v : (fiber ℓ X x).obj T) (w : (fiber ℓ X x).obj M) :
    value y f' ((θ.hom.app T ≫ (fiber ℓ Y y).map l) v) ((θ.hom.app M ≫ (fiber ℓ Y y).map r) w) =
      (θ.hom.app N ≫ (fiber ℓ Y y).map s) (value x f v w) := by
  have e := value_map y l r (F.map f ≫ s) h (θ.hom.app T v) (θ.hom.app M w)
  rw [← ht, Functor.map_comp] at e
  refine e.trans ?_
  rw [← value_tensor x f]
  have hn := θ.hom.naturality f
  rw [Functor.comp_map] at hn
  exact ConcreteCategory.congr_hom (by rw [← Category.assoc, ← hn, Category.assoc] :
    θ.hom.app (T ⊗ M) ≫ (fiber ℓ Y y).map (F.map f) ≫ (fiber ℓ Y y).map s =
    (fiber ℓ X x).map f ≫ θ.hom.app N ≫ (fiber ℓ Y y).map s) _

end capSections

namespace derivedCap
variable {H A : Db ℓ X} (c : H ⊗ A ⟶ A) (x : X)

theorem value_of (v : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H)) (m : ℤ)
    (w : stalkSpace ℓ A x m) :
    derivedCap c x v (DirectSum.of (stalkSpace ℓ A x) m w) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1) (capSections.value x (capCohomology c m) v w) := by
  obtain ⟨U, a, p, q, rfl, rfl⟩ :=
    exists_common_germs x ((ordinary ℓ X (-1)).obj H) ((ordinary ℓ X m).obj A) v w
  rw [computes c x m U a, capSections.value_germ]

theorem value_class (a : (𝟙_ (Db ℓ X))⟦(1 : ℤ)⟧ ⟶ H) (m : ℤ) (w : stalkSpace ℓ A x m) :
    capSections.value x (capCohomology c m) (capClassValue ℓ X x H a) w =
      ((stalk ℓ X x m).map (capGenerator ℓ c a) ≫ (capStalkShift ℓ x m).hom.app A) w := by
  apply DirectSum.of_injective (β := stalkSpace ℓ A x) (m - 1)
  rw [← value_of, capClassValue_of]

end derivedCap
end Langlands.Ngo.Nonstandard

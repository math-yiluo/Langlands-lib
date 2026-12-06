import Langlands.CategoryTheory.DerivedConeTensorTriangle
import Langlands.CategoryTheory.FunctorialConeTwistIntertwining
import Langlands.CategoryTheory.FunctorialConeTransportSquares

/-!
# Intertwining of twists of derived cone triangles by tensor products
-/

noncomputable section

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- For a monoidal functor `L` and a map `s : L(M) ⟶ M`, the natural transformation
`L(- ⊗ M) ⟶ L(-) ⊗ M` given by the inverse tensorator of `L` followed by `s`. -/
@[simps]
def tensorRightIntertwining (L : D ⥤ D) [L.Monoidal] (M : D) (s : L.obj M ⟶ M) :
    (curriedTensor D).flip.obj M ⋙ L ⟶ L ⋙ (curriedTensor D).flip.obj M where
  app Y := (Functor.Monoidal.μIso L Y M).inv ≫ L.obj Y ◁ s
  naturality Y₁ Y₂ f := by
    change L.map (f ▷ M) ≫ (Functor.Monoidal.μIso L Y₂ M).inv ≫ L.obj Y₂ ◁ s =
      ((Functor.Monoidal.μIso L Y₁ M).inv ≫ L.obj Y₁ ◁ s) ≫ L.map f ▷ M
    rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv,
      ← Functor.OplaxMonoidal.δ_natural_left_assoc, Category.assoc, whisker_exchange]

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensorTwistIntertwining_C :
    HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorTwistIntertwining_D :
    HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C] {Λ : DerivedCategory C ⥤ DerivedCategory D}
  {F' G' : DerivedCategory C ⥤ DerivedCategory D} {α : F' ⟶ G'}
  (e₁ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₁ ≅ F')
  (e₂ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₂ ≅ G')
  (hα : Functor.whiskerLeft (DerivedCone.derivedConeTriangle τ) Triangle.π₁Toπ₂ ≫ e₂.hom =
    e₁.hom ≫ α)
  {Z : DerivedCategory C → DerivedCategory D} {v : ∀ X, G'.obj X ⟶ Z X}
  {w : ∀ X, Z X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang (DerivedCategory D))

/-- **Intertwining of tensor twists.** Let `L` be a monoidal endofunctor of the derived category
of `D`, `s : L(Λ Y) ⟶ Λ Y` a map, and `a₀`, `a`, `a'` maps `L(cone) ⟶ cone` on the third vertices
of the derived cone triangles of `X₀`, `X` and `X ⊗ Y`. Suppose that the third component of
`θ` at `(X, Y)` is an isomorphism, that `g : X₀ ⟶ X ⊗ Y` intertwines `a₀` with `a'`, and that
`L^{-1}_μ ≫ (a ⊗ s)` and `a'` are intertwined by the third component of `θ`. Then
`tensorTwist … g : Z X₀ ⟶ Z X ⊗ Λ Y` intertwines the transported map of `a₀` with the tensor
product of the transported map of `a` and `s`. -/
theorem tensorTwist_intertwining (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ⟶ X ⊗ Y)
    (L : DerivedCategory D ⥤ DerivedCategory D) [L.Monoidal]
    (s : L.obj (Λ.obj Y) ⟶ Λ.obj Y)
    (a₀ : L.obj ((DerivedCone.derivedConeTriangle τ).obj X₀).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ).obj X₀).obj₃)
    (a : L.obj ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ).obj X).obj₃)
    (a' : L.obj ((DerivedCone.derivedConeTriangle τ).obj (X ⊗ Y)).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ).obj (X ⊗ Y)).obj₃)
    (hg : L.map ((DerivedCone.derivedConeTriangle τ).map g).hom₃ ≫ a' =
      a₀ ≫ ((DerivedCone.derivedConeTriangle τ).map g).hom₃)
    (hd' : (Functor.Monoidal.μIso L ((DerivedCone.derivedConeTriangle τ).obj X).obj₃
          (Λ.obj Y)).inv ≫ (a ⊗ₘ s) ≫ ((θ.app X).app Y).hom₃ =
      L.map ((θ.app X).app Y).hom₃ ≫ a') (hθ : IsIso ((θ.app X).app Y).hom₃) :
    L.map (tensorTwist e₁ e₂ hα hd θ X Y g) ≫ (Functor.Monoidal.μIso L (Z X) (Λ.obj Y)).inv ≫
        ((Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)).transportHom hd
          (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)) hd L a ⊗ₘ s) =
      (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)).transportHom hd
          (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)) hd L a₀ ≫
        tensorTwist e₁ e₂ hα hd θ X Y g := by
  have hI : IsIso (tensorTriangleApp θ X Y).hom₃ := hθ
  have hd'' : (tensorRightIntertwining L (Λ.obj Y) s).app
        ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ≫
      ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).map a ≫
        (tensorTriangleApp θ X Y).hom₃ = L.map (tensorTriangleApp θ X Y).hom₃ ≫ a' := by
    refine Eq.trans ?_ hd'
    rw [tensorRightIntertwining_app, Category.assoc, tensorHom_def']
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm
  have key := Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctorTwist_intertwining hd
    (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα (DerivedCone.derivedConeTriangle_distinguished τ)
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)) L
    (tensorRightIntertwining L (Λ.obj Y) s) (tensorTriangleApp θ X Y) g a₀ a a' hg hd''
  rw [tensorRightIntertwining_app, Category.assoc] at key
  rw [tensorHom_def']
  exact key

/-- **Naturality of a tensor comparison on third vertices.** For a morphism
`θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` and maps `p : X ⟶ X'`, `q : Y ⟶ Y'`, the third
components of `θ` commute with the cone maps of `p` tensored with `Λ q` and of `p ⊗ q`. -/
theorem tensorComparison_hom₃_naturality (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X X' Y Y' : DerivedCategory C} (p : X ⟶ X') (q : Y ⟶ Y') :
    (((DerivedCone.derivedConeTriangle τ).map p).hom₃ ⊗ₘ Λ.map q) ≫ ((θ.app X').app Y').hom₃ =
      ((θ.app X).app Y).hom₃ ≫ ((DerivedCone.derivedConeTriangle τ).map (p ⊗ₘ q)).hom₃ := by
  have h₁ : ((DerivedCone.derivedConeTriangle τ).map p).hom₃ ▷ Λ.obj Y ≫ ((θ.app X').app Y).hom₃ =
      ((θ.app X).app Y).hom₃ ≫ ((DerivedCone.derivedConeTriangle τ).map (p ▷ Y)).hom₃ := by
    have := congrArg TriangleMorphism.hom₃ (NatTrans.naturality_app θ Y p)
    rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at this
    exact this
  have h₂ : ((DerivedCone.derivedConeTriangle τ).obj X').obj₃ ◁ Λ.map q ≫
      ((θ.app X').app Y').hom₃ =
      ((θ.app X').app Y).hom₃ ≫ ((DerivedCone.derivedConeTriangle τ).map (X' ◁ q)).hom₃ := by
    have := congrArg TriangleMorphism.hom₃ ((θ.app X').naturality q)
    rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at this
    exact this
  rw [MonoidalCategory.tensorHom_def]
  refine (Category.assoc _ _ _).trans ?_
  rw [h₂]
  refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) h₁).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ?_))
  rw [MonoidalCategory.tensorHom_def, Functor.map_comp, Pretriangulated.comp_hom₃]
  rfl

/-- If the first two components of `θ` at `(X, Y)` are identified through `e₁` and `e₂` with
isomorphisms `m₁ : F' X ⊗ Λ(Y) ≅ F'(X ⊗ Y)` and `m₂ : G' X ⊗ Λ(Y) ≅ G'(X ⊗ Y)`, then the third
component of `θ` at `(X, Y)` is an isomorphism. -/
theorem isIso_tensorComparison_hom₃ (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (X Y : DerivedCategory C)
    (m₁ : F'.obj X ⊗ Λ.obj Y ≅ F'.obj (X ⊗ Y)) (m₂ : G'.obj X ⊗ Λ.obj Y ≅ G'.obj (X ⊗ Y))
    (h₁ : ((θ.app X).app Y).hom₁ ≫ e₁.hom.app (X ⊗ Y) = e₁.hom.app X ▷ Λ.obj Y ≫ m₁.hom)
    (h₂ : ((θ.app X).app Y).hom₂ ≫ e₂.hom.app (X ⊗ Y) = e₂.hom.app X ▷ Λ.obj Y ≫ m₂.hom) :
    IsIso ((θ.app X).app Y).hom₃ := by
  have hd₁ : IsIso ((θ.app X).app Y).hom₁ := by
    rw [(Iso.eq_comp_inv (e₁.app (X ⊗ Y))).2 h₁]
    exact Iso.isIso_hom ((whiskerRightIso (e₁.app X) (Λ.obj Y) ≪≫ m₁) ≪≫ (e₁.app (X ⊗ Y)).symm)
  have hd₂ : IsIso ((θ.app X).app Y).hom₂ := by
    rw [(Iso.eq_comp_inv (e₂.app (X ⊗ Y))).2 h₂]
    exact Iso.isIso_hom ((whiskerRightIso (e₂.app X) (Λ.obj Y) ≪≫ m₂) ≪≫ (e₂.app (X ⊗ Y)).symm)
  exact isIso₃_of_isIso₁₂ ((θ.app X).app Y)
    (Functor.map_distinguished ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)) _
      (DerivedCone.derivedConeTriangle_distinguished τ X))
    (DerivedCone.derivedConeTriangle_distinguished τ (X ⊗ Y)) hd₁ hd₂

section Algebra

variable {𝒞 : Type*} [Category 𝒞]

/-- If `a ≫ x = w ≫ y` and `y ≫ z = v ≫ t`, then `a ≫ x ≫ z = (w ≫ v) ≫ t`. -/
theorem comp_comp_eq_comp_comp_of_eq_of_eq {P Q R S P' P'' : 𝒞} {a : P ⟶ Q} {x : Q ⟶ R}
    {z : R ⟶ S} {w : P ⟶ P'} {y : P' ⟶ R} {v : P' ⟶ P''} {t : P'' ⟶ S}
    (h₁ : a ≫ x = w ≫ y) (h₂ : y ≫ z = v ≫ t) : a ≫ x ≫ z = (w ≫ v) ≫ t := by
  simpa only [Category.assoc] using Langlands.CategoryTheory.comp_comp_eq_of_eq h₁ h₂

/-- If `μ₁ ≫ μ₂ ≫ c = c' ≫ μ₃` for isomorphisms `μ₁`, `μ₂`, `μ₃`, then
`μ₂⁻¹ ≫ μ₁⁻¹ ≫ c' = c ≫ μ₃⁻¹`. -/
theorem inv_comp_inv_comp_eq_comp_inv {A B C D E : 𝒞} {μ₁ : A ≅ B} {μ₂ : B ≅ C} {μ₃ : D ≅ E}
    {c : C ⟶ E} {c' : A ⟶ D} (h : μ₁.hom ≫ μ₂.hom ≫ c = c' ≫ μ₃.hom) :
    μ₂.inv ≫ μ₁.inv ≫ c' = c ≫ μ₃.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Category.assoc μ₁.hom,
    h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For a functor `T` to triangles, `f ≫ g = f' ≫ g'` gives the same identity of the third
components of `T.map`. -/
theorem map_hom₃_comp_map_hom₃_eq {𝒟 : Type*} [Category 𝒟] [HasShift 𝒟 ℤ]
    (T : 𝒞 ⥤ Triangle 𝒟) {A B B' E : 𝒞} {f : A ⟶ B} {g : B ⟶ E} {f' : A ⟶ B'} {g' : B' ⟶ E}
    (h : f ≫ g = f' ≫ g') : (T.map f).hom₃ ≫ (T.map g).hom₃ = (T.map f').hom₃ ≫ (T.map g').hom₃ := by
  rw [← Pretriangulated.comp_hom₃, ← T.map_comp, h, T.map_comp, Pretriangulated.comp_hom₃]

variable [MonoidalCategory 𝒞]

/-- The algebra of the exchange of tensor comparisons: from `μ ≫ Ld ≫ x = (e ⊗ p) ≫ d' ≫ m`,
a left inverse `m'` of `m`, and the naturality `(n ⊗ c) ≫ d = d' ≫ k`, one gets
`μ⁻¹ ≫ ((e ≫ n) ⊗ (p ≫ c)) ≫ d = Ld ≫ x ≫ y` for `y = m' ≫ k`. -/
theorem inv_comp_tensorHom_comp_eq_of_exchange {A B A' B' A'' B'' V R S M M'' : 𝒞}
    {μ : A ⊗ B ≅ V} {Ld : V ⟶ R} {x : R ⟶ S} {e : A ⟶ A'} {p : B ⟶ B'} {d' : A' ⊗ B' ⟶ M}
    {m : M ⟶ S} {m' : S ⟶ M} {n : A' ⟶ A''} {c : B' ⟶ B''} {d : A'' ⊗ B'' ⟶ M''}
    {k : M ⟶ M''} {y : S ⟶ M''}
    (E : μ.hom ≫ Ld ≫ x = (e ⊗ₘ p) ≫ d' ≫ m) (hm : m ≫ m' = 𝟙 M)
    (hN : (n ⊗ₘ c) ≫ d = d' ≫ k) (hy : y = m' ≫ k) :
    μ.inv ≫ ((e ≫ n) ⊗ₘ (p ≫ c)) ≫ d = Ld ≫ x ≫ y := by
  rw [hy, Iso.inv_comp_eq, ← tensorHom_comp_tensorHom, Category.assoc, hN, reassoc_of% E,
    reassoc_of% hm]

end Algebra

end Langlands.DerivedTensorCone

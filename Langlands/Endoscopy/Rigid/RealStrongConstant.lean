import Langlands.Endoscopy.Rigid.Cohomology
import Langlands.Endoscopy.Rigid.TorusKernelDivision
import Langlands.GroupScheme.ConstantFiniteSections
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.SemidirectProduct

/-!
# Finite constant central subgroups through a Galois-fixed central point
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open Opposite
open scoped _root_.CategoryTheory.MonObj

universe u

namespace ConstantCentral

section General

variable {S : Scheme.{u}} {Θ : Type u} [Finite Θ]

/-- The morphism out of the constant scheme `Θ_S` which is the section `a g` on the summand
labelled `g`. -/
def constHom {Y : Over S} (a : Θ → (𝟙_ (Over S) ⟶ Y)) : ConstantFinite.space S Θ ⟶ Y :=
  Over.homMk (Sigma.desc fun g => (a g).left) (by
    apply Sigma.hom_ext
    intro g
    simp [ConstantFinite.space])

theorem point_constHom {Y W : Over S} (a : Θ → (𝟙_ (Over S) ⟶ Y)) (g : Θ) :
    ConstantFinite.point W g ≫ constHom a = toUnit W ≫ a g := by
  apply Over.OverMorphism.ext
  have hW : (toUnit W).left = W.hom := by simp
  simp [constHom, ConstantFinite.point, ConstantFinite.sectionHom, hW]

theorem comp_eq_point {T U : Over S} (y : T ⟶ ConstantFinite.space S Θ) (f : U ⟶ T) (i : Θ)
    (hf : (ConstantFinite.labels y).comap f.left.base.hom = LocallyConstant.const U.left i) :
    f ≫ y = ConstantFinite.point U i := by
  conv_lhs => rw [← ConstantFinite.sectionOf_labels y]
  exact ConstantFinite.comp_sectionOf_of_eq _ f i hf

/-- Two morphisms out of a test scheme agree once they agree on every test scheme over it on
which two given sections of the constant scheme are constant. -/
theorem hom_ext_of_two {T Z : Over S} (x y : T ⟶ ConstantFinite.space S Θ) {φ ψ : T ⟶ Z}
    (h : ∀ {U : Over S} (f : U ⟶ T) (i j : Θ), f ≫ x = ConstantFinite.point U i →
      f ≫ y = ConstantFinite.point U j → f ≫ φ = f ≫ ψ) : φ = ψ := by
  let d : LocallyConstant T.left (Θ × Θ) :=
    ⟨fun t => (ConstantFinite.labels x t, ConstantFinite.labels y t),
      (ConstantFinite.labels x).isLocallyConstant.prodMk
        (ConstantFinite.labels y).isLocallyConstant⟩
  apply ConstantFinite.hom_ext_of_const d
  rintro U f ⟨i, j⟩ hf
  refine h f i j (comp_eq_point x f i ?_) (comp_eq_point y f j ?_)
  · ext u
    exact congrArg Prod.fst (LocallyConstant.congr_fun hf u)
  · ext u
    exact congrArg Prod.snd (LocallyConstant.congr_fun hf u)

variable [Group Θ] {G : GroupScheme S}

theorem constHom_mul (a : Θ →* (𝟙_ (Over S) ⟶ G.X)) {T : Over S}
    (x y : T ⟶ (ConstantFinite.group S Θ).X) :
    (x * y) ≫ constHom a = (x ≫ constHom a) * (y ≫ constHom a) := by
  apply hom_ext_of_two x y
  intro U f i j hx hy
  rw [← Category.assoc, MonObj.comp_mul, hx, hy, ConstantFinite.point_mul, point_constHom,
    map_mul, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, hx, hy,
    point_constHom, point_constHom]

instance isMonHom_constHom (a : Θ →* (𝟙_ (Over S) ⟶ G.X)) :
    IsMonHom (M := (ConstantFinite.group S Θ).X) (constHom a) :=
  Semidirect.isMonHom_of_mul_comp _ fun x y => constHom_mul a x y

/-- The homomorphism `Θ_S → G` defined by a homomorphism from `Θ` to the `S`-points of `G`. -/
def constGroupHom (a : Θ →* (𝟙_ (Over S) ⟶ G.X)) : ConstantFinite.group S Θ ⟶ G :=
  Grp.homMk (constHom a)

theorem constGroupHom_hom (a : Θ →* (𝟙_ (Over S) ⟶ G.X)) :
    (constGroupHom a).hom.hom = constHom a := rfl

/-- `Θ_S → G` is central when every section `a g` commutes with all points of `G`. -/
theorem isCentral_constGroupHom (a : Θ →* (𝟙_ (Over S) ⟶ G.X))
    (hcen : ∀ g (U : Over S) (h : U ⟶ G.X), Commute (toUnit U ≫ a g) h) :
    IsCentral (constGroupHom a) := by
  intro T x T' b h
  change Commute (b ≫ x ≫ constHom a) h
  rw [← Category.assoc]
  change (b ≫ x) ≫ constHom a * h = h * ((b ≫ x) ≫ constHom a)
  apply hom_ext_of_two (b ≫ x) (b ≫ x)
  intro U f i _ hi _
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, hi, point_constHom]
  exact hcen i U (f ≫ h)

end General

section Field

variable {F : Type u} [Field F]

/-- Two `F`-points of an affine scheme over `F` agree once they agree after pullback to a
nonempty scheme over `F`. -/
theorem eq_of_toUnit_comp_eq {Y : Over (Spec (CommRingCat.of F))} [IsAffine Y.left]
    {V : Over (Spec (CommRingCat.of F))} [Nonempty V.left]
    {p q : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ Y} (h : toUnit V ≫ p = toUnit V ≫ q) :
    p = q := by
  have hV : (toUnit V).left = V.hom := by simp
  have h' : p.left.appTop ≫ V.hom.appTop = q.left.appTop ≫ V.hom.appTop := by
    have := congrArg (fun f => f.left.appTop) h
    simpa [hV] using this
  have : Nonempty (⊤ : V.left.Opens) := ⟨⟨Classical.arbitrary V.left, trivial⟩⟩
  have hm : Mono ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ V.hom.appTop) :=
    ConcreteCategory.mono_of_injective _ (RingHom.injective _)
  have hm' : Mono V.hom.appTop := by
    rw [show V.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ V.hom.appTop) by simp]
    infer_instance
  apply Over.OverMorphism.ext
  exact ext_of_isAffine ((cancel_mono _).1 h')

/-- A morphism from a constant scheme over `F` to an affine scheme is a monomorphism when its
sections on the summands are pairwise distinct. -/
theorem mono_constHom {Y : Over (Spec (CommRingCat.of F))} [IsAffine Y.left] {Θ : Type u}
    [Finite Θ] (a : Θ → (𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ Y))
    (ha : Function.Injective a) : Mono (constHom a) := by
  constructor
  intro T x y hxy
  apply hom_ext_of_two x y
  intro U f i j hx hy
  rw [hx, hy]
  rcases isEmpty_or_nonempty U.left with hU | hU
  · apply Over.OverMorphism.ext
    exact isInitialOfIsEmpty.hom_ext _ _
  · have h : toUnit U ≫ a i = toUnit U ≫ a j := by
      rw [← point_constHom (W := U) a i, ← point_constHom (W := U) a j, ← hx, ← hy,
        Category.assoc, Category.assoc, hxy]
    rw [ha (eq_of_toUnit_comp_eq h)]

variable (K : Type u) [Field K] [Algebra F K]

/-- The `K`-point of an `F`-point is its extension of coefficients. -/
theorem toUnit_comp_eq_extend (G : GroupScheme (Spec (CommRingCat.of F)))
    (p : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) :
    toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ≫ p =
      GaloisPoint.extend F K G (GaloisPointComparison.rationalCoeffEquiv F G p) := by
  apply Over.OverMorphism.ext
  rw [GaloisPoint.extend, affinePointMap_apply, Over.comp_left, Over.comp_left,
    GaloisPointComparison.rationalCoeffEquiv_left]
  have h2 := Over.w ((algSpec (CommRingCat.of F)).map
    (CommAlgCat.ofHom (Algebra.ofId F K)).op)
  have h3 : ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))).hom = 𝟙 _ := by
    simp
    rfl
  rw [h3, Category.comp_id] at h2
  have hl : (toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))).left =
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Algebra.ofId F K)).op).left := by
    rw [h2]
    simp
  rw [hl]

/-- An `F`-point whose `K`-point is central in `G(K)` commutes with all points of `G`. -/
theorem commute_of_mem_center [IsAlgClosed K] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (p : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X)
    (hp : toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ≫ p ∈
      Subgroup.center (G.affinePoints (CommAlgCat.of F K)))
    {U : Over (Spec (CommRingCat.of F))} (h : U ⟶ G.X) : Commute (toUnit U ≫ p) h := by
  have key : (toUnit G.X ≫ p) * 𝟙 G.X = 𝟙 G.X * (toUnit G.X ≫ p) := by
    apply hom_ext_of_affinePoints K
    intro x
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, comp_toUnit, Category.comp_id]
    exact (Subgroup.mem_center_iff.1 hp x).symm
  have h' := congrArg (h ≫ ·) key
  simp only [MonObj.comp_mul, ← Category.assoc, comp_toUnit, Category.comp_id] at h'
  exact h'

/-- A Galois-fixed central element of finite order of `G(K)` lies in the image of a finite
constant central subgroup of `G`: the constant group on the cyclic group it generates, mapped
to `G` through the descended `F`-points. -/
theorem exists_constant_central [IsAlgClosed K] [CharZero F] [FiniteDimensional F K]
    [IsGalois F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {c : G.affinePoints (CommAlgCat.of F K)}
    (hcen : c ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K))) (hfin : IsOfFinOrder c)
    (hfix : ∀ σ : K ≃ₐ[F] K, σ • c = c) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G), Mono z.hom.hom ∧ IsCentral z ∧
      IsFinite Z.X.hom ∧ c ∈ pointSubgroup K z := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Finite (Subgroup.zpowers c) := hfin.finite_zpowers
  have hΘ : Subgroup.zpowers c ≤ GaloisPoint.fixedSubgroup F K G :=
    Subgroup.zpowers_le.2 fun σ => hfix σ
  let a : Subgroup.zpowers c →* (𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) :=
    (GaloisPointComparison.rationalCoeffEquiv F G).symm.toMonoidHom.comp
      ((GaloisPoint.fixedEquiv F K G).symm.toMonoidHom.comp (Subgroup.inclusion hΘ))
  have ha : Function.Injective a :=
    (GaloisPointComparison.rationalCoeffEquiv F G).symm.injective.comp
      ((GaloisPoint.fixedEquiv F K G).symm.injective.comp (Subgroup.inclusion_injective hΘ))
  have haK : ∀ g : Subgroup.zpowers c,
      toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ≫ a g = g.val := by
    intro g
    rw [toUnit_comp_eq_extend K G (a g)]
    change GaloisPoint.extend F K G (GaloisPointComparison.rationalCoeffEquiv F G
      ((GaloisPointComparison.rationalCoeffEquiv F G).symm
        ((GaloisPoint.fixedEquiv F K G).symm (Subgroup.inclusion hΘ g)))) = g.val
    rw [MulEquiv.apply_symm_apply]
    exact GaloisPoint.extend_fixedEquiv_symm F K G _
  have hcen' : ∀ g (U : Over (Spec (CommRingCat.of F))) (h : U ⟶ G.X),
      Commute (toUnit U ≫ a g) h := by
    intro g U h
    apply commute_of_mem_center K (a g) _ h
    rw [haK]
    exact Subgroup.zpowers_le.2 hcen g.property
  refine ⟨ConstantFinite.group _ (Subgroup.zpowers c), constGroupHom a, mono_constHom a ha,
    isCentral_constGroupHom a hcen', inferInstance,
    ⟨ConstantFinite.point _ ⟨c, Subgroup.mem_zpowers c⟩, ?_⟩⟩
  change ConstantFinite.point _ _ ≫ constHom a = c
  rw [point_constHom, haK]

end Field

end ConstantCentral

end Langlands.Endoscopy.Rigid

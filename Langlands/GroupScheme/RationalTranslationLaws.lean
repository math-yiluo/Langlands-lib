import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.OpenGluing
import Langlands.GroupScheme.GroupTranslationChart
import Langlands.AlgebraicGeometry.PointTopology.IteratedAffineSpace
import Langlands.GroupScheme.FiniteEtaleImage

/-! # Unit and composition laws for rational group translation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GroupTranslationChart

export Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover (openOver openOverι)

open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.DenseGroupMultiplication
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

set_option backward.isDefEq.respectTransparency false

section OverOpens

variable {S : Scheme.{u}}

instance (T : Over S) (U : T.left.Opens) : IsOpenImmersion (openOverι T U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- The spectrum of the function field, as a test over the base. -/
abbrev genericTest (T : Over S) [IsIntegral T.left] : Over S :=
  Over.mk (T.left.fromSpecStalk (genericPoint T.left) ≫ T.hom)

/-- The generic point as a morphism over the base. -/
abbrev fromGenericTest (T : Over S) [IsIntegral T.left] : genericTest T ⟶ T :=
  Over.homMk (T.left.fromSpecStalk (genericPoint T.left)) rfl

instance (T : Over S) [IsIntegral T.left] : IsDominant (fromGenericTest T).left := by
  refine ⟨denseRange_of_isGenericPoint
    (a := IsLocalRing.closedPoint T.left.functionField) ?_⟩
  change IsGenericPoint (T.left.fromSpecStalk (genericPoint T.left)
    (IsLocalRing.closedPoint T.left.functionField)) Set.univ
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_spec T.left

theorem exists_genericLift {U X T : Over S} [IsIntegral T.left] [IsIntegral X.left]
    [Nonempty U.left] (j : U ⟶ X) [IsOpenImmersion j.left]
    (f : T ⟶ X) [IsDominant f.left] :
    ∃ a : genericTest T ⟶ U, a ≫ j = fromGenericTest T ≫ f := by
  have hj : genericPoint X.left ∈ Set.range j.left :=
    (genericPoint_spec X.left).mem_open_set_iff j.left.isOpenMap.isOpen_range
      |>.mpr (by simpa only [Set.univ_inter] using Set.range_nonempty j.left)
  let t := fromGenericTest T ≫ f
  have ht : Set.range t.left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint T.left.functionField :=
      Subsingleton.elim (α := PrimeSpectrum T.left.functionField) _ _
    rw [hx]
    change f.left (T.left.fromSpecStalk (genericPoint T.left)
      (IsLocalRing.closedPoint T.left.functionField)) ∈ Set.range j.left
    rw [Scheme.fromSpecStalk_closedPoint]
    have hs := isGenericPoint_univ_of_denseRange f.left.continuous f.left.denseRange
      (genericPoint_spec T.left)
    rw [hs.eq (genericPoint_spec X.left)]
    exact hj
  exact ⟨liftOver j t ht, liftOver_fac _ _ _⟩

end OverOpens

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {X Y Z : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsIntegral Y.left]
  [Y.left.IsSeparated] [Z.left.IsSeparated]
  (A : GroupTranslationChart G X) (B : GroupTranslationChart G Y) (C : GroupTranslationChart G Z)

set_option maxHeartbeats 1000000 in
/-- If the identity translation is defined on a test scheme, its value is
the input point. -/
theorem action_unit [X.left.IsSeparated] {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ X) (w : T ⟶ A.domainOver A)
    (hw : w ≫ A.domainInclusion A = lift (1 : T ⟶ G.X) x) :
    w ≫ A.actionHom A = x := by
  let D := A.domainInclusion A
  let a := A.actionHom A
  let e : X ⟶ G.X ⊗ X := lift 1 (𝟙 _)
  let j := pullback.fst e D
  let d := pullback.snd e D
  let F := pullback e D
  have hpb : IsPullback j.left d.left e.left D.left :=
    (IsPullback.of_hasPullback e D).map (Over.forget _)
  have : IsOpenImmersion j.left := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : IsReduced F.left := isReduced_of_isOpenImmersion j.left
  obtain ⟨u, hu, hua⟩ := exists_lift_chart_product A A (1 : A.U ⟶ G.X)
    (𝟙 A.U) (𝟙 A.U) (by simp)
  have he : A.toModel ≫ e = u ≫ D := by
    rw [hu]
    simp [e]
  let v := pullback.lift A.toModel u he
  have : IsDominant (v.left ≫ j.left) := by
    rw [← Over.comp_left, pullback.lift_fst]
    exact toModel_dominant A
  have : IsDominant v.left := IsDominant.of_comp_of_isOpenImmersion v.left j.left
  have h : d ≫ a = j := by
    apply Over.OverMorphism.ext
    apply AlgebraicGeometry.ext_of_isDominant v.left
    change (v ≫ d ≫ a).left = (v ≫ j).left
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst, hua, Category.id_comp]
  have hx : x ≫ e = w ≫ D := by rw [hw]; simp [e]
  let b := pullback.lift x w hx
  calc
    w ≫ a = b ≫ d ≫ a := by rw [← Category.assoc, pullback.lift_snd]
    _ = x := by rw [h, pullback.lift_fst]

set_option maxHeartbeats 2000000 in
private theorem generic_composition_lifts :
    let : IsIntegral A.U.left := isIntegral_of_isOpenImmersion A.toModel.left
    let : IsIntegral (G.X ⊗ A.U).left := modelProduct_integral G A.U
    let P := G.X ⊗ (G.X ⊗ A.U)
    let : IsIntegral P.left := modelProduct_integral G _
    let t := fromGenericTest P
    let g := t ≫ fst G.X (G.X ⊗ A.U)
    let h := t ≫ snd G.X (G.X ⊗ A.U) ≫ fst G.X A.U
    let x := t ≫ snd G.X (G.X ⊗ A.U) ≫ snd G.X A.U ≫ A.toModel
    ∃ (w₁ : genericTest P ⟶ A.domainOver B)
      (w₂ : genericTest P ⟶ B.domainOver C) (w₃ : genericTest P ⟶ A.domainOver C),
      w₁ ≫ A.domainInclusion B = lift h x ∧
      w₂ ≫ B.domainInclusion C = lift g (w₁ ≫ A.actionHom B) ∧
      w₃ ≫ A.domainInclusion C = lift (g * h) x ∧
      w₂ ≫ B.actionHom C = w₃ ≫ A.actionHom C := by
  intro _ _ P _ t g h x
  let p₁ := fst G.X (G.X ⊗ A.U)
  let p₂ := snd G.X (G.X ⊗ A.U) ≫ fst G.X A.U
  let p₃ := snd G.X (G.X ⊗ A.U) ≫ snd G.X A.U
  let hmul := p₂ * (p₃ ≫ A.toGroup)
  let ghmul := (p₁ * p₂) * (p₃ ≫ A.toGroup)
  let e : A.U ⟶ P := lift 1 (lift 1 (𝟙 _))
  have h₁ : e ≫ hmul = A.toGroup := by simp [hmul, e, p₂, p₃, MonObj.comp_mul]
  have h₂ : e ≫ ghmul = A.toGroup := by simp [ghmul, e, p₁, p₂, p₃, MonObj.comp_mul]
  have hi : IsDominant A.toGroup.left := toGroup_dominant A
  have : IsDominant (e.left ≫ hmul.left) := by rw [← Over.comp_left, h₁]; exact hi
  have : IsDominant (e.left ≫ ghmul.left) := by rw [← Over.comp_left, h₂]; exact hi
  have : IsDominant hmul.left := IsDominant.of_comp e.left hmul.left
  have : IsDominant ghmul.left := IsDominant.of_comp e.left ghmul.left
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  have : IsIntegral G.X.left := isIntegral_of_smooth_geometricallyConnected G.X.hom
  obtain ⟨b, hb⟩ := exists_genericLift B.toGroup hmul
  obtain ⟨c, hc⟩ := exists_genericLift C.toGroup ghmul
  let a := t ≫ p₃
  have hha : h * (a ≫ A.toGroup) = b ≫ B.toGroup := by
    rw [hb]
    simp only [hmul, MonObj.comp_mul]
    rfl
  have hga : (g * h) * (a ≫ A.toGroup) = c ≫ C.toGroup := by
    rw [hc]
    simp only [ghmul, MonObj.comp_mul]
    rfl
  have hgb : g * (b ≫ B.toGroup) = c ≫ C.toGroup := by rw [← hha, ← mul_assoc, hga]
  obtain ⟨w₁, hw₁, hw₁a⟩ := exists_lift_chart_product A B h a b hha
  obtain ⟨w₂, hw₂, hw₂a⟩ := exists_lift_chart_product B C g b c hgb
  obtain ⟨w₃, hw₃, hw₃a⟩ := exists_lift_chart_product A C (g * h) a c hga
  refine ⟨w₁, w₂, w₃, ?_, by rw [hw₁a]; exact hw₂, ?_, hw₂a.trans hw₃a.symm⟩
  · simpa only [a, p₃, x, Category.assoc] using hw₁
  · simpa only [a, p₃, x, Category.assoc] using hw₃

/-- The two compositions of maximal translations agree on tests where all
three translations are defined. -/
def RationalTranslationCompositionStatement : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} (g h : T ⟶ G.X) (x : T ⟶ X)
    (w₁ : T ⟶ A.domainOver B) (w₂ : T ⟶ B.domainOver C) (w₃ : T ⟶ A.domainOver C),
    w₁ ≫ A.domainInclusion B = lift h x →
    w₂ ≫ B.domainInclusion C = lift g (w₁ ≫ A.actionHom B) →
    w₃ ≫ A.domainInclusion C = lift (g * h) x →
    w₂ ≫ B.actionHom C = w₃ ≫ A.actionHom C

set_option maxHeartbeats 2500000 in
/-- Compare the two compositions at the generic point of the composable
domain and extend the equality throughout it. -/
theorem action_mul_of_defined : RationalTranslationCompositionStatement A B C := by
  intro T g h x w₁ w₂ w₃ hw₁ hw₂ hw₃
  let D := A.domainOver B
  let P := G.X ⊗ (G.X ⊗ X)
  let P₀ := G.X ⊗ D
  let j₀ : P₀ ⟶ P := 𝟙 G.X ⊗ₘ A.domainInclusion B
  let g₀ := fst G.X D
  let h₀ := snd G.X D ≫ A.domainInclusion B ≫ fst G.X X
  let x₀ := snd G.X D ≫ A.domainInclusion B ≫ snd G.X X
  let m₂ := lift g₀ (snd G.X D ≫ A.actionHom B)
  let m₃ := lift (g₀ * h₀) x₀
  let V : P₀.left.Opens :=
    (m₂.left ⁻¹ᵁ (B.maximalTranslation C).domain) ⊓
      (m₃.left ⁻¹ᵁ (A.maximalTranslation C).domain)
  let j := openOverι P₀ V
  let d₂ := liftOver (B.domainInclusion C) (j ≫ m₂) (by
    rintro _ ⟨z, rfl⟩
    change m₂.left (V.ι z) ∈ Set.range (B.maximalTranslation C).domain.ι
    rw [Scheme.Opens.range_ι]
    exact z.property.1)
  let d₃ := liftOver (A.domainInclusion C) (j ≫ m₃) (by
    rintro _ ⟨z, rfl⟩
    change m₃.left (V.ι z) ∈ Set.range (A.maximalTranslation C).domain.ι
    rw [Scheme.Opens.range_ι]
    exact z.property.2)
  have hd₂ : d₂ ≫ B.domainInclusion C = j ≫ m₂ := liftOver_fac _ _ _
  have hd₃ : d₃ ≫ A.domainInclusion C = j ≫ m₃ := liftOver_fac _ _ _
  have factor {R : Over (Spec (CommRingCat.of k))}
      (p q : R ⟶ G.X) (y : R ⟶ X)
      (a₁ : R ⟶ D) (a₂ : R ⟶ B.domainOver C) (a₃ : R ⟶ A.domainOver C)
      (ha₁ : a₁ ≫ A.domainInclusion B = lift q y)
      (ha₂ : a₂ ≫ B.domainInclusion C = lift p (a₁ ≫ A.actionHom B))
      (ha₃ : a₃ ≫ A.domainInclusion C = lift (p * q) y) :
      ∃ v : R ⟶ openOver P₀ V,
        v ≫ j ≫ j₀ = lift p (lift q y) ∧ v ≫ d₂ = a₂ ∧ v ≫ d₃ = a₃ := by
    let l : R ⟶ P₀ := lift p a₁
    have hl₂ : l ≫ m₂ = a₂ ≫ B.domainInclusion C := by simpa [l, m₂, g₀] using ha₂.symm
    have hl₃ : l ≫ m₃ = a₃ ≫ A.domainInclusion C := by
      simp only [l, m₃, comp_lift, MonObj.comp_mul, g₀, h₀, x₀,
        lift_fst, lift_snd_assoc, ← Category.assoc a₁, ha₁,
        lift_fst, lift_snd, ha₃]
    let v := liftOver j l (by
      rintro _ ⟨z, rfl⟩
      change l.left z ∈ Set.range V.ι
      rw [Scheme.Opens.range_ι]
      change m₂.left (l.left z) ∈ (B.maximalTranslation C).domain ∧
        m₃.left (l.left z) ∈ (A.maximalTranslation C).domain
      exact ⟨congrArg (fun f => f.left z) hl₂ ▸ (a₂.left z).property,
        congrArg (fun f => f.left z) hl₃ ▸ (a₃.left z).property⟩)
    have hv : v ≫ j = l := liftOver_fac _ _ _
    refine ⟨v, ?_, (cancel_mono (B.domainInclusion C)).mp ?_,
      (cancel_mono (A.domainInclusion C)).mp ?_⟩
    · rw [← Category.assoc, hv]
      simp [l, j₀, ha₁]
    · rw [Category.assoc, hd₂, ← Category.assoc, hv, hl₂]
    · rw [Category.assoc, hd₃, ← Category.assoc, hv, hl₃]
  obtain ⟨v, -, hv₂, hv₃⟩ := factor g h x w₁ w₂ w₃ hw₁ hw₂ hw₃
  have : IsIntegral A.U.left := isIntegral_of_isOpenImmersion A.toModel.left
  have : IsIntegral (G.X ⊗ A.U).left := modelProduct_integral G A.U
  have : IsIntegral (G.X ⊗ (G.X ⊗ A.U)).left := modelProduct_integral G _
  have : IsIntegral (G.X ⊗ X).left := modelProduct_integral G X
  have : IsIntegral P.left := modelProduct_integral G _
  let P' := G.X ⊗ (G.X ⊗ A.U)
  let i : P' ⟶ P := 𝟙 G.X ⊗ₘ (𝟙 G.X ⊗ₘ A.toModel)
  let t := fromGenericTest P'
  have : IsOpenImmersion (𝟙 G.X ⊗ₘ A.toModel).left :=
    isOpenImmersion_tensorHom (𝟙 G.X) A.toModel
  have : IsOpenImmersion i.left := isOpenImmersion_tensorHom _ _
  have : IsDominant i.left := ⟨i.left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have hgeneric := generic_composition_lifts A B C
  dsimp only at hgeneric
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hcomp⟩ := hgeneric
  obtain ⟨v', hv', hv'₂, hv'₃⟩ := factor _ _ _ a₁ a₂ a₃ ha₁ ha₂ ha₃
  have hi : v' ≫ j ≫ j₀ = t ≫ i := by
    rw [hv']
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, t, P', i, Category.assoc, tensorHom_fst, Category.comp_id]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_snd, lift_fst, t, P', i, Category.assoc, tensorHom_snd,
          tensorHom_fst, Category.comp_id]
      · simp only [lift_snd, t, P', i, Category.assoc, tensorHom_snd]
  have : IsDominant (v'.left ≫ (j ≫ j₀).left) := by
    rw [← Over.comp_left, hi, Over.comp_left]
    infer_instance
  have : IsOpenImmersion j₀.left := isOpenImmersion_tensorHom _ _
  have : IsOpenImmersion (j ≫ j₀).left := by rw [Over.comp_left]; infer_instance
  have : IsDominant v'.left := IsDominant.of_comp_of_isOpenImmersion v'.left (j ≫ j₀).left
  have : IsReduced (openOver P₀ V).left := isReduced_of_isOpenImmersion (j ≫ j₀).left
  have he : d₂ ≫ B.actionHom C = d₃ ≫ A.actionHom C := by
    apply Over.OverMorphism.ext
    apply AlgebraicGeometry.ext_of_isDominant v'.left
    change (v' ≫ d₂ ≫ B.actionHom C).left = (v' ≫ d₃ ≫ A.actionHom C).left
    simp only [← Category.assoc, hv'₂, hv'₃, hcomp]
  calc
    w₂ ≫ B.actionHom C = v ≫ d₂ ≫ B.actionHom C := by rw [← Category.assoc, hv₂]
    _ = w₃ ≫ A.actionHom C := by rw [he, ← Category.assoc, hv₃]

end Langlands.GroupScheme.GroupTranslationChart

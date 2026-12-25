import Langlands.Ngo.Counting.ModelPointAction
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent

/-! # Compatibility of model actions with point extension -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

private lemma puncture_iff {S T W : Scheme.{u}} {H : GroupScheme S} {V : Over S}
    (α : SchemeAction H V) (x : 𝟙_ _ ⟶ V) (a : T ⟶ S) (j : W ⟶ T)
    {t : W ⟶ S} (ht : j ≫ a = t) (i : Over.mk t ⟶ Over.mk a) (hi : i.left = j)
    (g : Over.mk t ⟶ H.X) :
    ExtendsTranslate α x (modelPuncture a j) g.left ↔
      ∃ y : Over.mk a ⟶ V, i ≫ y = α.act g (toUnit _ ≫ x) := by
  subst t
  have eq : i = modelPuncture a j := Over.OverMorphism.ext hi
  subst i
  constructor
  · rintro ⟨k, y, hk, hy⟩
    exact ⟨y, (Over.OverMorphism.ext hk : k = g) ▸ hy⟩
  rintro ⟨y, hy⟩
  exact ⟨g, y, rfl, hy⟩

private lemma action_change {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {H : GroupScheme (Spec (CommRingCat.of R))}
    {V : Over (Spec (CommRingCat.of R))} (α : SchemeAction H V)
    (f : A →ₐ[R] B) (g : ringTest R A ⟶ H.X) (h : ringTest R B ⟶ H.X)
    (x : RingPoint R V A) (e : (ringTestMap R f).left ≫ g.left = h.left) :
    ringTestMap R f ≫ α.act g x = α.act h (x.changeRing f) := by
  have he : ringTestMap R f ≫ g = h := Over.OverMorphism.ext e
  subst h
  exact α.naturality (ringTestMap R f) g x

section
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel R F G)
  {V : Over (Spec (CommRingCat.of R))} (α : SchemeAction N.group V)

private lemma action_integral :
  letI := modelPointAction N α
  ∀ k ∈ N.integralPoints, ∀ y ∈ integralLocus R V F, k • y ∈ integralLocus R V F := by
  rintro _ ⟨s, rfl⟩ _ ⟨y, rfl⟩
  let h := rationalPointEquiv R N.group.X s
  refine ⟨α.act h y, ?_⟩
  exact action_change α (Algebra.ofId R F) h
    (N.genericPointMulEquiv F (rationalCoeffEquiv F G (N.integralPointMap s))) y (by
    rw [N.genericPointMulEquiv_apply, N.genericModelPointEquiv_integralPointMap]
    rfl)

variable (E : Type u) [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

private lemma action_extend :
    letI := modelPointAction N α
    letI := extendedPointAction N α E
    let i := rationalExtend F E G
    let j := IsScalarTower.toAlgHom R F E
    ∀ g (y : RingPoint R V F), (g • y).changeRing j = i g • y.changeRing j := by
  intro i j g y
  exact action_change α j
    (N.genericPointMulEquiv F (rationalCoeffEquiv F G g))
    (N.genericPointMulEquiv E (baseChangeCoeffEquiv F E G (rationalExtend F E G g))) y (by
    rw [N.genericPointMulEquiv_left, N.genericPointMulEquiv_left,
      baseChangeCoeffEquiv_rationalExtend, ← Category.assoc]
    rfl)

private lemma action_conjugate :
    letI := extendedPointAction N α E
    ∀ (τ : E ≃ₐ[F] E) g (y : RingPoint R V E),
      let t := τ.toAlgHom.restrictScalars R
      (g • y).changeRing t = rationalConjugate F E G τ g • y.changeRing t := by
  intro τ g y
  exact action_change α (τ.toAlgHom.restrictScalars R)
    (N.genericPointMulEquiv E (baseChangeCoeffEquiv F E G g))
    (N.genericPointMulEquiv E (baseChangeCoeffEquiv F E G (rationalConjugate F E G τ g))) y (by
    rw [N.genericPointMulEquiv_left, N.genericPointMulEquiv_left,
      baseChangeCoeffEquiv_rationalConjugate, ← Category.assoc]
    rfl)

private lemma action_puncture (A : Type u) [CommRing A] [Algebra R A] [Algebra A E]
    [IsScalarTower R A E] :
    letI := extendedPointAction N α E
    let b := IsScalarTower.toAlgHom R A E
    let project := fun g => (baseChangeCoeffEquiv F E G g).left ≫ N.genericIso.inv.hom.hom.left ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R F)
    ∀ (x : 𝟙_ _ ⟶ V) g,
      ExtendsTranslate α x (modelPuncture (Spec.algebraMap R A) (Spec.algebraMap A E))
        (project g⁻¹) ↔ g⁻¹ • modelSection x E ∈ Set.range (RingPoint.changeRing b) := by
  intro b project x g
  let p := baseChangeCoeffEquiv F E G g⁻¹
  have h := puncture_iff α x (Spec.algebraMap R A) (Spec.algebraMap A E)
    (t := Spec.algebraMap R E) (Over.w (ringTestMap R b)) (ringTestMap R b) rfl
    (N.genericPointMulEquiv E p)
  rw [N.genericPointMulEquiv_left] at h
  exact h

end

theorem modelPointAction_compat : ModelPointActionStatement.{u} := by
  intro R F _ _ _ _ _ G N V α
  refine ⟨action_integral N α, ?_⟩
  intro A E _ _ _ _ _ _ _ _
  exact ⟨action_extend N α E, action_conjugate N α E, action_puncture N α E A⟩

end Langlands.Ngo.Counting

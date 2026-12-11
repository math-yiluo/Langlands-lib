import Langlands.AbelianScheme.IsogenySpecialization
import Langlands.AbelianScheme.PrimeToP
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.DominantHomFlat
import WeilConjectures.AlgebraicGeometry.Morphisms.AbsoluteFrobenius

/-!
# Relative Frobenius of abelian schemes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} {p : ℕ} (hp : p.Prime) (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ)

private def relativeFrobeniusOver : 𝟭 (Over S) ⟶ Over.pullback (S.iterateFrobenius hp hS m) where
  app X := Over.homMk (Scheme.relativeIterateFrobenius hp hS m X.hom) (by simp)
  naturality {X Y} f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simpa only [Functor.id_obj, Functor.id_map, Over.comp_left, Over.homMk_left,
        Over.pullback_map_left, Category.assoc, pullback.lift_fst, Scheme.relativeIterateFrobenius_fst,
        Scheme.relativeIterateFrobenius_fst_assoc] using
        Scheme.comp_iterateFrobenius hp f.left
          (Scheme.IsOfCharacteristic.of_hom hS Y.hom)
          (Scheme.IsOfCharacteristic.of_hom hS X.hom) m
    · simp [Category.assoc]

private def relativeFrobeniusGrp :
    𝟭 (Grp (Over S)) ⟶ GroupScheme.baseChange (S.iterateFrobenius hp hS m) :=
  Functor.mapGrpIdIso.inv ≫ Functor.mapGrpNatTrans (relativeFrobeniusOver hp hS m)

variable {φ : S ⟶ S} (hφ : φ = S.iterateFrobenius hp hS m)

/-- Relative Frobenius as an abelian scheme homomorphism, with the base map
specified by equality to the indicated iterate. -/
def relativeFrobenius (A : AbelianScheme S) : A ⟶ (baseChange φ).obj A := by
  subst φ
  exact Additive.ofMul ((relativeFrobeniusGrp hp hS m).app A.toGrp)

theorem hom_relativeFrobenius (A : AbelianScheme S) :
    hom (relativeFrobenius hp hS m rfl A) = Scheme.relativeIterateFrobenius hp hS m A.X.hom := by
  change 𝟙 _ ≫ Scheme.relativeIterateFrobenius hp hS m A.X.hom = _
  exact Category.id_comp _

@[reassoc]
theorem relativeFrobenius_fst (A : AbelianScheme S) :
    hom (relativeFrobenius hp hS m hφ A) ≫ pullback.fst A.X.hom φ =
      A.X.left.iterateFrobenius hp (Scheme.IsOfCharacteristic.of_hom hS A.X.hom) m := by
  subst φ
  rw [hom_relativeFrobenius]
  exact Scheme.relativeIterateFrobenius_fst hp hS m A.X.hom

theorem relativeFrobenius_naturality {A B : AbelianScheme S} (f : A ⟶ B) :
    f ≫ relativeFrobenius hp hS m hφ B =
      relativeFrobenius hp hS m hφ A ≫ (baseChange φ).map f := by
  subst φ
  apply Additive.toMul.injective
  exact (relativeFrobeniusGrp hp hS m).naturality (groupHom f)

theorem relativeFrobenius_naturalityP (l : ℕ) [Fact l.Prime]
    {A B : AbelianScheme S} (f : HomP l A B) :
    compP l A B ((baseChange φ).obj B) f (homToHomP l (relativeFrobenius hp hS m hφ B)) =
      compP l A ((baseChange φ).obj A) ((baseChange φ).obj B)
        (homToHomP l (relativeFrobenius hp hS m hφ A)) (baseChangeHomP l φ f) := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | tmul r f =>
    simp only [homToHomP_apply, baseChangeHomP_tmul, compP_tmul, mul_one, one_mul,
      relativeFrobenius_naturality hp hS m hφ f]

/-- Over a field, relative Frobenius of an abelian scheme is finite, flat, and
surjective. -/
theorem isIsogeny_relativeFrobenius {k : Type u} [Field k]
    {hS : (p : Γ(Spec (.of k), ⊤)) = 0} {φ : Spec (.of k) ⟶ Spec (.of k)}
    (hφ : φ = (Spec (.of k)).iterateFrobenius hp hS m)
    (A : AbelianScheme (Spec (.of k))) : IsIsogeny (relativeFrobenius hp hS m hφ A) := by
  let B := (baseChange φ).obj A
  let f := relativeFrobenius hp hS m hφ A
  have : IsUniversalHomeomorphism (hom f) := by
    subst φ
    rw [hom_relativeFrobenius]
    exact Scheme.isUniversalHomeomorphism_relativeIterateFrobenius hp hS m A.X.hom
  have : LocallyOfFiniteType (hom f ≫ B.X.hom) := by
    rw [Over.w (groupHom f).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (hom f) := locallyOfFiniteType_of_comp (hom f) B.X.hom
  have : IsFinite (hom f) := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (hom f)).mpr
    ⟨inferInstance, inferInstance⟩
  have : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ B.X.hom
  have : Surjective (hom f) := inferInstance
  have : IsDominant (hom f) := ⟨(Surjective.surj (f := hom f)).denseRange⟩
  exact ⟨inferInstance, GroupScheme.DominantHomFlat.flat_of_isDominant (groupHom f), inferInstance⟩

end Langlands.AbelianScheme

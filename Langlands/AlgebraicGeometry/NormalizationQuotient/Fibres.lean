import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.Modules.FiniteFlatPushforwardStructureProof

/-! # Injectivity of the normalization on sections after tensoring with a field -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationQuotient
variable {S Y Z : Scheme.{u}}

private lemma reduced_open {A R F : Scheme.{u}} (y : Y ⟶ S) [GeometricallyReduced y]
    (a : A ⟶ Y) [IsOpenImmersion a] (r : R ⟶ S) [Mono r] (p : A ⟶ R)
    (w : p ≫ r = a ≫ y) {K : Type u} [Field K] (k : Spec (.of K) ⟶ R)
    (b : F ⟶ A) (l : F ⟶ Spec (.of K)) (h : IsPullback b l p k) :
    IsReduced F := by
  have hbot : IsPullback k (𝟙 _) r (k ≫ r) := .of_vert_isIso_mono ⟨by simp⟩
  have hall := h.paste_vert hbot
  rw [w, Category.comp_id] at hall
  let i := pullback.lift (b ≫ a) l (show (b ≫ a) ≫ y = l ≫ k ≫ r by rw [Category.assoc, hall.w])
  have hi : IsPullback b i a (pullback.fst y (k ≫ r)) := by
    apply IsPullback.of_bot _ (by simp [i]) (IsPullback.of_hasPullback _ _)
    rw [show i ≫ pullback.snd y (k ≫ r) = l by simp [i]]
    exact hall
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hi inferInstance
  have : IsReduced (pullback y (k ≫ r)) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  exact isReduced_of_isOpenImmersion i

lemma reduced_tensor (y : Y ⟶ S) [GeometricallyReduced y] {U : S.Opens} {V : Y.Opens}
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ y ⁻¹ᵁ U)
    (K : Type u) [Field K] [Algebra Γ(S, U) K] :
    letI := (y.appLE U V h).hom.toAlgebra
    _root_.IsReduced (K ⊗[Γ(S, U)] Γ(Y, V)) := by
  let := (y.appLE U V h).hom.toAlgebra
  apply (affine_isReduced_iff (.of (K ⊗[Γ(S, U)] Γ(Y, V)))).mp
  exact reduced_open y hv.fromSpec hu.fromSpec _ (hu.SpecMap_appLE_fromSpec y hv h) _ _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct Γ(S, U) K Γ(Y, V))).flip

lemma surjective_spec_app (ξ : Z ⟶ Y) [IsFinite ξ] [Surjective ξ]
    {V : Y.Opens} (hv : IsAffineOpen V) : Surjective (Spec.map (ξ.app V)) := by
  have hW := hv.preimage ξ
  have hpb := IsOpenImmersion.isPullback (Spec.map (ξ.app V)) hW.fromSpec hv.fromSpec ξ
    (by simpa only [Scheme.Hom.app_eq_appLE] using
      (hv.SpecMap_appLE_fromSpec ξ hW le_rfl).symm)
    (by rw [hv.opensRange_fromSpec, hW.opensRange_fromSpec])
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

lemma injective_tensor {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (K : Type u) [Field K] [Algebra R K] [hr : _root_.IsReduced (K ⊗[R] A)] :
    Function.Injective (((Algebra.linearMap A B).restrictScalars R).lTensor K) := by
  let φ : K ⊗[R] A →ₐ[K] K ⊗[R] B :=
    Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom R A B)
  let m := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hA := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R K A)).flip
  have hB := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R K B)).flip
  let j := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have h : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B)).toRingHom)) m j
      (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).toRingHom)) := by
    refine IsPullback.of_bot ?_ ?_ hA
    · dsimp only [m, j]
      rw [← Spec.map_comp, ← Spec.map_comp]
      convert hB using 2
      all_goals ext x; simp [φ, IsScalarTower.algebraMap_apply R A B]
    · dsimp only [m, j]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
  have : Surjective m := MorphismProperty.of_isPullback h hs
  have hd : DenseRange (PrimeSpectrum.comap φ.toRingHom) := m.surjective.denseRange
  have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.toRingHom).mp hd
  rw [nilradical_eq_bot_iff.mpr hr] at hker
  exact (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr (bot_unique hker)

end Langlands.AlgebraicGeometry.NormalizationQuotient

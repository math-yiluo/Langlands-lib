import Langlands.Global.AdelicIdempotentPatching
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.GroupScheme.Rational.SplitSolvablePicardSection
import Langlands.GroupScheme.Torus.WeilRestrictionBaseChange
import Langlands.GroupScheme.Torus.WeilRestrictionSemilocalCocycle
import Langlands.GroupScheme.Torus.InducedWeilDecompositionProof
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Triviality of induced torus cocycles over the adeles -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.AdelicInduced

open GroupScheme Global

section Product

variable {I : Type} (E : I → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)]

/-- Select units separately in each factor and assemble the orthogonal idempotents. -/
theorem patch {J : Type u} [Fintype J] (d : J → ∀ i, Adeles (E i)) (hd : ∑ j, d j = 1) :
    ∃ e : J → ∀ i, Adeles (E i), (∀ j, e j * e j = e j) ∧
      (∀ j k, j ≠ k → e j * e k = 0) ∧ IsUnit (∑ j, e j * d j) := by
  classical
  have htop (i : I) : Ideal.span (Set.range (fun j => d j i)) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have h := congrFun hd i
    rw [Finset.sum_apply, Pi.one_apply] at h
    rw [← h]
    exact Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨j, rfl⟩
  choose e _ he ho hu using fun i => exists_adele_idempotent_patch _ (htop i)
  refine ⟨fun j i => e i j, fun j => funext fun i => he i j,
    fun j k h => funext fun i => ho i j k h, Pi.isUnit_iff.mpr fun i => ?_⟩
  rw [Finset.sum_apply]
  exact hu i

private theorem pic_of_patch (R : Type u) [CommRing R]
    (hp : ∀ {J : Type u} [Fintype J] (d : J → R), ∑ j, d j = 1 →
      ∃ e : J → R, (∀ j, e j * e j = e j) ∧
        (∀ j k, j ≠ k → e j * e k = 0) ∧ IsUnit (∑ j, e j * d j)) :
    Subsingleton (CommRing.Pic R) := by
  classical
  apply CommRing.Pic.subsingleton_iff.mpr
  intro M _ _ hM
  obtain ⟨S, hS⟩ := ((Module.Invertible.linearEquiv R M).symm 1).exists_finset
  replace hS : 1 = ∑ i ∈ S, i.1 i.2 := by
    simpa [LinearEquiv.symm_apply_eq, Module.Invertible.linearEquiv] using hS
  let f := fun i : ↥S => i.1.1
  let m := fun i : ↥S => i.1.2
  obtain ⟨e, he, ho, hu⟩ := hp (fun i : ↥S => f i (m i))
    ((Finset.sum_coe_sort S (fun i => i.1 i.2)).trans hS.symm)
  let l := ∑ i, e i • f i
  have hl : l (∑ i, e i • m i) = ∑ i, e i * f i (m i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [he]
    · intro j _ hji
      rw [ho i j hji.symm, zero_mul]
    · simp
  exact Module.Free.of_equiv <| .symm <| .ofBijective l
    (Module.Invertible.bijective_of_surjective <| LinearMap.range_eq_top.mp <|
      Ideal.eq_top_of_isUnit_mem _ ⟨_, hl⟩ hu)

/-- Every invertible module over a product of adele rings is free. -/
theorem pic : Subsingleton (CommRing.Pic (∀ i, Adeles (E i))) :=
  pic_of_patch _ (patch E)

end Product

variable (F : Type u) [Field F] [NumberField F]

/-- Adelic scalar extension of a product of number fields. -/
def tensorEquiv {I : Type} [Fintype I] [DecidableEq I] (E : I → Type u)
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ i, NumberField (E i)] :
    (Adeles F ⊗[F] (∀ i, E i)) ≃+* (∀ i, Adeles (E i)) :=
  (Algebra.TensorProduct.piRight F F (Adeles F) E).toRingEquiv.trans
    (RingEquiv.piCongrRight fun i => (Algebra.TensorProduct.comm F (Adeles F) (E i)).toRingEquiv.trans
      (numberFieldAdeleTensorEquiv F (E i)).toRingEquiv)

theorem pic_tensor {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    {n : ℕ} (E : Fin n → IntermediateField F L) :
    Subsingleton (CommRing.Pic (Adeles F ⊗[F] (∀ i, E i))) := by
  let : ∀ i, NumberField (E i) := fun i => NumberField.of_module_finite F (E i)
  let := pic (fun i => ↥(E i))
  exact subsingleton_pic_of_ringEquiv_of_subsingleton
    (A := Adeles F ⊗[F] (∀ i, E i)) (B := ∀ i, Adeles ↥(E i)) (tensorEquiv F (fun i => ↥(E i)))

set_option maxHeartbeats 800000 in
private theorem trivial_of_iso {F R B : Type u} [Field F] [CommRing R] [Algebra F R]
    [CommRing B] [Algebra F B] [Module.Finite F B] [Module.Projective F B]
    [Subsingleton (CommRing.Pic (R ⊗[F] B))]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (e : G ≅ WeilGm.groupScheme (CommRingCat.of F) B)
    {U : Over (Spec (CommRingCat.of R))}
    [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle ((GroupScheme.baseChange (algebraBaseMap F R)).obj G) U) :
    ξ.IsTrivial := by
  exact Cocycle.isTrivial_of_weilPresentation_of_pic_trivial
    (A := CommRingCat.of R) (B := CommRingCat.of (R ⊗[F] B)) ξ
    ((GroupScheme.baseChange (algebraBaseMap F R)).mapIso e ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of R) B)

set_option maxHeartbeats 800000 in
/-- Over the adele ring of a number field an induced torus still has trivial
cocycles on any affine faithfully flat cover. -/
theorem isTrivial {Z : CommGroupScheme (Spec (CommRingCat.of F))} (hZ : IsInducedTorus Z)
    {U : Over (Spec (CommRingCat.of (Adeles F)))}
    [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle ((GroupScheme.baseChange (algebraBaseMap F (Adeles F))).obj Z.toGrp) U) :
    ξ.IsTrivial := by
  obtain ⟨L, _, _, _, _, hs, _⟩ := id hZ
  obtain ⟨n, E, ⟨e⟩⟩ := inducedTorusWeilDecomposition F L Z hs hZ
  let f : Z.toGrp ≅ WeilGm.groupScheme (CommRingCat.of F) (∀ i, E i) :=
    ⟨CommGroupScheme.groupHom e.hom, CommGroupScheme.groupHom e.inv,
      congrArg CommGroupScheme.groupHom e.hom_inv_id,
      congrArg CommGroupScheme.groupHom e.inv_hom_id⟩
  let := pic_tensor F E
  exact trivial_of_iso (F := F) (R := Adeles F) (B := ∀ i, E i) f ξ

end Langlands.Stabilization.Geometric.Descent.AdelicInduced

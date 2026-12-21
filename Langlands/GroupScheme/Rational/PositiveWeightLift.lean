import Langlands.GroupScheme.Dynamic.UnipotentWeightFiltration
import Langlands.GroupScheme.Rational.SemigroupRealizationGeometry
import Langlands.GroupScheme.Rational.CyclicWeightCoordinates
import Langlands.GroupScheme.Rational.TorusActualWeightTangent
import Langlands.GroupScheme.Rational.TorusActualWeightRepresentative
import Langlands.GroupScheme.Rational.ActionWeightComparisonProof

/-! # Lifting a positive weight tangent to a point over the ground field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Corepresented

variable {k : Type u} [Field k] {F : CommAlgCat.{u} (CommRingCat.of k) ⥤ GrpCat.{u}}
    {B : CommAlgCat.{u} (CommRingCat.of k)} (e : (F ⋙ forget GrpCat).CorepresentableBy B)
    {I : Type u} [Fintype I] [DecidableEq I] (σ : TorusAction F I)

/-- The least allowed weight on a cyclic weight subgroup is linear in its free
coordinates. Its values at a tangent therefore occur at a ground-field point. -/
theorem exists_point_of_cyclicTail_dual [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]
    {a : I → ℤ} (ha : a ≠ 0) {r : ℕ} (hr : 0 < r)
    {z : F.obj (CommAlgCat.of (CommRingCat.of k) (DualNumber k))}
    (hz : z ∈ weightSubgroup e σ (cyclicTail a r) _) :
    ∃ y : F.obj (CommAlgCat.of (CommRingCat.of k) k),
      y ∈ weightSubgroup e σ (cyclicTail a r) _ ∧
      ∀ f : B, IsHomogeneous e σ (r • a) f → coord e y f = (coord e z f).snd := by
  classical
  let P := cyclicTail a r
  let c := weightCorep e σ P
  let b := weightAction e σ P
  let Z : (cutFunctor (isCutOutBy_weightIdeal e σ P)).obj
      (CommAlgCat.of (CommRingCat.of k) (DualNumber k)) := ⟨z, hz⟩
  obtain ⟨n, d, x, _, hdr, hx, hbij⟩ := exists_aeval_bijective_cyclicTail e σ ha r
  obtain ⟨Y, hY⟩ := exists_coord_eq c hbij (A := CommAlgCat.of (CommRingCat.of k) k)
    (fun i => (coord c Z (x i)).snd)
  refine ⟨Y.1, Y.2, fun f hf => ?_⟩
  have hφ : Function.Injective (multiplesHom (I → ℤ) a) := nsmul_left_injective_of_ne_zero ha
  let _ := gradedAlgebra c b hφ (comp_cyclicTail_mem_range e σ r)
  have hmem := mem_span_of_mem_graded (k := k)
    (fun j => homogeneousSubmodule c b (multiplesHom (I → ℤ) a j))
    (x := x) (d := d) hx hbij.2 hr hdr
    (g := comp c b (r • a) (Ideal.Quotient.mk _ f)) (isHomogeneous_comp c b _ _)
  dsimp only [c, b, weightCorep, weightAction] at hmem
  rw [comp_restrict, hf.comp_self] at hmem
  change coord e Y.1 f = (coord e Z.1 f).snd
  rw [← coord_cut_mk (isCutOutBy_weightIdeal e σ P) Y,
    ← coord_cut_mk (isCutOutBy_weightIdeal e σ P) Z]
  refine Submodule.span_induction (p := fun g _ => coord c Y g = (coord c Z g).snd)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, _, rfl⟩
    exact hY i
  · simp
  · intro g g' _ _ hg hg'
    rw [map_add, map_add, TrivSqZeroExt.snd_add, hg, hg']
  · intro v g _ hg
    rw [map_smul, map_smul, TrivSqZeroExt.snd_smul, hg]

end Corepresented

namespace TorusActionCoordinates

variable {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]

private theorem idExponent_ne_zero_of_equiv {k : Type u} [Field k]
    {I : Type u} (E : (I → ℤ) ≃+ characterLattice (Gm (Spec (CommRingCat.of k)))) :
    E.symm (𝟙 _) ≠ 0 := by
  let S := Gm (Spec (CommRingCat.of k))
  intro h
  have h' : (𝟙 S : characterLattice S) = 0 := by
    rw [← E.apply_symm_apply (𝟙 S), show E.symm (𝟙 S) = 0 from h, map_zero]
  have he := congrArg (gmEndEquiv k) h'
  rw [gmEndEquiv_id] at he
  exact one_ne_zero (he.trans (show gmEndEquiv k 0 = (0 : ℤ) by
    simpa only [zero_smul] using gmEndEquiv_zsmul_id k 0))

/-- For a positive weight `r` tangent there is a rational point whose evaluations
on all eigenfunctions of smaller weight are those of the identity, and whose
evaluations through weight `r` equal the value at the identity plus the derivative. -/
theorem exists_point_of_positive_weight
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) {r : ℕ} (hr : 0 < r)
    {z : Additive (lieKernel H k)} (hz : z ∈ weightSpace χ (Gm.powerHom _ r)) :
    ∃ y : Lie.AffinePoints H k,
      (∀ m : ℤ, m < r → ∀ f : Lie.coordinateAlgebra H,
        CoordinateWeights.IsEigenfunction (AutomorphicAction.conjugation χ) (Gm.powerHom _ m) f →
          Lie.pointCoordinates H y f = Lie.pointCoordinates H (1 : Lie.AffinePoints H k) f) ∧
      (∀ m : ℤ, m ≤ r → ∀ f : Lie.coordinateAlgebra H,
        CoordinateWeights.IsEigenfunction (AutomorphicAction.conjugation χ) (Gm.powerHom _ m) f →
          Lie.pointCoordinates H y f = Lie.pointCoordinates H (1 : Lie.AffinePoints H k) f +
            (Lie.pointCoordinates H z.toMul.val f).snd) := by
  let S := Gm (Spec (CommRingCat.of k))
  let b : AutomorphicAction S.toGrp H := AutomorphicAction.conjugation χ
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let σ := b.toCorepresentedTorusAction e
  let c := corepresentation H
  let E := PointedCoordinateWeights.characterEquiv e
  let a := E.symm (𝟙 S)
  have ha : a ≠ 0 := idExponent_ne_zero_of_equiv E
  have hE (n : ℕ) : E (n • a) = Gm.powerHom _ n := by
    rw [map_nsmul, show E a = 𝟙 S from E.apply_symm_apply _, Gm.powerHom_apply, natCast_zsmul]
  have hz' : z ∈ RelativeRoot.actionWeightSpace b (E (r • a)) := by
    rw [hE, RelativeRoot.actionWeightSpace_conjugation]
    exact hz
  have ht : z.toMul.val ∈ Corepresented.weightSubgroup c σ (Corepresented.cyclicTail a r)
      (CommAlgCat.of (CommRingCat.of k) (DualNumber k)) := by
    apply (Corepresented.mem_weightSubgroup c σ _ _).mpr
    intro f m hm
    have hne : m ≠ r • a := by
      rintro rfl
      exact hm ⟨r, le_rfl, hr, rfl⟩
    have hD : (Corepresented.coord c z.toMul.val (Corepresented.comp c σ m f)).snd = 0 :=
      infinitesimalCoordinate_comp_eq_zero b e m _ hz' hne f
    rw [Corepresented.coord_eq_of_reduction c (affinePointFunctor_reduction z), hD,
      TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.algebraMap_eq_inl']
  have : Algebra.Smooth k (Lie.coordinateAlgebra H) := smooth_coordinateAlgebra
  have : Algebra.FiniteType k (Lie.coordinateAlgebra H) := Lie.coordinateAlgebraFiniteType H
  obtain ⟨y, hy, hlead⟩ := Corepresented.exists_point_of_cyclicTail_dual c σ ha hr ht
  have hlow (m : ℤ) (hm : m < r) (f : Lie.coordinateAlgebra H)
      (hf : CoordinateWeights.IsEigenfunction b (Gm.powerHom _ m) f) :
      Lie.pointCoordinates H y f = Lie.pointCoordinates H (1 : Lie.AffinePoints H k) f ∧
        (Lie.pointCoordinates H z.toMul.val f).snd = 0 := by
    let v := E.symm (Gm.powerHom _ m)
    have hv : v ∉ Corepresented.cyclicTail a r := by
      rintro ⟨n, hn, _, hnv⟩
      have he : Gm.powerHom (Spec (CommRingCat.of k)) (n : ℤ) = Gm.powerHom _ m :=
        (hE n).symm.trans ((congrArg E hnv).trans (E.apply_symm_apply _))
      have hnm := congrArg (gmEndEquiv k) he
      simp only [Gm.powerHom_apply, gmEndEquiv_zsmul_id] at hnm
      omega
    have hf' : Corepresented.IsHomogeneous c σ v f := by
      apply (isHomogeneous_iff_isEigenfunction b e v f).mpr
      rw [show PointedCoordinateWeights.characterEquiv e v = Gm.powerHom _ m from
        E.apply_symm_apply _]
      exact hf
    have hne : v ≠ r • a := by
      intro h
      exact hv ⟨r, le_rfl, hr, h.symm⟩
    have hD := infinitesimalCoordinate_comp_eq_zero b e v _ hz' hne f
    rw [show Corepresented.comp (corepresentation H) (b.toCorepresentedTorusAction e) v f = f from
      hf'.comp_self] at hD
    refine ⟨?_, hD⟩
    rw [Lie.pointCoordinates_one]
    exact (Corepresented.mem_weightSubgroup_iff_homogeneous c σ _ _).mp hy v hv f hf'
  refine ⟨y, fun m hm f hf => (hlow m hm f hf).1, ?_⟩
  intro m hm f hf
  rcases hm.eq_or_lt with rfl | h
  · have hh : Corepresented.IsHomogeneous c σ (r • a) f := by
      apply (isHomogeneous_iff_isEigenfunction b e _ _).mpr
      rw [show PointedCoordinateWeights.characterEquiv e (r • a) = _ from hE r]
      exact hf
    have hzero : Lie.pointCoordinates H (1 : Lie.AffinePoints H k) f = 0 := by
      change Corepresented.coord c (1 : (H.affinePointFunctor.obj
        (CommAlgCat.of (CommRingCat.of k) k))) f = 0
      rw [Corepresented.coord_one, AlgHom.comp_apply,
        hh.counit_eq_zero (Corepresented.nsmul_ne_zero_of_pos ha hr), map_zero]
    rw [hzero, zero_add]
    exact hlead f hh
  · rw [(hlow m h f hf).2, add_zero]
    exact (hlow m h f hf).1

open RelativeRoot

/-- Agreement with the identity on the nonpositive eigenfunctions suffices for
membership in the contracting subgroup. -/
theorem mem_unipotent_of_nonpositive
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) {y : Lie.AffinePoints H k}
    (hy : ∀ m : ℤ, m ≤ 0 → ∀ f : Lie.coordinateAlgebra H,
      CoordinateWeights.IsEigenfunction (AutomorphicAction.conjugation χ) (Gm.powerHom _ m) f →
        Lie.pointCoordinates H y f = Lie.pointCoordinates H (1 : Lie.AffinePoints H k) f) :
    y ∈ (Dynamic.unipotent χ).carrier
      ((algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of k) k))) := by
  let S := Gm (Spec (CommRingCat.of k))
  let b : AutomorphicAction S.toGrp H := AutomorphicAction.conjugation χ
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let E := PointedCoordinateWeights.characterEquiv e
  let a := E.symm (𝟙 S)
  let P := positiveSemigroup (S := S) (𝟙 S)
  have ha : a ≠ 0 := idExponent_ne_zero_of_equiv E
  have hp : exponentSemigroup e P = Corepresented.cyclicTail a 1 := by
    ext m
    rw [mem_exponentSemigroup, show P = RelativeRoot.cyclicTail (𝟙 S) 1 from
      positiveSemigroup_id_eq_cyclicTail]
    constructor
    · rintro ⟨n, hn, hn', hnm⟩
      refine ⟨n, hn, hn', E.injective ?_⟩
      rw [map_nsmul, show E a = 𝟙 S from E.apply_symm_apply _]
      exact hnm
    · rintro ⟨n, hn, hn', rfl⟩
      refine ⟨n, hn, hn', ?_⟩
      exact (show E (n • a) = n • 𝟙 S by rw [map_nsmul, show E a = 𝟙 S from E.apply_symm_apply _]).symm
  have : Algebra.Smooth k (Lie.coordinateAlgebra H) := smooth_coordinateAlgebra
  have : Algebra.FiniteType k (Lie.coordinateAlgebra H) := Lie.coordinateAlgebraFiniteType H
  have hconn : ConnectedSpace (weightGroupScheme b e P).X.left := by
    change ConnectedSpace (Corepresented.cutGroupScheme (Corepresented.isCutOutBy_weightIdeal
      (corepresentation H) (b.toCorepresentedTorusAction e) (exponentSemigroup e P))).X.left
    rw [hp]
    obtain ⟨n, d, x, _, _, _, hbij⟩ := Corepresented.exists_aeval_bijective_cyclicTail
      (corepresentation H) (b.toCorepresentedTorusAction e) ha 1
    exact Corepresented.connectedSpace_cutGroupScheme _ hbij
  have hle := le_semigroupSubgroup_of_hasLieImage b isSplitTorus_gm P
    ⟨_, weightHom b e P, ⟨inferInstance, rfl⟩, isClosedSubgroup_weightHom b e P,
      inferInstance, hconn⟩ (isStable_range_weightHom b e P) (hasLieImage_range_weightHom b e P)
  have heq : Dynamic.unipotent χ = semigroupSubgroup b P :=
    dynamicUnipotentSemigroupComparison H S isSplitTorus_gm χ (𝟙 S)
  rw [heq]
  apply hle _
  rw [mem_range_weightHom_affine, mem_weightSubgroup_iff_eigenfunction]
  intro α hα f hf
  obtain ⟨m, rfl⟩ := Gm.powerHom_surjective k α
  change ¬0 < gmEndEquiv k (𝟙 S ≫ Gm.powerHom _ m) at hα
  rw [Category.id_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id] at hα
  rw [hy m (le_of_not_gt hα) f hf, Lie.pointCoordinates_one]
  rfl

end TorusActionCoordinates
end Langlands.GroupScheme

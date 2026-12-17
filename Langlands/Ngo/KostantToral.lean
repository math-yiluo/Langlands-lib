import Langlands.Ngo.KostantDegrees
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.Lie.VectorSchemeProof

/-! # Toral Lie directions in lattice coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme MvPolynomial
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
universe u v
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {κ : Type v} [Fintype κ]

abbrev extend (A : Type u) [CommRing A] [Algebra k A] (x : Additive (lieKernel G k)) :
    Additive (lieKernel G A) := lieKernelMapLinear G (Algebra.ofId k A) x

def combine (x : κ → Additive (lieKernel G k)) (a : κ → A) : Additive (lieKernel G A) :=
  ∑ i, a i • extend A (x i)

lemma map_extend (f : A →ₐ[k] B) (x : Additive (lieKernel G k)) :
    lieKernelMapLinear G f (extend A x) = extend B x := by
  apply Additive.toMul.injective
  unfold extend
  rw [lieKernelMapLinear_toMul, lieKernelMapLinear_toMul, ← lieKernelMap_comp,
    lieKernelMapLinear_toMul]
  rw [show f.comp (Algebra.ofId k A) = Algebra.ofId k B by ext]

lemma map_combine (f : A →ₐ[k] B) (x : κ → Additive (lieKernel G k)) (a : κ → A) :
    lieKernelMapLinear G f (combine x a) = combine x (fun i => f (a i)) := by
  simp only [combine, map_sum, map_smulₛₗ, map_extend]
  rfl

lemma combine_scale (x : κ → Additive (lieKernel G k)) (a : κ → A) (z : A) :
    combine x (fun i => z * a i) = z • combine x a := by
  simp only [combine, Finset.smul_sum, mul_smul]

lemma eval_map (f : A →ₐ[k] B) (x : Additive (lieKernel G A)) (P : Lie.functionAlgebra G) :
    f (Lie.evaluation G A x P) = Lie.evaluation G B (lieKernelMapLinear G f x) P :=
  DFunLike.congr_fun (Lie.evaluation_naturality G f x).symm P

section Torus

open SplitCharacterPoint
variable {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.X.hom]

omit [IsAffineHom T.X.hom] in
private lemma fst_one (χ : characterLattice T) (z : Additive (lieKernel T.toGrp A)) :
    (value χ z.toMul.val : DualNumber A).fst = 1 := by
  have h := value_affineMap (TrivSqZeroExt.fstHom k A A) χ z.toMul.val
  change (value χ (Lie.reduction T.toGrp z.toMul.val) : A) = _ at h
  rw [show Lie.reduction T.toGrp z.toMul.val = 1 from z.toMul.property] at h
  refine h.symm.trans ?_
  rw [value, MonObj.one_comp, map_one, Units.val_one]

set_option maxHeartbeats 500000 in
private def charLin (χ : characterLattice T) : Additive (lieKernel T.toGrp A) →ₗ[A] A where
  toFun z := (value χ z.toMul.val : DualNumber A).snd
  map_add' x y := by
    have h : value χ (x.toMul.val * y.toMul.val) = value χ x.toMul.val * value χ y.toMul.val := by
      rw [value, value, value, MonObj.mul_comp, map_mul]
    change (value χ (x.toMul.val * y.toMul.val) : DualNumber A).snd = _
    rw [h, Units.val_mul, TrivSqZeroExt.snd_mul, fst_one, fst_one]
    rw [one_smul, MulOpposite.op_one, one_smul, add_comm]
  map_smul' c x := by
    rw [lieKernel_smul_toMul, lieKernelScale_val, value_affineMap]
    exact GeneralLinear.DualNumber.epsilonScale_snd c (value χ x.toMul.val)

private lemma tangent_combine [DecidableEq κ] (ht : IsSplitTorus T.toGrp)
    (L : Module.Basis κ ℤ (characterLattice T)) (a : κ → A)
    (t : κ → Additive (lieKernel T.toGrp k))
    (h : ∀ i j, charLin (L i) (t j) = if i = j then 1 else 0) :
    IsToralTangent (combine t a).toMul ((aeval a).comp (toralCoordinates k L).toAlgHom) := by
  obtain ⟨e, he, _⟩ := toralTangent k T ht
  let z := combine t a
  let f := (e A z.toMul).comp (toralCoordinates k L).symm.toAlgHom
  have eq : f = aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : (toralCoordinates k L).symm (MvPolynomial.X i) = toralLinear k (L i) :=
      (toralCoordinates k L).symm_apply_eq.mpr (toralCoordinates_linear k L i).symm
    change e A z.toMul ((toralCoordinates k L).symm (MvPolynomial.X i)) = _
    rw [hi, he A z.toMul (L i), aeval_X]
    change charLin (L i) (combine t a) = a i
    have hm (j : κ) : charLin (L i) (extend A (t j)) = algebraMap k A (charLin (L i) (t j)) := by
      unfold extend charLin
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lieKernelMapLinear_toMul,
        lieKernelMap_val, value_affineMap]
      rfl
    simp [combine, map_sum, map_smul, hm, h]
  rw [← eq, show f.comp (toralCoordinates k L).toAlgHom = e A z.toMul by
    ext x; simp [f]]
  exact he A z.toMul

end Torus

set_option maxHeartbeats 800000 in
/-- The dual directions to the lattice basis give the toral restriction on every test algebra. -/
theorem toral_directions (p : SplitPinning G) (L : Module.Basis κ ℤ (characterLattice p.torus))
    {r : Lie.functionAlgebra G →ₐ[k] toralAlgebra k (characterLattice p.torus)}
    (hr : IsToralRestriction p r) :
    ∃ v : κ → Additive (lieKernel G k), (∀ i, v i ∈ principalGrade p 0) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (a : κ → A) (P : Lie.functionAlgebra G),
        Lie.evaluation G A (combine v a) P = aeval a (toralCoordinates k L (r P)) := by
  classical
  let := p.isSplitTorus.isAffineHom
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  let f (j : κ) := (aeval fun i => if i = j then (1 : k) else 0).comp (toralCoordinates k L).toAlgHom
  let t (j : κ) := Additive.ofMul ((e k).symm (f j))
  have ht (i j : κ) : charLin (L i) (t j) = if i = j then 1 else 0 := by
    have h := he k ((e k).symm (f j)) (L i)
    rw [Equiv.apply_symm_apply] at h
    refine h.symm.trans ?_
    simp [f]
  let v (i : κ) := Lie.targetMapLinear p.inclusion k (t i)
  refine ⟨v, fun i => ?_, ?_⟩
  · rw [principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨(t i).toMul.val, rfl⟩
  intro A _ _ a P
  have eq : combine v a = Lie.targetMapLinear p.inclusion A (combine t a) := by
    rw [combine, combine, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
  rw [eq]
  exact DFunLike.congr_fun (hr A _ _ (tangent_combine p.isSplitTorus L a t ht)).symm P

end Langlands.Ngo.Kostant

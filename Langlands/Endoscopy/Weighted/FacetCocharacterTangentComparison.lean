import Langlands.Endoscopy.Weighted.FacetCocharacterDescent
import Langlands.GroupScheme.AffineGmAction
import Langlands.GroupScheme.Lie.CocharacterGrading

/-! # Comparing geometric cocharacter tangents from their values on units -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CocharacterDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GmCoordinateAction
open scoped CategoryTheory.MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {F l K : Type u} [Field F] [Field l] [Field K] [Algebra F l] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

private abbrev base (k : Type u) [Field k] := CommAlgCat.of (CommRingCat.of k) k

private def ev {A : Type u} [CommRing A] [Algebra K A] (t : Aˣ) : LaurentPolynomial K →ₐ[K] A :=
  (evaluate (CommAlgCat.ofHom (Algebra.ofId K A) : base K ⟶ CommAlgCat.of K A) t).hom

private theorem ev_single {A : Type u} [CommRing A] [Algebra K A] (t : Aˣ) (n : ℤ) (x : K) :
    ev t (AddMonoidAlgebra.single n x) = algebraMap K A x * (t ^ n : Aˣ) :=
  evaluate_single (CommAlgCat.ofHom (Algebra.ofId K A) : base K ⟶ CommAlgCat.of K A) t n x

/-- Apply the coefficient embedding to a Laurent polynomial. -/
def extendLaurent (j : l →ₐ[F] K) : LaurentPolynomial l →ₐ[F] LaurentPolynomial K :=
  (coefficientMap (CommAlgCat.ofHom j :
    CommAlgCat.of (CommRingCat.of F) l ⟶ CommAlgCat.of (CommRingCat.of F) K)).hom

private theorem ev_extend (j : l →ₐ[F] K) {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra l A] [IsScalarTower F l A]
    [Algebra F B] [Algebra K B] [IsScalarTower F K B]
    (f : A →ₐ[F] B) (hf : ∀ a, f (algebraMap l A a) = algebraMap K B (j a)) (t : Aˣ) :
    ((ev (K := K) (Units.map f.toMonoidHom t)).restrictScalars F).comp (extendLaurent j) =
      f.comp ((ev (K := l) t).restrictScalars F) := by
  apply AlgHom.ext
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single n x =>
    have he : extendLaurent j (AddMonoidAlgebra.single n x) = AddMonoidAlgebra.single n (j x) :=
      coefficientMap_single (CommAlgCat.ofHom j :
        CommAlgCat.of (CommRingCat.of F) l ⟶ CommAlgCat.of (CommRingCat.of F) K) n x
    rw [AlgHom.comp_apply, he, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.restrictScalars_apply, ev_single, ev_single, map_mul, hf, ← map_zpow]
    rfl

private theorem laurent_ext [Infinite l] (j : l →ₐ[F] K) {p q : LaurentPolynomial K}
    (h : ∀ t : lˣ, ev (Units.map j.toMonoidHom t) p = ev (Units.map j.toMonoidHom t) q) :
    p = q := by
  obtain ⟨n, a, ha⟩ := LaurentPolynomial.exists_T_pow (p - q)
  have hz : a = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : l))).image
      j.injective.injOn).mono ?_
    rintro _ ⟨b, hb, rfl⟩
    let t := Units.mk0 b (show b ≠ 0 from hb.2)
    change Polynomial.eval (j t) a = Polynomial.eval (j t) 0
    rw [Polynomial.eval_zero]
    have he : ev (Units.map j.toMonoidHom t) (Polynomial.toLaurent a) = 0 := by
      rw [ha, map_mul, map_sub, h, sub_self, zero_mul]
    change LaurentPolynomial.eval₂ (RingHom.id K) (Units.map j.toMonoidHom t)
      (Polynomial.toLaurent a) = 0 at he
    rw [LaurentPolynomial.eval₂_toLaurent] at he
    exact he
  rw [hz, map_zero] at ha
  have hu : IsUnit (LaurentPolynomial.T (R := K) n) := LaurentPolynomial.isUnit_T _
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp ha.symm)

local notation "Gk" k => Functor.obj (GroupScheme.baseChange (algebraBaseMap F k)) G

/-- Evaluation of a cocharacter on a Laurent variable, viewed in the group
before base change by retaining the larger coefficient algebra. -/
def laurentValue (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gk K) :
    Lie.AffinePoints G (LaurentPolynomial K) :=
  Lie.affineBaseChangeEquiv F K G (LaurentPolynomial K)
    (unitPoint (universal (base K)) ≫ χ.hom.hom)

private theorem specialize {A : Type u} [CommRing A] [Algebra F A] [Algebra K A]
    [IsScalarTower F K A] (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gk K) (t : Aˣ) :
    Lie.affineMap G ((ev (K := K) t).restrictScalars F) (laurentValue χ) =
      Lie.affineBaseChangeEquiv F K G A
        (unitPoint (C := CommAlgCat.of (CommRingCat.of K) A) t ≫ χ.hom.hom) := by
  rw [laurentValue, ← Lie.affineBaseChangeEquiv_naturality]
  congr 1
  let f : base K ⟶ CommAlgCat.of K A := CommAlgCat.ofHom (Algebra.ofId K A)
  change (algSpec _).map (evaluate f t).op ≫ unitPoint (universal (base K)) ≫ χ.hom.hom = _
  rw [← Category.assoc, ← unitPoint_map, map_evaluate_universal f t]

variable [IsAffineHom G.X.hom]

private theorem points_ext [Infinite l] (j : l →ₐ[F] K)
    {x y : Lie.AffinePoints G (LaurentPolynomial K)}
    (h : ∀ t : lˣ, Lie.affineMap G ((ev (K := K) (Units.map j.toMonoidHom t)).restrictScalars F) x =
      Lie.affineMap G ((ev (K := K) (Units.map j.toMonoidHom t)).restrictScalars F) y) :
    x = y := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply G.affinePointEvaluation_injective (CommAlgCat.of F (LaurentPolynomial K))
  funext a
  apply laurent_ext j
  intro t
  let f := CommAlgCat.ofHom ((ev (K := K) (Units.map j.toMonoidHom t)).restrictScalars F)
  exact (G.affinePointEvaluation_map f x a).symm.trans
    ((congrArg (fun z => G.affinePointEvaluation (CommAlgCat.of F K) z a) (h t)).trans
      (G.affinePointEvaluation_map f y a))

/-- Agreement of cocharacter values after scalar extension on the smaller
field's units identifies the full Laurent points. -/
theorem laurentValue_eq [Infinite l] (j : l →ₐ[F] K)
    (χ : (Gm (Spec (CommRingCat.of l))).toGrp ⟶ Gk l)
    (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gk K)
    (h : ∀ t : lˣ, Lie.affineMap G j (value χ t) = value ψ (Units.map j.toMonoidHom t)) :
    Lie.affineMap G (extendLaurent j) (laurentValue χ) = laurentValue ψ := by
  refine points_ext j fun t => ?_
  rw [← Lie.affineMap_comp, ev_extend j j (fun _ => rfl), Lie.affineMap_comp,
    specialize, specialize]
  exact h t

/-- The same comparison on the Lie kernels at the multiplicative tangent. -/
theorem tangent_eq [Infinite l] (j : l →ₐ[F] K)
    (χ : (Gm (Spec (CommRingCat.of l))).toGrp ⟶ Gk l)
    (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gk K)
    (h : ∀ t : lˣ, Lie.affineMap G j (value χ t) = value ψ (Units.map j.toMonoidHom t)) :
    lieKernelMapLinear G j (Lie.kernelBaseChangeLinearEquiv F l G l (Lie.cocharacterLieVector χ)) =
      Lie.kernelBaseChangeLinearEquiv F K G K (Lie.cocharacterLieVector ψ) := by
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) j
  have hf (z : l) : f (algebraMap l (DualNumber l) z) = algebraMap K (DualNumber K) (j z) :=
    TrivSqZeroExt.ext rfl (map_zero j)
  have hu : Units.map f.toMonoidHom (splitTorus.infinitesimalUnit l 1) =
      splitTorus.infinitesimalUnit K 1 := Units.ext (TrivSqZeroExt.ext (map_one j) (map_one j))
  have he := congrArg (Lie.affineMap G
    ((ev (K := K) (Units.map f.toMonoidHom (splitTorus.infinitesimalUnit l 1))).restrictScalars F))
    (laurentValue_eq j χ ψ h)
  dsimp only at he
  rw [← Lie.affineMap_comp, ev_extend j f hf, Lie.affineMap_comp, hu, specialize, specialize] at he
  apply Additive.toMul.injective
  apply Subtype.ext
  exact he

end Langlands.Endoscopy.Weighted.Facet.CocharacterDescent

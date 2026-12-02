import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelExistence
import Langlands.GroupScheme.Rational.RootQuotientLieEquiv
import Langlands.GroupScheme.Rational.RootPointLieCoordinates
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # The root weights of Heisenberg chart tangents -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.RelativeRoot

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom U.X.hom]
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}

namespace DoubleRootCommutatorPairing

variable (C : DoubleRootCommutatorPairing i a hj hj₂) [IsAffineHom C.V.X.hom]
    (hS : IsSplitTorus S.toGrp) (ha : a ≠ 0)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i)

/-- The intrinsic quotient point-to-Lie homomorphism on the rational points of a root
subgroup, with values in the ambient generic Lie algebra. -/
def quotientRootPointLie (R : Type u) [CommRing R] [Algebra R k] :
    Additive ((subgroup i a).carrier (Over.mk (𝟙 _))) →+ GenericLie R G :=
  ((GenericLie.equiv R G).symm.toAddMonoidHom.comp (weightSpace i a).subtype.toAddMonoidHom).comp
    ((C.rootQuotientPointLieEquiv hS ha hhigh).toAddMonoidHom.comp
      ((rationalPoints.map C.q).toAdditive.comp (hj.pointsEquiv _).symm.toAdditive.toAddMonoidHom))

@[simp] theorem equiv_quotientRootPointLie_map (R : Type u) [CommRing R] [Algebra R k]
    (g : rationalPoints U) :
    GenericLie.equiv R G (C.quotientRootPointLie hS ha hhigh R (Additive.ofMul (hj.pointsEquiv _ g))) =
      (C.rootQuotientPointLieEquiv hS ha hhigh (Additive.ofMul (rationalPoints.map C.q g))).val := by
  change GenericLie.equiv R G ((GenericLie.equiv R G).symm
    (C.rootQuotientPointLieEquiv hS ha hhigh (Additive.ofMul
      (rationalPoints.map C.q ((hj.pointsEquiv _).symm (hj.pointsEquiv _ g))))).val) = _
  rw [LinearEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

end DoubleRootCommutatorPairing

namespace HeisenbergNormalForm

variable {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates C.action a e)
    (he₂ : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e₂)
    (hb : IsBilinearVectorPairing e e₂ N.cocycle)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom U.X.hom] in
/-- The torus action scales the central coordinate of a rational point by the square of the
root character value. -/
theorem ratCenter_act (s : rationalPoints S.toGrp) (g : rationalPoints U) :
    ratCenter he.1 he₂.1 hb ((subgroupAction i a j hj).act s g) =
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm a) s : k) ^ 2 •
        ratCenter he.1 he₂.1 hb g := by
  obtain ⟨p, rfl⟩ := (N.chartEquiv he.1 he₂.1 hb (Over.mk (𝟙 _))).surjective g
  funext l
  simp only [ratCenter, Pi.smul_apply, smul_eq_mul]
  rw [act_chartEquiv he.1 he₂.1 hb he he₂, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  refine (map_mul (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom _ _).trans ?_
  exact congrArg (· * _) ((map_pow (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom _ 2).trans rfl)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom U.X.hom] in
private theorem act_liePoint_vector (v : Fin d → k) {A : Type u} [CommRing A] [Algebra k A]
    (s : Lie.AffinePoints S.toGrp A) :
    (subgroupAction i a j hj).act (Lie.constant S.toGrp s)
      (Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (Algebra.ofId k A)) (liePoint he.1 he₂.1 hb v 0)) =
    Lie.affineMap U (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k)
      (Lie.characterValue a s : A))
      (Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (Algebra.ofId k A)) (liePoint he.1 he₂.1 hb v 0)) := by
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) (DualNumber A)))
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k A)
  let z := Lie.affineMap U f (liePoint he.1 he₂.1 hb v 0)
  let w := Lie.constant S.toGrp s
  let c : A := (Lie.characterValue a s : A)
  let β := ((Gm.pointsEquiv _ T (w ≫ (CommGroupScheme.groupHom a).hom.hom)) : Γ(T.left, ⊤))
  let p := (N.chartEquiv he.1 he₂.1 hb T).symm z
  have hβ : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom β =
      TrivSqZeroExt.inl c := by
    change (Lie.characterValue a (Lie.constant S.toGrp s) : DualNumber A) = _
    rw [Lie.constant, CocharacterDatum.characterValue_affineMap]
    rfl
  have hpv (l : Fin d) : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom (p.vec l) =
      TrivSqZeroExt.inr (algebraMap k A (v l)) := by
    dsimp only [p, z, T]
    rw [chartVec_affineMap he.1 he₂.1 hb f (liePoint he.1 he₂.1 hb v 0) l,
      liePoint, MulEquiv.symm_apply_apply, ΓSpecIso_hom_epsSection]
    change (⟨algebraMap k A 0, algebraMap k A (v l)⟩ : DualNumber A) = _
    rw [map_zero]
    rfl
  have hpc (l : Fin m) : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom (p.center l) =
      0 := by
    dsimp only [p, z, T]
    rw [chartCenter_affineMap he.1 he₂.1 hb f (liePoint he.1 he₂.1 hb v 0) l,
      liePoint, MulEquiv.symm_apply_apply]
    change f ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom (epsSection k 0)) = 0
    rw [epsSection_zero, map_zero, map_zero]
  let u := GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) c
  change (subgroupAction i a j hj).act w z = Lie.affineMap U u z
  have h := act_chartEquiv he.1 he₂.1 hb he he₂ T w p
  rw [show N.chartEquiv he.1 he₂.1 hb T p = z from (N.chartEquiv he.1 he₂.1 hb T).apply_symm_apply z] at h
  rw [h]
  apply (N.chartEquiv he.1 he₂.1 hb T).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom (β * p.vec l) =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom
        (((N.chartEquiv he.1 he₂.1 hb T).symm (Lie.affineMap U u z)).vec l)
    rw [chartVec_affineMap he.1 he₂.1 hb u z l, map_mul, hβ, hpv,
      TrivSqZeroExt.inl_mul_inr]
    apply TrivSqZeroExt.ext
    · exact (GeneralLinear.DualNumber.epsilonScale_fst c _).symm
    · let z₀ : DualNumber A := TrivSqZeroExt.inr (algebraMap k A (v l))
      change c * z₀.snd = (GeneralLinear.DualNumber.epsilonScale c z₀).snd
      exact (GeneralLinear.DualNumber.epsilonScale_snd c z₀).symm
  · funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom (β ^ 2 * p.center l) =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom
        (((N.chartEquiv he.1 he₂.1 hb T).symm (Lie.affineMap U u z)).center l)
    rw [chartCenter_affineMap he.1 he₂.1 hb u z l, map_mul, hpc, mul_zero, map_zero]

omit [Smooth G.X.hom] in
/-- A tangent with zero central chart coordinate maps into weight `a` in the ambient group.
The equation holds after every affine scalar test. -/
theorem map_lieOf_vector_mem_weightSpace (R : Type u) [CommRing R] [Algebra R k] (v : Fin d → k) :
    GenericLie.equiv R G (GenericLie.map R j (lieOf he.1 he₂.1 hb R v 0)) ∈ weightSpace i a := by
  intro A _ _ s
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k A)
  let z := Lie.affineMap U f (liePoint he.1 he₂.1 hb v 0)
  let c : A := (Lie.characterValue a s : A)
  let u := GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) c
  change Lie.constant G (s ≫ i.hom.hom) * (z ≫ j.hom.hom) *
      (Lie.constant G (s ≫ i.hom.hom))⁻¹ = Lie.affineMap U u z ≫ j.hom.hom
  have hconst : Lie.constant G (s ≫ i.hom.hom) = Lie.constant S.toGrp s ≫ i.hom.hom := by
    simp only [Lie.constant, Lie.affineMap_apply, Category.assoc]
  rw [hconst, ← subgroupAction_act_comp i a j hj, act_liePoint_vector he he₂ hb]

variable [IsAffineHom C.V.X.hom]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
private theorem q_lieOf_vector (v : Fin d → k) :
    vectorLieCoordinates e he.1 (CommAlgCat.of k k)
      (Lie.targetMapLinear C.q k (lieOf he.1 he₂.1 hb k v 0)) = v := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    ((e _ (liePoint he.1 he₂.1 hb v 0 ≫ C.q.hom.hom)).toAdd l)).snd = v l
  rw [liePoint, chartEquiv_comp_q he.1 he₂.1 hb, MulEquiv.apply_symm_apply, toAdd_ofAdd,
    ΓSpecIso_hom_epsSection]
  rfl

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom U.X.hom] [IsAffineHom C.V.X.hom] in
private theorem ratVec_q (g : rationalPoints U) :
    rationalCoordinateVector e (rationalPoints.map C.q g) = ratVec he.1 he₂.1 hb g := by
  obtain ⟨p, rfl⟩ := (N.chartEquiv he.1 he₂.1 hb (Over.mk (𝟙 _))).surjective g
  funext l
  simp only [rationalCoordinateVector, rationalPoints.map_apply, ratVec, chartEquiv_comp_q,
    MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- The differential of a chart tangent with vector coordinate read from a point and central
coordinate zero is the intrinsic Lie vector of the image of the point in the quotient. -/
theorem map_lieOf_ratVec_zero_eq_quotientRootPointLie
    (hS : IsSplitTorus S.toGrp) (ha : a ≠ 0)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i)
    (R : Type u) [CommRing R] [Algebra R k] (g : rationalPoints U) :
    GenericLie.map R j (lieOf he.1 he₂.1 hb R (ratVec he.1 he₂.1 hb g) 0) =
      C.quotientRootPointLie hS ha hhigh R (Additive.ofMul (hj.pointsEquiv _ g)) := by
  let Y : Additive (lieKernel U k) := lieOf he.1 he₂.1 hb k (ratVec he.1 he₂.1 hb g) 0
  let Z : weightSpace i a := ⟨Lie.targetMapLinear j k Y,
    map_lieOf_vector_mem_weightSpace he he₂ hb k (ratVec he.1 he₂.1 hb g)⟩
  have hq : Lie.targetMapLinear C.q k Y = vectorPointLieEquiv e he.1 (CommAlgCat.of k k)
      (Additive.ofMul (rationalCoeffEquiv k C.V (rationalPoints.map C.q g))) := by
    apply (vectorLieCoordinates e he.1 (CommAlgCat.of k k)).injective
    rw [show vectorLieCoordinates e he.1 (CommAlgCat.of k k) (Lie.targetMapLinear C.q k Y) =
        ratVec he.1 he₂.1 hb g from q_lieOf_vector he he₂ hb _,
      vectorLieCoordinates_vectorPointLieEquiv, toMul_ofMul,
      toAdd_vectorAffineCoordinates_rationalCoeffEquiv he.1, ratVec_q he he₂ hb]
  have hZ := C.rootQuotientLieEquiv_symm_apply hS ha hhigh Y Z (by
    change Lie.targetMapLinear j k Y - Lie.targetMapLinear j k Y ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _)
  let hw := C.weightVectorStructure.1.choose_spec.choose_spec
  rw [hq, vectorPointLieEquiv_eq_of_weight hS ha he hw] at hZ
  apply (GenericLie.equiv R G).injective
  rw [DoubleRootCommutatorPairing.equiv_quotientRootPointLie_map]
  exact (congrArg Subtype.val hZ).symm

end HeisenbergNormalForm

end Langlands.GroupScheme.RelativeRoot

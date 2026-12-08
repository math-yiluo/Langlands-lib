import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.ClosedImmersionPointLift
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.UnipotentPowerPolynomial
import Langlands.GroupScheme.Rational.UnipotentProductBound

/-!
# Positive powers on affine points of unipotent groups

The inverse to a positive power on a characteristic-zero unipotent group is
represented by a morphism of its underlying scheme. The construction uses a
closed matrix embedding and a polynomial binomial expansion.
-/

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.GroupScheme

universe u

variable {k : Type u} [Field k]
variable {U : GroupScheme (Spec (CommRingCat.of k))} {m : ℕ}

private theorem affineMatrix_sub_one_pow_eq_zero
    (hU : IsUnipotent U) (ρ : MatrixRepresentation U (Fin m))
    (S : CommAlgCat.{u} (CommRingCat.of k)) (x : U.affinePoints S) :
    ((ρ.affineMatrix S x).val - 1) ^ (m + 1) = 0 := by
  let e := (Corepresented.affineSectionsAlgEquiv S).symm.toAlgHom
  have h := ρ.pointMatrix_sub_one_pow_eq_zero_of_isUnipotent hU
    ((algSpec (CommRingCat.of k)).obj (op S)) x
  rw [ρ.pointMatrix_eq_affineMatrix] at h
  change (e.mapMatrix (ρ.affineMatrix S x).val - 1) ^ m = 0 at h
  have he : e.mapMatrix (((ρ.affineMatrix S x).val - 1) ^ m) = e.mapMatrix 0 := by
    simpa only [map_pow, map_sub, map_one, map_zero] using h
  have hm : ((ρ.affineMatrix S x).val - 1) ^ m = 0 := by
    ext i j
    apply (Corepresented.affineSectionsAlgEquiv S).symm.injective
    exact congrArg (fun M => M i j) he
  rw [pow_succ, hm, zero_mul]

variable [CharZero k]

set_option maxHeartbeats 800000 in
private theorem exists_affineMatrix_eq_binomialPower [IsAffine U.X.left]
    (hU : IsUnipotent U) (ρ : MatrixRepresentation U (Fin m)) (hρ : IsClosedSubgroup ρ)
    {R : Type u} [CommRing R] [Algebra k R]
    (x : U.affinePoints (CommAlgCat.of k R)) (r : R) :
    ∃ y : U.affinePoints (CommAlgCat.of k R),
      (ρ.affineMatrix (CommAlgCat.of k R) y).val =
        UnipotentMatrix.binomialPower k m ((ρ.affineMatrix (CommAlgCat.of k R) x).val - 1) r := by
  let S := CommAlgCat.of k R
  let S' := CommAlgCat.of k R[X]
  let G := GeneralLinear.groupScheme (Fin m) (CommRingCat.of k)
  let gl := GeneralLinear.affinePointsEquiv (Fin m) (CommRingCat.of k)
  let M := (ρ.affineMatrix S x).val
  let B := UnipotentMatrix.binomialPowerPolynomial k m (M - 1) (X : R[X])
  have hM : (M - 1) ^ (m + 1) = 0 := affineMatrix_sub_one_pow_eq_zero hU ρ S x
  have hB : IsUnit B := by
    apply UnipotentMatrix.isUnit_binomialPower
    rw [← map_pow, hM, map_zero]
  let b := hB.unit
  let z : G.affinePoints S' := (gl S').symm b
  let specialize (t : R) : S' ⟶ S := CommAlgCat.ofHom ((aeval t).restrictScalars k)
  have hz (t : R) :
      (gl S (G.affinePointMap (specialize t) z)).val =
        UnipotentMatrix.binomialPower k m (M - 1) t := by
    dsimp only [gl]
    rw [G.affinePointMap_apply, GeneralLinear.affinePointsEquiv_naturality]
    change (Polynomial.evalRingHom t).mapMatrix (gl S' z).val = _
    rw [show gl S' z = b from (gl S').apply_symm_apply b, hB.unit_spec]
    rw [UnipotentMatrix.eval_binomialPowerPolynomial, eval_X]
  have hz_nat (n : ℕ) :
      G.affinePointMap (specialize (n : R)) z = (x ^ n) ≫ ρ.hom.hom := by
    apply (gl S).injective
    apply Units.val_injective
    rw [hz, UnipotentMatrix.binomialPower_natCast k m _ hM, add_comm 1 (M - 1), sub_add_cancel]
    change M ^ n = (ρ.affineMatrix S (x ^ n)).val
    rw [map_pow]
    rfl
  have hkernel (a : Γ(G.X.left, ⊤)) (ha : ρ.hom.hom.left.appTop a = 0) :
      G.affinePointEvaluation S' z a = 0 := by
    apply UnipotentMatrix.polynomial_eq_zero_of_eval_natCast k
    intro n
    change specialize (n : R) (G.affinePointEvaluation S' z a) = 0
    rw [← G.affinePointEvaluation_map, hz_nat, affinePointEvaluation_postcomp, ha, map_zero]
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : IsAffine G.X.left := GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of k)
  obtain ⟨y, hy⟩ := exists_comp_eq_of_evaluation_eq_zero ρ R[X] z hkernel
  refine ⟨U.affinePointMap (specialize r) y, ?_⟩
  change (gl S (((algSpec (CommRingCat.of k)).map (specialize r).op ≫ y) ≫ ρ.hom.hom)).val = _
  rw [Category.assoc, hy]
  exact hz r

private theorem bijective_affinePoint_pow [IsAffine U.X.left]
    (hU : IsUnipotent U) (ρ : MatrixRepresentation U (Fin m)) (hρ : IsClosedSubgroup ρ)
    {R : Type u} [CommRing R] [Algebra k R] (n : ℕ) (hn : 0 < n) :
    Function.Bijective (fun x : U.affinePoints (CommAlgCat.of k R) => x ^ n) := by
  let S := CommAlgCat.of k R
  let : Mono ρ.hom.hom := hρ.mono_overHom
  have hinj : Function.Injective (fun x : U.affinePoints S => (ρ.affineMatrix S x).val) := by
    intro x y h
    apply (cancel_mono ρ.hom.hom).mp
    exact (GeneralLinear.affinePointsEquiv (Fin m) (CommRingCat.of k) S).injective
      (Units.val_injective h)
  have hinverse (x : U.affinePoints S) :=
    UnipotentMatrix.unipotentMatrixPowerPolynomial k R (Fin m) m n hn
      (ρ.affineMatrix S x).val (affineMatrix_sub_one_pow_eq_zero hU ρ S x)
  constructor
  · intro x y h
    apply hinj
    have hxy : (ρ.affineMatrix S x).val ^ n = (ρ.affineMatrix S y).val ^ n := by
      simpa only [map_pow, Units.val_pow_eq_pow_val] using
        congrArg (fun z : U.affinePoints S => (ρ.affineMatrix S z).val) h
    change (ρ.affineMatrix S x).val = (ρ.affineMatrix S y).val
    rw [← (hinverse x).2, hxy, (hinverse y).2]
  · intro x
    obtain ⟨y, hy⟩ := exists_affineMatrix_eq_binomialPower hU ρ hρ x (algebraMap k R ((n : k)⁻¹))
    refine ⟨y, hinj ?_⟩
    change (ρ.affineMatrix S (y ^ n)).val = (ρ.affineMatrix S x).val
    rw [map_pow, Units.val_pow_eq_pow_val, hy]
    exact (hinverse x).1

/-- Every positive power on affine points of a unipotent group in characteristic
zero has an inverse induced by a morphism of the underlying scheme over the field. -/
def UnipotentPointPowersStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (U : GroupScheme (Spec (CommRingCat.of k))),
    IsUnipotent U → IsAffineHom U.X.hom → LocallyOfFiniteType U.X.hom →
    ∀ n : ℕ, 0 < n → ∃ q : U.X ⟶ U.X,
      ∀ (S : CommAlgCat.{u} (CommRingCat.of k)) (x : U.affinePoints S),
        (x ≫ q : U.affinePoints S) ^ n = x ∧ (x ^ n) ≫ q = x

theorem unipotentPointPowers : UnipotentPointPowersStatement.{u} := by
  intro k _ _ U hU hAff hft n hn
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  obtain ⟨m, ρ, hρ⟩ := affineLinearEmbeddingStatement k U hAff hft
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := (essImage_algSpec (G := U.X)).mpr (by infer_instance)
  have hp (S : CommAlgCat.{u} (CommRingCat.of k)) :
      Function.Bijective (fun x : U.affinePoints S => x ^ n) :=
    bijective_affinePoint_pow (R := S) hU ρ hρ n hn
  obtain ⟨y, hy⟩ := (hp B).2 e.hom
  have hright (S : CommAlgCat.{u} (CommRingCat.of k)) (x : U.affinePoints S) :
      (x ≫ (e.inv ≫ y) : U.affinePoints S) ^ n = x := by
    let f : U.affinePoints B →* U.affinePoints S := (U.points.map (x ≫ e.inv).op).hom
    have h : f (y ^ n) = f e.hom := congrArg f hy
    rw [map_pow] at h
    change ((x ≫ e.inv) ≫ y : U.affinePoints S) ^ n = (x ≫ e.inv) ≫ e.hom at h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  exact ⟨e.inv ≫ y, fun S x => ⟨hright S x, (hp S).1 (hright S (x ^ n))⟩⟩

/-- On points over a topological algebra, every positive power is a
homeomorphism for the evaluation topology. -/
theorem IsUnipotent.exists_powHomeomorph_affinePoints (hU : IsUnipotent U)
    (hAff : IsAffineHom U.X.hom) (hft : LocallyOfFiniteType U.X.hom)
    (S : CommAlgCat.{u} (CommRingCat.of k)) [TopologicalSpace S] [IsTopologicalRing S]
    (n : ℕ) (hn : 0 < n) :
    letI := U.affinePointsTopologicalSpace S
    ∃ p : U.affinePoints S ≃ₜ U.affinePoints S, ∀ x, p x = x ^ n := by
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  let : TopologicalSpace (U.affinePoints S) := U.affinePointsTopologicalSpace S
  let : IsTopologicalGroup (U.affinePoints S) := U.affinePointsIsTopologicalGroup S
  obtain ⟨q, hq⟩ := unipotentPointPowers k U hU hAff hft n hn
  exact ⟨{
    toFun := fun x => x ^ n
    invFun := fun x => x ≫ q
    left_inv := fun x => (hq S x).2
    right_inv := fun x => (hq S x).1
    continuous_toFun := continuous_id.pow n
    continuous_invFun := U.continuous_affinePointPostcomp S q }, fun _ => rfl⟩

end Langlands.GroupScheme

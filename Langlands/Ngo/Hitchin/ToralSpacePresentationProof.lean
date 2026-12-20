import Langlands.Ngo.Hitchin.ToralSpacePresentation
import Langlands.Ngo.ToralTwist.FrameCocycle
import Langlands.Ngo.Hitchin.CoefficientFamily
import Langlands.Ngo.Hitchin.WeightedTwistProof
import Langlands.Ngo.Hitchin.SplitCameralDescent
import Langlands.Ngo.ToralDiscriminantProof
import Langlands.GroupScheme.Cartier.FiniteDualSpectrum
import Langlands.GroupScheme.Rational.TorusActionPoints
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Free

/-! # Lattice coordinates on the twisted Cartan space and regular points in every fibre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Module
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.Scheme.Modules
open Langlands.GroupScheme.Cartier.FiniteDual
open scoped Matrix CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo.Hitchin.ToralSpace

section Lattice

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]

/-- The rank of the character lattice. -/
abbrev rk : ℕ := Module.finrank ℤ M

/-- The chosen basis of the character lattice. -/
abbrev lattice : Basis (Fin (rk M)) ℤ M := Module.finBasis ℤ M

/-- The differentials of characters, as an additive map. -/
def linearHom : M →+ toralAlgebra k M :=
  (SymmetricAlgebra.ι k (k ⊗[ℤ] M)).toAddMonoidHom.comp
    (TensorProduct.mk ℤ k M 1).toAddMonoidHom

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma linearHom_apply (m : M) : linearHom k M m = toralLinear k m := rfl

variable {k M}

/-- Points of the split Cartan space in a commutative algebra are their values on the
basis characters. -/
def linearPoints (L : Type u) [CommRing L] [Algebra k L] :
    (Fin (rk M) → L) ≃ (toralAlgebra k M →ₐ[k] L) :=
  (((Algebra.TensorProduct.basis k (lattice M)).constr k).toEquiv).trans SymmetricAlgebra.lift

lemma linearPoints_apply (L : Type u) [CommRing L] [Algebra k L] (c : Fin (rk M) → L)
    (i : Fin (rk M)) : linearPoints L c (toralLinear k (lattice M i)) = c i := by
  simp only [linearPoints, toralLinear, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    SymmetricAlgebra.lift_ι_apply]
  rw [← Algebra.TensorProduct.basis_apply, Basis.constr_basis]

lemma linearPoints_symm_apply (L : Type u) [CommRing L] [Algebra k L]
    (φ : toralAlgebra k M →ₐ[k] L) (i : Fin (rk M)) :
    (linearPoints L).symm φ i = φ (toralLinear k (lattice M i)) := by
  conv_rhs => rw [← (linearPoints L).apply_symm_apply φ]
  rw [linearPoints_apply]

end Lattice

section Matrix

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {I : Type w} {N : Type z} [AddCommGroup N] {R : RootDatum I M N}

/-- The matrix of an automorphism on the character lattice. -/
def weightMatrix (φ : R.Aut) : Matrix (Fin (rk M)) (Fin (rk M)) ℤ :=
  LinearMap.toMatrix (lattice M) (lattice M) (φ.weightEquiv : M →ₗ[ℤ] M)

lemma weightMatrix_mul (φ ψ : R.Aut) :
    weightMatrix (φ * ψ) = weightMatrix φ * weightMatrix ψ := by
  unfold weightMatrix
  rw [← LinearMap.toMatrix_comp]
  rfl

lemma weightMatrix_one : weightMatrix (1 : R.Aut) = 1 := by
  unfold weightMatrix
  rw [show ((1 : R.Aut).weightEquiv : M →ₗ[ℤ] M) = LinearMap.id from LinearMap.ext fun _ => rfl]
  exact LinearMap.toMatrix_id _

lemma weightMatrix_apply (φ : R.Aut) (i j : Fin (rk M)) :
    weightMatrix φ i j = (lattice M).repr (φ.weightEquiv (lattice M j)) i :=
  LinearMap.toMatrix_apply _ _ _ _ _

variable (k : Type u) [Field k] {Θ : Type v} [Group Θ]

/-- The contragredient action on coordinates with respect to the basis characters. -/
def rep (α : Θ →* R.Aut) : Θ →* GL (Fin (rk M)) k where
  toFun e := Matrix.GeneralLinearGroup.map (Int.castRingHom k)
    { val := (weightMatrix (α e⁻¹))ᵀ
      inv := (weightMatrix (α e))ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← weightMatrix_mul, ← map_mul, mul_inv_cancel, map_one,
          weightMatrix_one, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← weightMatrix_mul, ← map_mul, inv_mul_cancel, map_one,
          weightMatrix_one, Matrix.transpose_one] }
  map_one' := by
    apply Units.ext
    change ((weightMatrix (α 1⁻¹))ᵀ).map (Int.castRingHom k) = 1
    rw [inv_one, map_one, weightMatrix_one, Matrix.transpose_one, Matrix.map_one _ (map_zero _)
      (map_one _)]
  map_mul' e e' := by
    apply Units.ext
    change ((weightMatrix (α (e * e')⁻¹))ᵀ).map (Int.castRingHom k) =
      ((weightMatrix (α e⁻¹))ᵀ).map (Int.castRingHom k) *
        ((weightMatrix (α e'⁻¹))ᵀ).map (Int.castRingHom k)
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, ← weightMatrix_mul, ← map_mul, mul_inv_rev]

lemma rep_apply (α : Θ →* R.Aut) (e : Θ) (i j : Fin (rk M)) :
    (rep k α e).val i j = (weightMatrix (α e⁻¹) j i : k) := by
  change Int.castRingHom k ((weightMatrix (α e⁻¹))ᵀ i j) = _
  rfl

end Matrix

section Frames

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor S Θ} {α : Θ →* R.Aut}

variable (f) in
/-- Coordinates of a point of the split Cartan space after base change to `S`. -/
def coord {T : Over S} (y : T ⟶ (Over.pullback f).obj (toralSpace k M)) (i : Fin (rk M)) :
    Γ(T.left, ⊤) :=
  (specHomEquiv ((Over.map f).obj T) (toralAlgebra k M)).symm
    (((Over.mapPullbackAdj f).homEquiv T (toralSpace k M)).symm y) (toralLinear k (lattice M i))

variable (f) in
/-- Split points over `S` are columns of global functions. -/
def splitPoints (T : Over S) :
    (Fin (rk M) → Γ(T.left, ⊤)) ≃ (T ⟶ (Over.pullback f).obj (toralSpace k M)) :=
  (linearPoints (k := k) (M := M) (sections ((Over.map f).obj T))).trans
    ((specHomEquiv ((Over.map f).obj T) (toralAlgebra k M)).trans
      ((Over.mapPullbackAdj f).homEquiv T (toralSpace k M)))

lemma splitPoints_symm {T : Over S} (y : T ⟶ (Over.pullback f).obj (toralSpace k M)) :
    (splitPoints f T).symm y = coord f y := by
  funext i
  exact linearPoints_symm_apply (k := k) (M := M) (sections ((Over.map f).obj T))
    ((specHomEquiv ((Over.map f).obj T) (toralAlgebra k M)).symm
      (((Over.mapPullbackAdj f).homEquiv T (toralSpace k M)).symm y)) i

lemma coord_natural {T W : Over S} (g : W ⟶ T) (y : T ⟶ (Over.pullback f).obj (toralSpace k M))
    (i : Fin (rk M)) : coord f (g ≫ y) i = g.left.appTop (coord f y i) := by
  unfold coord
  rw [Adjunction.homEquiv_naturality_left_symm, specHomEquiv_naturality]
  rfl

omit [Finite I] in
lemma coord_act {T : Over S} (e : Θ) (y : T ⟶ (Over.pullback f).obj (toralSpace k M)) :
    coord f (y ≫ (relativeSpaceAction f α e).asIso.hom) =
      (GradeDescent.scale f (rep k α) T e).val *ᵥ coord f y := by
  funext i
  have hd : (relativeSpaceAction f α e).asIso.hom =
      (Over.pullback f).map (toralSpaceTransport k R (α e)).asIso.hom := rfl
  have hc : coord f (y ≫ (relativeSpaceAction f α e).asIso.hom) i =
      (specHomEquiv ((Over.map f).obj T) (toralAlgebra k M)).symm
        (((Over.mapPullbackAdj f).homEquiv T (toralSpace k M)).symm y)
        (toralTransport k R (α e)⁻¹ (toralLinear k (lattice M i))) := by
    unfold coord
    rw [hd, Adjunction.homEquiv_naturality_right_symm, toralSpaceTransport_hom]
    erw [specHomEquiv_postcomp]
    rfl
  rw [hc, toralTransport_linear, ← map_inv α e,
    ← (lattice M).sum_repr ((α e⁻¹).weightEquiv (lattice M i)), ← linearHom_apply, map_sum]
  simp only [map_sum, map_zsmul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linearHom_apply, zsmul_eq_mul]
  congr 1
  change _ = (GradeDescent.scalar f T) ((rep k α e).val i j)
  rw [rep_apply, map_intCast, weightMatrix_apply]

private lemma unit_gm (T : Over (Spec (CommRingCat.of k))) (r : (sections T)ˣ) :
    (algΓAlgSpecAdjunction (CommRingCat.of k)).unit.app T ≫
      (Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of k) (sections T)).hom).symm r = (Gm.pointsEquiv _ T).symm r := by
  apply (Gm.pointsEquiv _ T).injective
  rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Units.ext
  change ((algΓAlgSpecAdjunction (CommRingCat.of k)).unit.app T).left.appTop
    (Gm.pointsEquiv _ (specOver (CommRingCat.of k) (sections T))
      ((Gm.affinePointsEquiv (R := CommRingCat.of (sections T))
        (specOver (CommRingCat.of k) (sections T)).hom).symm r)).val = _
  unfold Gm.affinePointsEquiv
  erw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  exact Corepresented.unit_appTop_ΓSpecIso_inv T r.val

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The scalar action is linear of weight one on the split Cartan space. -/
private lemma scale_value (δ : ToralDilation k R) {T : Over (Spec (CommRingCat.of k))}
    (r : (sections T)ˣ) (x : T ⟶ toralSpace k M) (m : M) :
    (specHomEquiv T (toralAlgebra k M)).symm
        (δ.spaceAction.act ((Gm.pointsEquiv _ T).symm r) x) (toralLinear k m) =
      r.val * (specHomEquiv T (toralAlgebra k M)).symm x (toralLinear k m) := by
  obtain ⟨c, rfl⟩ := (specHomEquiv T (toralAlgebra k M)).surjective x
  have h : δ.spaceAction.act ((Gm.pointsEquiv _ T).symm r) (specHomEquiv T _ c) =
      specHomEquiv T _ (dilateToralPoint (A := sections T) r.val c) := by
    rw [specHomEquiv_apply, specHomEquiv_apply, ← unit_gm T r, ← SchemeAction.naturality]
    exact congrArg (_ ≫ ·) (δ.linear (sections T) r c)
  rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact dilateToralPoint_linear (A := sections T) r.val c m

lemma coord_relativeAct (δ : ToralDilation k R) {T : Over S} (t : T ⟶ (Gm S).X)
    (y : T ⟶ (Over.pullback f).obj (toralSpace k M)) :
    coord f (ToralTwist.relativeAct δ.spaceAction t y) =
      (Gm.pointsEquiv S T t).val • coord f y := by
  funext i
  unfold coord ToralTwist.relativeAct
  rw [Equiv.symm_apply_apply, scale_value]
  rfl

variable (A : ToralTwist f ρ α)

/-- Lattice coordinates of points of the twisted Cartan space in outer frames. -/
def coordinates : GradeDescent.Coordinates f ρ (rep k α) A.space.bundle where
  val s x := coord f ((A.space.chart s).symm x)
  nat g s x := by
    obtain ⟨y, rfl⟩ := (A.space.chart s).surjective x
    rw [← A.space.naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    funext i
    exact coord_natural g y i
  change s e x := by
    obtain ⟨y, rfl⟩ := (A.space.chart (ρ.act s (LocallyConstant.const _ e))).surjective x
    rw [Equiv.symm_apply_apply, A.space.changeFrame, Equiv.symm_apply_apply, coord_act,
      Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      Matrix.one_mulVec]

variable {A} {δ : ToralDilation k R} (E : A.Dilation δ)

lemma coordinates_act {T : Over S} (s : ρ.F.obj (op T)) (r : Γ(T.left, ⊤)ˣ)
    (x : T ⟶ A.space.bundle) :
    (coordinates A).val s ((Hitchin.Dilation.ofGm E.spaceAction).act r x) =
      r.val • (coordinates A).val s x := by
  obtain ⟨y, rfl⟩ := (A.space.chart s).surjective x
  change coord f ((A.space.chart s).symm (E.spaceAction.act _ (A.space.chart s y))) =
    r.val • coord f ((A.space.chart s).symm (A.space.chart s y))
  rw [E.space_chart, Equiv.symm_apply_apply, Equiv.symm_apply_apply, coord_relativeAct,
    MulEquiv.apply_symm_apply]

variable (L : GradeDescent.Piece (coordinates (k := k) A))

/-- The one-degree family of descended pieces. -/
abbrev family : PUnit.{u+1} → GradeDescent.Piece (coordinates (k := k) A) := fun _ => L

lemma eval_frame {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ A.space.bundle) (j : PUnit.{u+1}) :
    GradeDescent.evaluate (family L) T x j =
      GradeDescent.Cocycle.sec L.Q (L.B.lift s) ((coordinates A).val s x) :=
  L.agrees x s

lemma evaluate_bijective (T : Over S) : Function.Bijective (GradeDescent.evaluate (family L) T) := by
  apply GradeDescent.evaluate_bijective
  intro W s
  let q : (W ⟶ A.space.bundle) ≃ (PUnit.{u+1} → PulledSection L.M W) :=
    (((A.space.chart s).symm.trans (splitPoints f W).symm).trans
      (GradeDescent.Cocycle.sec L.Q (L.B.lift s)).toEquiv).trans (Equiv.funUnique _ _).symm
  have eq : GradeDescent.evaluate (family L) W = q := by
    funext x j
    rw [eval_frame L s]
    change _ = GradeDescent.Cocycle.sec L.Q (L.B.lift s) ((splitPoints f W).symm
      ((A.space.chart s).symm x))
    rw [splitPoints_symm]
    rfl
  rw [eq]
  exact q.bijective

lemma eval_homogeneous {T : Over S} (r : Γ(T.left, ⊤)ˣ) (x : T ⟶ A.space.bundle)
    (j : PUnit.{u+1}) :
    GradeDescent.evaluate (family L) T ((Hitchin.Dilation.ofGm E.spaceAction).act r x) j =
      (r.val ^ 1) • GradeDescent.evaluate (family L) T x j := by
  rw [pow_one]
  apply L.ext_on
  intro W g s
  erw [← GradeDescent.evaluate_nat (family L) g, Hitchin.Dilation.naturality,
    GradeDescent.Cocycle.map_smul, ← GradeDescent.evaluate_nat (family L) g, eval_frame L s,
    eval_frame L s, coordinates_act E, GradeDescent.Cocycle.sec_smul]
  rfl

/-- The descended lattice coordinates give a vector bundle presentation of weight one. -/
def weighted : WeightedLinearization (Hitchin.Dilation.ofGm E.spaceAction)
    (fun _ : PUnit.{u+1} => L.M) (fun _ => 1) where
  equiv T := Equiv.ofBijective _ (evaluate_bijective L T)
  natural g x j := GradeDescent.evaluate_nat (family L) g x j
  finite := inferInstance
  rank _ := rk M
  locallyFree _ := L.rank
  positive _ := Nat.one_pos
  homogeneous r x j := eval_homogeneous E L r x j

lemma etaleSplit (P : Over S) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
    (s : ρ.F.obj (op P)) : EtaleSplit (fun _ : PUnit.{u+1} => L.M) (fun _ => rk M) :=
  ⟨P.left, P.hom, inferInstance, inferInstance, inferInstance,
    fun _ => ⟨GradeDescent.Cocycle.frame L.Q (L.B.lift s)⟩⟩

theorem hasSplitPresentation (P : Over S) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
    (s : ρ.F.obj (op P)) (D : LineBundle S) : HasSplitPresentation D (E.twistedSpace D) := by
  obtain ⟨L⟩ := GradeDescent.piece_exists (coordinates (k := k) A)
  exact (weighted E L).hasSplitPresentation weightedTwist (etaleSplit L P s) D (scalarTwist _ D)

end Frames

section Points

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]

/-- A nonzero polynomial function on the split Cartan space is nonzero at some point with
values in an infinite domain. -/
lemma exists_algHom_ne_zero {p : toralAlgebra k M} (hp : p ≠ 0) (L : Type u) [CommRing L]
    [IsDomain L] [Infinite L] [Algebra k L] : ∃ φ : toralAlgebra k M →ₐ[k] L, φ p ≠ 0 := by
  let e := SymmetricAlgebra.equivMvPolynomial (Algebra.TensorProduct.basis k (lattice M))
  have hq : MvPolynomial.map (algebraMap k L) (e p) ≠ 0 := by
    intro h
    apply hp
    apply e.injective
    rw [map_zero]
    exact MvPolynomial.map_injective _ (algebraMap k L).injective (h.trans (map_zero _).symm)
  by_contra! hall
  apply hq
  apply MvPolynomial.funext
  intro x
  rw [map_zero, MvPolynomial.eval_map]
  exact hall ((MvPolynomial.aeval x).comp e.toAlgHom)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The point of a spectrum given by an algebra map pulls a principal open back to the
principal open of the image function. -/
lemma preimage_basicOpen {T : Over (Spec (CommRingCat.of k))} {B : Type u} [CommRing B]
    [Algebra k B] (c : B →ₐ[k] sections T) (r : B) :
    (specHomEquiv T B c).left ⁻¹ᵁ PrimeSpectrum.basicOpen r = T.left.basicOpen (c r) := by
  have h := Scheme.preimage_basicOpen_top (specHomEquiv T B c).left
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv r)
  have hb : (specOver (CommRingCat.of k) B).left.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv r) = PrimeSpectrum.basicOpen r :=
    basicOpen_eq_of_affine (R := CommRingCat.of B) r
  rw [hb] at h
  refine h.trans (congrArg T.left.basicOpen ?_)
  exact (Corepresented.adjunction_homEquiv_symm_apply (specHomEquiv T B c) r).symm.trans
    (congrArg (fun φ : B →ₐ[k] sections T => φ r) ((specHomEquiv T B).symm_apply_apply c))

end Points

section Regular

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N}

/-- In good characteristic the discriminant is a nonzero function on the split Cartan space. -/
lemma discriminant_ne_zero [Module.Free ℤ N] [Module.Finite ℤ N] [R.IsReduced] {b : R.Base}
    (hgood : GoodCharacteristic k b) : (rootDiscriminant k R).val ≠ 0 := by
  obtain ⟨hp, -⟩ := toralRootPrime k I M N R b hgood
  let := Fintype.ofFinite I
  rw [rootDiscriminant_val]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne_zero

/-- Over a test scheme whose global functions form an infinite field, the split Chevalley
space has a point in the regular open. -/
lemma exists_regular_point (hdisc : (rootDiscriminant k R).val ≠ 0)
    (T : Over (Spec (CommRingCat.of k))) {K : Type u} [Field K] [Infinite K]
    (e : sections T ≃+* K) : ∃ y : T ⟶ toralBase k R, y.left ⁻¹ᵁ toralRegular k R = ⊤ := by
  have : IsDomain (sections T) := MulEquiv.isDomain K e.toMulEquiv
  have : Infinite (sections T) := Infinite.of_injective e.symm e.symm.injective
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero hdisc (sections T)
  refine ⟨specHomEquiv T (toralInvariants k R) (φ.comp (toralInvariants k R).val), ?_⟩
  have hunit : IsUnit ((φ.comp (toralInvariants k R).val) (rootDiscriminant k R)) := by
    have h1 : e (φ (rootDiscriminant k R).val) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hφ
    simpa using h1.isUnit.map e.symm
  exact (preimage_basicOpen (φ.comp (toralInvariants k R).val) (rootDiscriminant k R)).trans
    (Scheme.basicOpen_of_isUnit (X := T.left) (U := ⊤) hunit)

variable {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor S Θ} {α : Θ →* R.Aut}
  {A : ToralTwist f ρ α} {δ : ToralDilation k R}

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Finite I] in
/-- Global functions on the spectrum of a field, seen over the base field. -/
private def fieldSections (f : S ⟶ Spec (CommRingCat.of k)) {K : Type u} [Field K]
    (h : Spec (CommRingCat.of K) ⟶ S) : sections ((Over.map f).obj (Over.mk h)) ≃+* K :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv

/-- Every point of the curve is the image of a point of the regular open of the twisted
Chevalley bundle. -/
theorem surjective_regular (E : A.Dilation δ) (hdisc : (rootDiscriminant k R).val ≠ 0)
    (D : LineBundle S) : Surjective ((E.twistedRegular D).ι ≫ (E.twistedBase D).hom) := by
  constructor
  intro s₀
  obtain ⟨Z, -, ⟨l⟩, ⟨s⟩, z, hz⟩ := exists_split_chart (Over.mk f) D (ρ := ρ) s₀
  let K := AlgebraicClosure (Z.left.residueField z)
  let g : Spec (CommRingCat.of K) ⟶ Z.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.left.residueField z) K)) ≫
      Z.left.fromSpecResidueField z
  have hg : ∀ p, g p = z := fun p =>
    (Scheme.Hom.comp_apply _ _ p).trans (Scheme.fromSpecResidueField_apply z _)
  let W : Over S := Over.mk (g ≫ Z.hom)
  let h : W ⟶ Z := Over.homMk g rfl
  obtain ⟨y, hy⟩ := exists_regular_point hdisc ((Over.map f).obj W) (fieldSections f (g ≫ Z.hom))
  let v : W ⟶ (Over.pullback f).obj (toralBase k R) :=
    Over.homMk (pullback.lift y.left W.hom (Over.w y)) (pullback.lift_snd _ _ _)
  let x := (E.baseCoords (l.restrict h) (ρ.F.map h.op s)).symm v
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hmem : x.left pt ∈ E.twistedRegular D := by
    change pt ∈ x.left ⁻¹ᵁ E.twistedRegular D
    rw [E.preimage_twistedRegular_coords (l.restrict h) (ρ.F.map h.op s),
      show E.baseCoords (l.restrict h) (ρ.F.map h.op s) x = v from Equiv.apply_symm_apply _ _,
      show v.left ≫ pullback.fst _ _ = y.left from pullback.lift_fst _ _ _, hy]
    trivial
  refine ⟨⟨x.left pt, hmem⟩, ?_⟩
  have hx : x.left ≫ (E.twistedBase D).hom = g ≫ Z.hom := Over.w x
  rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, ← Scheme.Hom.comp_apply, hx,
    Scheme.Hom.comp_apply]
  exact (congrArg Z.hom (hg pt)).trans hz

end Regular

end Langlands.Ngo.Hitchin.ToralSpace

namespace Langlands.Ngo.Hitchin

open ToralSpace in
/-- Ngô §5.3: the twisted Cartan bundle has a split presentation, and the regular open of the
twisted Chevalley bundle meets every fibre. -/
theorem toralSpacePresentation : ToralSpacePresentationStatement.{u, v, w, z} := by
  intro k _ M _ _ _ I _ N _ _ _ R _ b hgood S f Θ _ _ ρ α A d E P _ _ _ ⟨s⟩ D
  exact ⟨hasSplitPresentation E P s D, surjective_regular E (discriminant_ne_zero hgood) D⟩

end Langlands.Ngo.Hitchin

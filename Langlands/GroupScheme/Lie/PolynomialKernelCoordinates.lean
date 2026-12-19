import Langlands.GroupScheme.Rational.TorusWeightPrimitive

/-! # Lie kernel coordinates of a corepresented group with a polynomial coordinate algebra -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Algebra maps out of an algebra presented as a polynomial algebra by `y` correspond to their
values on `y`. -/
def polynomialPointEquiv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    {y : Fin n → A}
    (hy : Function.Bijective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] A))
    (S : Type*) [CommRing S] [Algebra R S] : (A →ₐ[R] S) ≃ (Fin n → S) where
  toFun f := f ∘ y
  invFun v := (MvPolynomial.aeval v).comp (AlgEquiv.ofBijective _ hy).symm.toAlgHom
  left_inv f := by
    ext a
    obtain ⟨q, rfl⟩ := hy.2 a
    have hq : (AlgEquiv.ofBijective _ hy).symm (MvPolynomial.aeval y q) = q :=
      (AlgEquiv.ofBijective _ hy).symm_apply_apply q
    change MvPolynomial.aeval (f ∘ y)
      ((AlgEquiv.ofBijective _ hy).symm (MvPolynomial.aeval y q)) = f (MvPolynomial.aeval y q)
    rw [hq, MvPolynomial.comp_aeval_apply y f q]
    rfl
  right_inv v := by
    funext j
    have hj : (AlgEquiv.ofBijective _ hy).symm (y j) = MvPolynomial.X j :=
      (AlgEquiv.ofBijective _ hy).symm_apply_eq.2 (MvPolynomial.aeval_X y j).symm
    simp [hj]

@[simp] theorem polynomialPointEquiv_apply {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {y : Fin n → A}
    (hy : Function.Bijective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] A))
    (S : Type*) [CommRing S] [Algebra R S] (f : A →ₐ[R] S) (j : Fin n) :
    polynomialPointEquiv hy S f j = f (y j) := rfl

namespace Corepresented

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat).CorepresentableBy B)

section LieKernel

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The point of the corepresented functor over the dual numbers given by a point of the Lie
kernel. -/
abbrev lieKernelPoint (X : Additive (lieKernel (groupScheme F e) A)) :
    F.obj (CommAlgCat.of R (DualNumber A)) :=
  affinePointsEquiv F e (CommAlgCat.of R (DualNumber A)) X.toMul.val

theorem map_fstHom_lieKernelPoint (X : Additive (lieKernel (groupScheme F e) A)) :
    F.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)) (lieKernelPoint e A X) = 1 := by
  rw [lieKernelPoint, ← affinePointsEquiv_naturality]
  have h : (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)).op ≫
      X.toMul.val = 1 := X.toMul.property
  rw [h, map_one]

/-- The constant parts of the coordinates of a point of the Lie kernel are those of the
identity. -/
theorem fst_coord_lieKernelPoint (X : Additive (lieKernel (groupScheme F e) A)) (b : B) :
    (coord e (lieKernelPoint e A X) b).fst = coord e (1 : F.obj (CommAlgCat.of R A)) b := by
  have h := congrArg (fun z => coord e z b) (map_fstHom_lieKernelPoint e A X)
  simp only [coord_map, AlgHom.comp_apply, CommAlgCat.hom_ofHom] at h
  exact h

/-- The infinitesimal part of the coordinate `b` of a point of the Lie kernel. -/
def lieKernelCoord (X : Additive (lieKernel (groupScheme F e) A)) (b : B) : A :=
  (coord e (lieKernelPoint e A X) b).snd

theorem lieKernelCoord_add (X Y : Additive (lieKernel (groupScheme F e) A)) (b : B) :
    lieKernelCoord e A (X + Y) b = lieKernelCoord e A X b + lieKernelCoord e A Y b := by
  unfold lieKernelCoord
  change (coord e (affinePointsEquiv F e _ (X.toMul.val * Y.toMul.val)) b).snd = _
  rw [map_mul]
  exact snd_coord_mul (A := CommAlgCat.of R A) e (map_fstHom_lieKernelPoint e A X) (map_fstHom_lieKernelPoint e A Y) b

theorem lieKernelCoord_smul (c : A) (X : Additive (lieKernel (groupScheme F e) A)) (b : B) :
    lieKernelCoord e A (c • X) b = c * lieKernelCoord e A X b := by
  unfold lieKernelCoord
  change (coord e (affinePointsEquiv F e _ ((algSpec R).map (CommAlgCat.ofHom
    (GeneralLinear.DualNumber.epsilonScaleAlg (R := R) c)).op ≫ X.toMul.val)) b).snd = _
  rw [affinePointsEquiv_naturality, coord_map]
  exact GeneralLinear.DualNumber.epsilonScale_snd c _

/-- Change of coefficients acts on the infinitesimal parts of the coordinates. -/
theorem lieKernelCoord_map [IsAffineHom (groupScheme F e).X.hom] {A' : Type u} [CommRing A']
    [Algebra R A']
    (f : A →ₐ[R] A')
    (X : Additive (lieKernel (groupScheme F e) A)) (b : B) :
    lieKernelCoord e A' (lieKernelMapLinear (groupScheme F e) f X) b =
      f (lieKernelCoord e A X b) := by
  unfold lieKernelCoord
  change (coord e (affinePointsEquiv F e _ ((algSpec R).map (CommAlgCat.ofHom
    (GeneralLinear.DualNumber.coefficientAlgMap f)).op ≫ X.toMul.val)) b).snd = _
  rw [affinePointsEquiv_naturality, coord_map]
  rfl

variable [IsAffineHom (groupScheme F e).X.hom] {n : ℕ} {y : Fin n → B}
  (hy : Function.Bijective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] B))

/-- The infinitesimal parts of the polynomial coordinates `y`, as an `A`-linear map on the Lie
kernel. -/
def lieKernelCoordLinear (y : Fin n → B) :
    Additive (lieKernel (groupScheme F e) A) →ₗ[A] (Fin n → A) where
  toFun X j := lieKernelCoord e A X (y j)
  map_add' X Y := funext fun j => lieKernelCoord_add e A X Y (y j)
  map_smul' c X := funext fun j => lieKernelCoord_smul e A c X (y j)

include hy in
theorem lieKernelCoordLinear_injective :
    Function.Injective (lieKernelCoordLinear e A y) := by
  intro X Y h
  have hc : coord e (lieKernelPoint e A X) = coord e (lieKernelPoint e A Y) := by
    apply (polynomialPointEquiv hy (DualNumber A)).injective
    funext j
    rw [polynomialPointEquiv_apply, polynomialPointEquiv_apply]
    refine TrivSqZeroExt.ext ?_ (congrFun h j)
    rw [fst_coord_lieKernelPoint, fst_coord_lieKernelPoint]
  have hp := (affinePointsEquiv F e _).injective (coord_injective e hc)
  exact Additive.toMul.injective (Subtype.ext hp)

include hy in
theorem lieKernelCoordLinear_surjective :
    Function.Surjective (lieKernelCoordLinear e A y) := by
  intro v
  let φ : B →ₐ[R] DualNumber A := (polynomialPointEquiv hy (DualNumber A)).symm
    fun j => TrivSqZeroExt.inl (coord e (1 : F.obj (CommAlgCat.of R A)) (y j)) + TrivSqZeroExt.inr (v j)
  have hφ (j : Fin n) : φ (y j) =
      TrivSqZeroExt.inl (coord e (1 : F.obj (CommAlgCat.of R A)) (y j)) + TrivSqZeroExt.inr (v j) :=
    congrFun ((polynomialPointEquiv hy (DualNumber A)).apply_symm_apply _) j
  let z : F.obj (CommAlgCat.of R (DualNumber A)) := e.homEquiv (CommAlgCat.ofHom φ)
  have hz : coord e z = φ := by
    change (e.homEquiv.symm (e.homEquiv (CommAlgCat.ofHom φ))).hom = φ
    rw [Equiv.symm_apply_apply]
    rfl
  let x := (affinePointsEquiv F e (CommAlgCat.of R (DualNumber A))).symm z
  have hx : x ∈ (Lie.reduction (groupScheme F e) (A := A)).ker := by
    change (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A A)).op ≫ x = 1
    apply (affinePointsEquiv F e _).injective
    rw [affinePointsEquiv_naturality, MulEquiv.apply_symm_apply, map_one]
    apply coord_injective e
    apply (polynomialPointEquiv hy A).injective
    funext j
    rw [polynomialPointEquiv_apply, polynomialPointEquiv_apply, coord_map, AlgHom.comp_apply,
      hz, hφ, CommAlgCat.hom_ofHom, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  refine ⟨Additive.ofMul ⟨x, hx⟩, funext fun j => ?_⟩
  change (coord e (affinePointsEquiv F e _ x) (y j)).snd = v j
  rw [MulEquiv.apply_symm_apply, hz, hφ]
  simp

/-- **Lie kernel coordinates.** For a corepresented group whose coordinate algebra is the
polynomial algebra on `y`, the infinitesimal parts of the coordinates `y` identify the Lie
kernel over `A` with `Aⁿ`, `A`-linearly. -/
def lieKernelCoordEquiv : Additive (lieKernel (groupScheme F e) A) ≃ₗ[A] (Fin n → A) :=
  LinearEquiv.ofBijective (lieKernelCoordLinear e A y)
    ⟨lieKernelCoordLinear_injective e A hy, lieKernelCoordLinear_surjective e A hy⟩

theorem lieKernelCoordEquiv_apply (X : Additive (lieKernel (groupScheme F e) A)) (j : Fin n) :
    lieKernelCoordEquiv e A hy X j = lieKernelCoord e A X (y j) := rfl

/-- Change of coefficients in Lie kernel coordinates is coordinatewise. -/
theorem lieKernelCoordEquiv_map {A' : Type u} [CommRing A'] [Algebra R A'] (f : A →ₐ[R] A')
    (X : Additive (lieKernel (groupScheme F e) A)) (j : Fin n) :
    lieKernelCoordEquiv e A' hy (lieKernelMapLinear (groupScheme F e) f X) j =
      f (lieKernelCoordEquiv e A hy X j) :=
  lieKernelCoord_map e A f X (y j)

end LieKernel

end Corepresented

end Langlands.GroupScheme

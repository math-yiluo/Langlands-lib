import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.GroupScheme.Rational.SteinbergGaloisDerivatives
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Reductive.LinkedRootParametrization
import Langlands.GroupScheme.Reductive.LocalRootParametrizationRigidity
import Langlands.Geometry.Building.Admissible.SplitAdaptedRootScaling

/-! # Galois transport of pinned simple lifts

Coefficient transport by an automorphism `σ` preserving a Galois pinning carries the pinned
simple lift `u_a(1) v_a(-1) u_a(1)` of a simple root `a` to that of the image simple root,
when the scaling coefficients agree along the induced bijection of simple roots
(`point_simpleLift`). The positive and negative root maps are transported through their
Galois conjugate lines, which are pinned down by torus equivariance and their derivatives. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.KostantGalois

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

local instance gaAffine {k : Type u} [Field k] : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

section Line

variable {k : Type u} [Field k]

/-- A character evaluated on the image of a unit under a cocharacter is the power of the
unit by the pairing. -/
theorem charValue_cocharacter {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice T) (ν : cocharacterLattice T)
    (Z : Over (Spec (CommRingCat.of k))) (g : Z ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    VectorGroup.charValue χ Z (g ≫ (CommGroupScheme.groupHom ν).hom.hom) =
      ((Gm.pointsEquiv _ Z g ^ latticePairing T χ ν : (Γ(Z.left, ⊤))ˣ) : Γ(Z.left, ⊤)) := by
  unfold VectorGroup.charValue
  rw [← comp_groupHom_comp, latticePairing_apply]
  conv_lhs => rw [← (gmEndEquiv k).symm_apply_apply (ν ≫ χ), gmEndEquiv_symm_comp, map_zpow]

open Corepresented.RingCoordinates in
/-- An endomorphism of the additive line commuting with the scalar action of a character
that pairs to two with some cocharacter is multiplication by a scalar. -/
theorem exists_scaleHom_of_equivariant {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice T) (ν : cocharacterLattice T) (hν : latticePairing T χ ν = 2)
    (q : Ga k ⟶ Ga k)
    (hq : ∀ (Z : Over (Spec (CommRingCat.of k))) (t : Z ⟶ T.X) (c : Γ(Z.left, ⊤)),
      rootPoint q Z (VectorGroup.charValue χ Z t * c) =
        VectorGroup.scalarPoint _ Z (VectorGroup.charValue χ Z t * gaCoord (rootPoint q Z c))) :
    ∃ s : k, q = scaleHom s := by
  let F := scalarOperation q
  let A : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of k (LaurentPolynomial k)
  let Z := specOver (CommRingCat.of k) A
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  let u : (Γ(Z.left, ⊤))ˣ := Units.map e.inv.hom.toMonoidHom
    (unitOfInvertible (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial k))
  let t : Z ⟶ T.X := (Gm.pointsEquiv _ Z).symm u ≫ (CommGroupScheme.groupHom ν).hom.hom
  have hx : VectorGroup.charValue χ Z t = e.inv (LaurentPolynomial.T ((2 : ℕ) : ℤ)) := by
    rw [charValue_cocharacter, MulEquiv.apply_symm_apply, hν]
    change ((u ^ (2 : ℕ) : (Γ(Z.left, ⊤))ˣ) : Γ(Z.left, ⊤)) = _
    rw [Units.val_pow_eq_pow_val]
    change (e.inv.hom (LaurentPolynomial.T (1 : ℤ))) ^ 2 = _
    rw [← map_pow, LaurentPolynomial.T_pow]
    rfl
  have hw := hq Z t 1
  rw [mul_one, hx] at hw
  have H := congrArg (fun a => e.hom (gaCoord a)) hw
  simp only [gaCoord, VectorGroup.coordinates_scalarPoint, map_mul,
    Iso.inv_hom_id_apply] at H
  have H' : F.app A (LaurentPolynomial.T ((2 : ℕ) : ℤ)) =
      LaurentPolynomial.T ((2 : ℕ) : ℤ) * F.app A 1 := by
    simpa only [F, scalarOperation, rootPoint, gaCoord, map_one] using H
  have hn := F.naturality
    (CommAlgCat.ofHom (Algebra.ofId k (LaurentPolynomial k))) (1 : k)
  change F.app A (algebraMap k A 1) =
    algebraMap k A (F.app (CommAlgCat.of k k) 1) at hn
  rw [map_one] at hn
  rw [hn] at H'
  refine ⟨F.app (CommAlgCat.of k k) 1, eq_scaleHom_of_scalarOperation ?_⟩
  intro B b
  exact NaturalLine.Operation.eq_mul_of_laurent two_pos F H' B b

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- Torus-equivariant additive lines of one weight, pairing to two with a cocharacter,
are equal when their derivatives at `ε` agree, provided some equivariant line of that
weight represents the root subgroup. -/
theorem eq_of_isTorusEquivariant {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} {χ : characterLattice T} {ν : cocharacterLattice T}
    (hν : latticePairing T χ ν = 2) {w : Ga k ⟶ G}
    (hw : (RelativeRoot.subgroup i χ).IsRepresentedBy w)
    (hwe : VectorGroup.IsTorusEquivariant i w χ) {f g : Ga k ⟶ G}
    (hf : VectorGroup.IsTorusEquivariant i f χ) (hg : VectorGroup.IsTorusEquivariant i g χ)
    (h : Lie.targetMapLinear f (CommRingCat.of k) (gaEpsilon _) =
      Lie.targetMapLinear g (CommRingCat.of k) (gaEpsilon _)) : f = g := by
  have : Mono w.hom.hom := hw.1
  have key : ∀ x : Ga k ⟶ G, VectorGroup.IsTorusEquivariant i x χ →
      ∃ s : k, x = scaleHom s ≫ w := by
    intro x hx
    let q := hw.liftOfLE x
      (MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant i χ x hx)
    have hq : q ≫ w = x := hw.liftOfLE_comp x _
    have hc (Z : Over (Spec (CommRingCat.of k))) (a : Γ(Z.left, ⊤)) :
        rootPoint q Z a ≫ w.hom.hom = rootPoint x Z a := by
      rw [rootPoint, rootPoint, Category.assoc, ← Grp.comp_hom_hom, hq]
    obtain ⟨s, hs⟩ := exists_scaleHom_of_equivariant χ ν hν q (by
      intro Z t c
      apply (cancel_mono w.hom.hom).mp
      have e1 := hx Z t c
      have e2 := hwe Z t (gaCoord (rootPoint q Z c))
      have e3 : VectorGroup.scalarPoint (CommRingCat.of k) Z (gaCoord (rootPoint q Z c)) =
          rootPoint q Z c := VectorGroup.scalarPoint_coordinate _ _
      rw [e3] at e2
      calc rootPoint q Z (VectorGroup.charValue χ Z t * c) ≫ w.hom.hom
          = rootPoint x Z (VectorGroup.charValue χ Z t * c) := hc _ _
        _ = (t ≫ i.hom.hom) * rootPoint x Z c * (t ≫ i.hom.hom)⁻¹ := e1.symm
        _ = (t ≫ i.hom.hom) * (rootPoint q Z c ≫ w.hom.hom) * (t ≫ i.hom.hom)⁻¹ := by
          rw [hc]
        _ = _ := e2)
    exact ⟨s, by rw [← hq, hs]⟩
  obtain ⟨s, rfl⟩ := key f hf
  obtain ⟨s', rfl⟩ := key g hg
  rw [targetMap_scaleHom_comp_gaEpsilon, targetMap_scaleHom_comp_gaEpsilon] at h
  have hs : s = s' := by
    apply smul_gaEpsilon_injective (R := k)
    apply Lie.targetMapLinear_injective w (CommRingCat.of k)
    rw [LinearMap.map_smul, LinearMap.map_smul]
    exact h
  rw [hs]

/-- The same uniqueness, with the derivatives taken with coefficients in the field `k`. -/
theorem eq_of_isTorusEquivariant' {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} {χ : characterLattice T} {ν : cocharacterLattice T}
    (hν : latticePairing T χ ν = 2) {w : Ga k ⟶ G}
    (hw : (RelativeRoot.subgroup i χ).IsRepresentedBy w)
    (hwe : VectorGroup.IsTorusEquivariant i w χ) {f g : Ga k ⟶ G}
    (hf : VectorGroup.IsTorusEquivariant i f χ) (hg : VectorGroup.IsTorusEquivariant i g χ)
    (h : Lie.targetMapLinear f k (gaEpsilon k) = Lie.targetMapLinear g k (gaEpsilon k)) :
    f = g :=
  eq_of_isTorusEquivariant hν hw hwe hf hg h

end Line

section Conjugate

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local notation "MK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) M

local instance affineBaseChangeLine : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

variable (σ : K ≃ₐ[F] K)

/-- The Galois conjugate of an additive line `f` of the base-changed group: the base change
of `f` along `Spec σ`, followed by the canonical descent isomorphism. -/
local notation "conj[" σ "]" f:max =>
  semilinearDescentHom (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) M
    (Iso.symm (VectorGroup.baseEndomorphismIso (galoisBaseMap F K σ) 1)) f

omit [IsAffineHom M.X.hom] in
/-- The Galois conjugate of an additive line of the base-changed group. -/
def lineConjugate (f : Ga K ⟶ MK) : Ga K ⟶ MK := conj[σ] f

omit [IsAffineHom M.X.hom] in
/-- The underlying morphism of the conjugate line, unfolded. -/
theorem lineConjugate_hom (f : Ga K ⟶ MK) :
    (lineConjugate σ f).hom.hom = (conj[σ] f).hom.hom := rfl

omit [IsAffineHom M.X.hom] in
set_option maxHeartbeats 400000 in
/-- Descending a scalar point of the conjugate line gives the point of the original line
with the same coordinate over the conjugated test scheme. -/
theorem lineConjugate_point (f : Ga K ⟶ MK)
    (U : Over (Spec (CommRingCat.of K))) (z : Γ(U.left, ⊤)) :
    descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) M U
        (VectorGroup.scalarPoint (CommRingCat.of K) U z ≫ (lineConjugate σ f).hom.hom) =
      VectorGroup.scalarPoint (CommRingCat.of K) ((Over.map (galoisBaseMap F K σ)).obj U) z ≫
        f.hom.hom := by
  rw [lineConjugate_hom]
  exact VectorGroup.semilinearDescentHom_scalarPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) M f U z

set_option maxHeartbeats 200000 in
/-- The tangent vector `ε` of the additive line, with coefficients in the base field, as a
scalar point. -/
theorem gaEpsilon_self_val :
    (gaEpsilon (R := K) K).toMul.val =
      VectorGroup.scalarPoint (CommRingCat.of K)
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (DualNumber K))))
        ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).inv
          (TrivSqZeroExt.inr (1 : K))) := by
  rfl

set_option maxHeartbeats 200000 in
/-- If `f'` descends to `f` along `σ` on all scalar points, then the derivative of `f'` at `ε`
is the Galois transport of the derivative of `f`. -/
theorem derivative_of_descent (f f' : Ga K ⟶ MK)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K))) (z : Γ(U.left, ⊤)),
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) M U
          (VectorGroup.scalarPoint (CommRingCat.of K) U z ≫ f'.hom.hom) =
        VectorGroup.scalarPoint (CommRingCat.of K) ((Over.map (galoisBaseMap F K σ)).obj U) z ≫
          f.hom.hom) :
    Lie.targetMapLinear f' K (gaEpsilon K) =
      Lie.baseChangeGaloisEquiv F K M σ (Lie.targetMapLinear f K (gaEpsilon K)) := by
  have h := VectorGroup.affinePoint_of_scalar_descent F K M f σ f' hf
    (DualNumber K) (TrivSqZeroExt.inr (1 : K))
  rw [PolynomialGalois.aeval_epsilon_twisted, Lie.affineMap_comp,
    VectorGroup.affineCoefficientCurve_evaluate] at h
  apply (Lie.kernelBaseChangeLinearEquiv F K M K).injective
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  change Lie.affineBaseChangeEquiv F K M (DualNumber K)
      ((gaEpsilon (R := K) K).toMul.val ≫ f'.hom.hom) =
    Lie.affineMap M
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.toAlgHom)
      (Lie.affineBaseChangeEquiv F K M (DualNumber K)
        ((gaEpsilon (R := K) K).toMul.val ≫ f.hom.hom))
  rw [gaEpsilon_self_val]
  exact h

set_option maxHeartbeats 200000 in
/-- The derivative of the conjugate line is the Galois transport of the derivative. -/
theorem lineConjugate_derivative (f : Ga K ⟶ MK) :
    Lie.targetMapLinear (lineConjugate σ f) K (gaEpsilon K) =
      Lie.baseChangeGaloisEquiv F K M σ (Lie.targetMapLinear f K (gaEpsilon K)) :=
  derivative_of_descent σ f (lineConjugate σ f) (lineConjugate_point σ f)

set_option maxHeartbeats 300000 in
/-- Evaluation at a conjugated scalar on the twisted test algebra is ordinary evaluation
followed by `σ`. -/
theorem aeval_scalar_twisted (t : K) :
    ((MvPolynomial.aeval (fun _ : Fin 1 => (σ t : Lie.GaloisTestAlgebra σ K)) :
      MvPolynomial (Fin 1) K →ₐ[K] Lie.GaloisTestAlgebra σ K).restrictScalars F) =
      (σ.toAlgHom : K →ₐ[F] K).comp ((MvPolynomial.aeval (fun _ : Fin 1 => t) :
        MvPolynomial (Fin 1) K →ₐ[K] K).restrictScalars F) := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro c
    change (MvPolynomial.aeval (fun _ : Fin 1 => (σ t : Lie.GaloisTestAlgebra σ K)) :
        MvPolynomial (Fin 1) K →ₐ[K] Lie.GaloisTestAlgebra σ K) (MvPolynomial.C c) =
      σ ((MvPolynomial.aeval (fun _ : Fin 1 => t) : MvPolynomial (Fin 1) K →ₐ[K] K)
        (MvPolynomial.C c))
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    rfl
  · intro j
    change (MvPolynomial.aeval (fun _ : Fin 1 => (σ t : Lie.GaloisTestAlgebra σ K)) :
        MvPolynomial (Fin 1) K →ₐ[K] Lie.GaloisTestAlgebra σ K) (MvPolynomial.X j) =
      σ ((MvPolynomial.aeval (fun _ : Fin 1 => t) : MvPolynomial (Fin 1) K →ₐ[K] K)
        (MvPolynomial.X j))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]

omit [IsAffineHom M.X.hom] in
set_option maxHeartbeats 200000 in
/-- If `f'` descends to `f` along `σ` on all scalar points, then coefficient transport of the
point of `f` at `t` is the point of `f'` at `σ t`. -/
theorem point_simpleRootPoint_of_descent (f f' : Ga K ⟶ MK)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K))) (z : Γ(U.left, ⊤)),
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) M U
          (VectorGroup.scalarPoint (CommRingCat.of K) U z ≫ f'.hom.hom) =
        VectorGroup.scalarPoint (CommRingCat.of K) ((Over.map (galoisBaseMap F K σ)).obj U) z ≫
          f.hom.hom) (t : K) :
    point σ (simpleRootPoint f t) = simpleRootPoint f' (σ t) := by
  have h := VectorGroup.affinePoint_of_scalar_descent F K M f σ f' hf K (σ t)
  rw [aeval_scalar_twisted, Lie.affineMap_comp,
    VectorGroup.affineCoefficientCurve_evaluate] at h
  apply (Lie.affineBaseChangeEquiv F K M K).injective
  rw [point, MulEquiv.apply_symm_apply, simpleRootPoint, simpleRootPoint,
    VectorGroup.affinePoint_eq_scalarPoint, VectorGroup.affinePoint_eq_scalarPoint]
  exact h.symm

omit [IsAffineHom M.X.hom] in
set_option maxHeartbeats 200000 in
/-- Coefficient transport of a point on a line is the point on the conjugate line at the
transported coordinate. -/
theorem point_simpleRootPoint (f : Ga K ⟶ MK) (t : K) :
    point σ (simpleRootPoint f t) = simpleRootPoint (lineConjugate σ f) (σ t) :=
  point_simpleRootPoint_of_descent σ f (lineConjugate σ f) (lineConjugate_point σ f) t

set_option maxHeartbeats 200000 in
/-- If `f'` descends to `f` along `σ` on all scalar points and `f` is torus-equivariant of
weight `χ`, then `f'` is torus-equivariant of the Galois-transported weight. -/
theorem equivariant_of_descent (P : GaloisPinningData F K M) (f f' : Ga K ⟶ MK)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K))) (z : Γ(U.left, ⊤)),
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) M U
          (VectorGroup.scalarPoint (CommRingCat.of K) U z ≫ f'.hom.hom) =
        VectorGroup.scalarPoint (CommRingCat.of K) ((Over.map (galoisBaseMap F K σ)).obj U) z ≫
          f.hom.hom)
    {χ χ' : characterLattice P.toSplitPinning.torus}
    (hχ : χ' = characterLattice.galoisRepresentation F K P.torus σ χ)
    (he : VectorGroup.IsTorusEquivariant P.toSplitPinning.inclusion f χ) :
    VectorGroup.IsTorusEquivariant P.toSplitPinning.inclusion f' χ' := by
  intro U t z
  refine VectorGroup.torus_equivariant_of_scalar_descent F K M σ f f' hf P.inclusion
    P.toSplitPinning.inclusion (Iso.refl _) (Category.id_comp _).symm χ χ' ?_ he U t z
  change 𝟙 _ ≫ χ' = characterLattice.galoisRepresentation F K P.torus σ (𝟙 _ ≫ χ)
  rw [Category.id_comp, Category.id_comp]
  exact hχ

set_option maxHeartbeats 200000 in
/-- The conjugate of a torus-equivariant line is equivariant for the Galois-transported
character. -/
theorem lineConjugate_equivariant (P : GaloisPinningData F K M) {f : Ga K ⟶ MK}
    {χ χ' : characterLattice P.toSplitPinning.torus}
    (hχ : χ' = characterLattice.galoisRepresentation F K P.torus σ χ)
    (he : VectorGroup.IsTorusEquivariant P.toSplitPinning.inclusion f χ) :
    VectorGroup.IsTorusEquivariant P.toSplitPinning.inclusion (lineConjugate σ f) χ' :=
  equivariant_of_descent σ P f (lineConjugate σ f) (lineConjugate_point σ f) hχ he

omit [IsAffineHom M.X.hom] in
/-- Coefficient transport of points is multiplicative. -/
theorem point_mul (g h : Lie.AffinePoints MK K) :
    point σ (g * h) = point σ g * point σ h := by
  simp only [point, map_mul]

section Simple

variable [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)

/-- The Galois action on characters carries each simple root to the simple root at the
image index. -/
theorem galoisRepresentation_root {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    P.toSplitPinning.rootDatum.root b =
      characterLattice.galoisRepresentation F K P.torus σ
        (P.toSplitPinning.rootDatum.root a) := by
  rw [← hab]
  exact ((P.galoisAction σ).root_weightMap_apply P.toSplitPinning.rootDatum
    P.toSplitPinning.rootDatum a).symm

omit [LocallyOfFiniteType M.X.hom] in
/-- The scaling coefficients of root maps adapted to a pinning are nonzero. -/
theorem coeff_ne_zero {c : P.toSplitPinning.base.support → ℤ}
    (r : KostantRootMaps P.toSplitPinning c) (a : P.toSplitPinning.base.support) :
    (c a : K) ≠ 0 := by
  intro h
  apply P.toSplitPinning.pinning.rootVector_ne_zero a
  rw [← r.tangent a, h, zero_smul]

/-- The pinned vectors are transported along the induced bijection of simple roots. -/
theorem rootVector_transport (hp : PreservesPinning σ P)
    {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    Lie.baseChangeGaloisEquiv F K M σ (P.toSplitPinning.pinning.rootVector a) =
      P.toSplitPinning.pinning.rootVector b :=
  (hp.simple a).trans (congrArg _ (Subtype.ext hab))

set_option maxHeartbeats 400000 in
/-- The Galois conjugate of a positive simple root map is the positive simple root map at
the image simple root. -/
theorem lineConjugate_pos {c : P.toSplitPinning.base.support → ℤ}
    (r : KostantRootMaps P.toSplitPinning c) (hp : PreservesPinning σ P)
    (hc : ∀ a b : P.toSplitPinning.base.support,
      (P.galoisAction σ).indexEquiv a.val = b.val → c a = c b)
    {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    lineConjugate σ (r.pos a) = r.pos b := by
  have hν : latticePairing P.toSplitPinning.torus (P.toSplitPinning.rootDatum.root b)
      (P.toSplitPinning.rootDatum.coroot b) = 2 := by
    rw [← P.toSplitPinning.isRootDatum.1]
    exact P.toSplitPinning.rootDatum.root_coroot_two b
  let w := P.toSplitPinning.linkedRootParametrization b.val
  refine eq_of_isTorusEquivariant' hν w.positive_represents w.positive_equivariant
    (lineConjugate_equivariant σ P (galoisRepresentation_root σ P hab) (r.pos_weight a))
    (r.pos_weight b) ?_
  have hcb := coeff_ne_zero P r b
  rw [← inv_smul_smul₀ hcb (Lie.targetMapLinear (lineConjugate σ (r.pos a)) K (gaEpsilon K)),
    ← inv_smul_smul₀ hcb (Lie.targetMapLinear (r.pos b) K (gaEpsilon K))]
  congr 1
  have ht : Lie.baseChangeGaloisEquiv F K M σ
      ((c a : K) • Lie.targetMapLinear (r.pos a) K (gaEpsilon K)) =
      (c b : K) • Lie.baseChangeGaloisEquiv F K M σ
        (Lie.targetMapLinear (r.pos a) K (gaEpsilon K)) := by
    rw [LinearEquiv.map_smulₛₗ, hc a b hab]
    change σ (c b : K) • _ = _
    rw [map_intCast]
  rw [lineConjugate_derivative, ← ht, r.tangent a, rootVector_transport σ P hp hab]
  exact (r.tangent b).symm

open Langlands.Ngo Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.PinnedOrbit in
/-- Coefficient transport carries the opposite root space of a simple root to the opposite
root space of the image simple root. -/
theorem negative_weight_transport {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) {y : Additive (lieKernel MK K)}
    (hy : y ∈ weightSpace P.toSplitPinning.inclusion (-P.toSplitPinning.rootDatum.root a)) :
    Lie.baseChangeGaloisEquiv F K M σ y ∈
      weightSpace P.toSplitPinning.inclusion (-P.toSplitPinning.rootDatum.root b) := by
  let χ := -P.toSplitPinning.rootDatum.root a
  have hx : y ∈ RelativeRoot.actionWeightSpace
      ((AutomorphicAction.conjugation P.inclusion).baseChange (algebraBaseMap F K)) χ := by
    rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation]
    exact hy
  have ht := RelativeRoot.galois_mem_actionWeightSpace F K
    (AutomorphicAction.conjugation P.inclusion) σ χ hx
  rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation] at ht
  have he : (P.galoisAction σ).weightMap χ = -P.toSplitPinning.rootDatum.root b := by
    unfold χ
    rw [map_neg, ← hab]
    exact congrArg Neg.neg ((P.galoisAction σ).root_weightMap_apply P.toSplitPinning.rootDatum
      P.toSplitPinning.rootDatum a)
  rw [← he]
  exact ht

open Langlands.Ngo Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.PinnedOrbit in
/-- Coefficient transport carries the coroot vector of a simple root to the coroot vector
of the image simple root. -/
theorem corootH_transport [IsAffineHom P.torus.toGrp.X.hom]
    {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    Lie.baseChangeGaloisEquiv F K M σ (corootH P.toSplitPinning a) =
      corootH P.toSplitPinning b := by
  rw [corootH_eq, corootH_eq, KostantGalois.toralVector_tangent]
  apply congrArg (toralVector P.toSplitPinning)
  obtain ⟨e, he, -⟩ := toralTangent K P.toSplitPinning.torus P.toSplitPinning.isSplitTorus
  apply (e K).injective
  apply toralAlgHom_ext K
  intro χ
  obtain ⟨ψ, rfl⟩ := (P.galoisAction σ).weightEquiv.surjective χ
  have hpair : latticePairing P.toSplitPinning.torus ((P.galoisAction σ).weightEquiv ψ)
      (P.toSplitPinning.rootDatum.coroot b) =
        latticePairing P.toSplitPinning.torus ψ (P.toSplitPinning.rootDatum.coroot a) := by
    rw [← hab, ← P.toSplitPinning.isRootDatum.1]
    exact P.pairing_weightEquiv_coroot _ _ _
  rw [he K, (he K _).cocharacter, hpair]
  have ht := KostantGalois.tangent_character σ P.torus
    (cocharacterTangent (P.toSplitPinning.rootDatum.coroot a)) ψ
  rw [characterValue_cocharacterTangent_snd, map_intCast] at ht
  exact ht

open Langlands.Ngo Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.PinnedOrbit in
set_option maxHeartbeats 400000 in
/-- The Galois conjugate of a negative simple root map is the negative simple root map at
the image simple root. -/
theorem lineConjugate_neg [IsAffineHom P.torus.toGrp.X.hom]
    {c : P.toSplitPinning.base.support → ℤ}
    (r : KostantRootMaps P.toSplitPinning c) (hp : PreservesPinning σ P)
    (hw : IsUnit (Nat.card P.toSplitPinning.rootDatum.weylGroup : K))
    (hc : ∀ a b : P.toSplitPinning.base.support,
      (P.galoisAction σ).indexEquiv a.val = b.val → c a = c b)
    {a b : P.toSplitPinning.base.support}
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    lineConjugate σ (r.neg a) = r.neg b := by
  have hν : latticePairing P.toSplitPinning.torus (-P.toSplitPinning.rootDatum.root b)
      (-P.toSplitPinning.rootDatum.coroot b) = 2 := by
    rw [LinearMap.map_neg₂, map_neg, neg_neg, ← P.toSplitPinning.isRootDatum.1]
    exact P.toSplitPinning.rootDatum.root_coroot_two b
  have hχ : -P.toSplitPinning.rootDatum.root b =
      characterLattice.galoisRepresentation F K P.torus σ
        (-P.toSplitPinning.rootDatum.root a) := by
    rw [map_neg, galoisRepresentation_root σ P hab]
  let w := P.toSplitPinning.linkedRootParametrization b.val
  refine eq_of_isTorusEquivariant' hν w.negative_represents w.negative_equivariant
    (lineConjugate_equivariant σ P hχ (r.neg_weight a)) (r.neg_weight b) ?_
  have hcu : ∀ a, IsUnit (c a : K) := fun a => isUnit_iff_ne_zero.mpr (coeff_ne_zero P r a)
  rw [lineConjugate_derivative]
  refine RationalPinned.negative_unique r hw hcu b
    (negative_weight_transport σ P hab (LinkedRoots.tangent_mem (r.neg_weight a))) ?_
  have ht : Lie.baseChangeGaloisEquiv F K M σ ((c a : K) • corootH P.toSplitPinning a) =
      (c b : K) • corootH P.toSplitPinning b := by
    rw [LinearEquiv.map_smulₛₗ, hc a b hab]
    change σ (c b : K) • _ = _
    rw [map_intCast, corootH_transport σ P hab]
  rw [← rootVector_transport σ P hp hab]
  exact (Lie.baseChangeGaloisEquiv_lie F K σ M _ _).symm.trans
    ((congrArg (Lie.baseChangeGaloisEquiv F K M σ) (RationalPinned.negative_bracket r a)).trans ht)

end Simple

end Conjugate

section Lift

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local notation "MK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) M

local instance affineBaseChangeLift : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 400000 in
/-- Coefficient transport by a pinning-preserving Galois automorphism carries the pinned
simple lift of a simple root to the pinned simple lift of the image simple root, for
coefficients constant along the induced bijection of simple roots. -/
theorem point_simpleLift [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom] {c : P.toSplitPinning.base.support → ℤ}
    (r : KostantRootMaps P.toSplitPinning c) (σ : K ≃ₐ[F] K) (hp : PreservesPinning σ P)
    (hw : IsUnit (Nat.card P.toSplitPinning.rootDatum.weylGroup : K))
    (hc : ∀ a b : P.toSplitPinning.base.support,
      (P.galoisAction σ).indexEquiv a.val = b.val → c a = c b)
    (a b : P.toSplitPinning.base.support)
    (hab : (P.galoisAction σ).indexEquiv a.val = b.val) :
    point σ (r.simpleLift a) = r.simpleLift b := by
  rw [KostantRootMaps.simpleLift, KostantRootMaps.simpleLift, point_mul, point_mul,
    point_simpleRootPoint, point_simpleRootPoint,
    lineConjugate_pos σ P r hp hc hab, lineConjugate_neg σ P r hp hw hc hab,
    map_one, map_neg, map_one]

end Lift

end Langlands.Endoscopy.Weighted.KostantGalois

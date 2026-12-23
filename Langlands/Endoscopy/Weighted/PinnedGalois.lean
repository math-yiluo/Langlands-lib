import Langlands.Endoscopy.Weighted.PinnedRatio
import Langlands.Endoscopy.Weighted.RationalPinned
import Langlands.GroupScheme.Rational.CorootRationalGaloisTransport
import Langlands.GroupScheme.Rational.GaloisPinningCorootAction

/-! # Descent of the relative transporter between pinned cells -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.PinnedTransition
open GeometricLie
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local notation "MK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) M

local instance affineBaseChange : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

variable (P : GaloisPinningData F K M) (σ : K ≃ₐ[F] K)
local notation "p" => GaloisPinningData.toSplitPinning P
local notation "B" => Lie.affineBaseChangeEquiv F K M K

private theorem coroot_coeff (i : P.rootIndex) (t : Kˣ) :
    B (cartanCoroot p i t ≫ (p).inclusion.hom.hom) =
      baseChangeCoeffEquiv F K M ((p).corootRationalPoint i t) := by
  have e (x : rationalPoints MK) :
      B (rationalCoeffEquiv K MK x) = baseChangeCoeffEquiv F K M x := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [← e]
  apply congrArg
  apply Over.OverMorphism.ext
  rw [rationalCoeffEquiv_left, SplitPinning.corootRationalPoint, cartanCoroot,
    SplitPinning.corootHom_hom_hom]
  simp only [Over.comp_left, Category.assoc]
  have hu : (Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)).symm t =
      rationalCoeffEquiv K (Gm (Spec (CommRingCat.of K))).toGrp
        ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm t) := by
    apply (Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)).injective
    rw [MulEquiv.apply_symm_apply, GaloisPoint.gm_units_rationalCoeffEquiv, MulEquiv.apply_symm_apply]
  have hu' := congrArg Over.Hom.left hu
  rw [rationalCoeffEquiv_left] at hu'
  exact congrArg (fun f => f ≫ (CommGroupScheme.groupHom ((p).rootDatum.coroot i)).hom.hom.left ≫
    (p).inclusion.hom.hom.left) hu'

variable [LocallyOfFiniteType M.X.hom]

theorem coroot_galois (i : P.rootIndex) (t : Kˣ) :
    σ • B (cartanCoroot p i t ≫ (p).inclusion.hom.hom) =
      B (cartanCoroot p ((P.galoisAction σ).indexEquiv i) (Units.map σ.toMonoidHom t) ≫
        (p).inclusion.hom.hom) := by
  have e := cocharacterLattice.rationalValue_galoisRepresentation F K P.torus P.inclusion σ
    ((p).rootDatum.coroot i) t
  erw [← P.galoisAction_coroot σ i] at e
  rw [coroot_coeff, coroot_coeff]
  exact (baseChangeCoeffEquiv_rationalConjugate F K M σ _).symm.trans
    (congrArg (baseChangeCoeffEquiv F K M) e)

private theorem product_galois (s : Finset P.rootIndex) (t : P.rootIndex → Kˣ) :
    σ • B ((∏ i ∈ s, cartanCoroot p i (t i)) ≫ (p).inclusion.hom.hom) =
      B ((∏ i ∈ s, cartanCoroot p ((P.galoisAction σ).indexEquiv i)
        (Units.map σ.toMonoidHom (t i))) ≫ (p).inclusion.hom.hom) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, MonObj.one_comp, map_one, smul_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, MonObj.mul_comp, MonObj.mul_comp, map_mul,
      smul_mul', coroot_galois, ih, map_mul]

theorem ratio_galois (hp : P.galoisAction σ ∈ (p).basedRootDatumAut)
    {t t' : P.rootIndex → Kˣ}
    (ht : ∀ i, σ (t i : K) = (t' ((P.galoisAction σ).indexEquiv i) : K)) :
    σ • B (ratio p t) = B (ratio p t') := by
  erw [ratio, product_galois P σ (positive p) t, ratio]
  have e : ∏ i ∈ positive p, cartanCoroot p ((P.galoisAction σ).indexEquiv i)
      (Units.map σ.toMonoidHom (t i)) = ∏ i ∈ positive p, cartanCoroot p i (t' i) := by
    refine Finset.prod_equiv (P.galoisAction σ).indexEquiv ?_ ?_
    · intro i
      rw [mem_positive, mem_positive]
      exact (LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
        (p).base (P.galoisAction σ) hp i).symm
    · intro i _
      exact congrArg _ (Units.ext (ht i))
  erw [e]

variable {P} {z y : RegularCartan P.toSplitPinning}
    (A : KostantChart (K ≃ₐ[F] K) (Points K M) (Additive (lieKernel M K)) z)
    (E : KostantChart (K ≃ₐ[F] K) (Points K M) (Additive (lieKernel M K)) y)

omit [LocallyOfFiniteType M.X.hom] in
private theorem normalized_galois {X : GeometricLie.Fixed K M} {C : Lie.AffinePoints
    ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K}
    (h : IsNormalizedKostantLift p z.vector (A.lie X.val) C) :
    IsNormalizedKostantLift p (A.lie (σ • A.lie.symm z.vector)) (A.lie X.val)
      (A.group (σ • A.group.symm C)) := by
  have he : A.group.symm C • A.lie.symm z.vector = X.val := by
    apply A.lie.injective
    rw [A.act, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply, h.1]
  refine ⟨?_, ?_⟩
  · rw [← A.act, ← smul_distrib_smul, he, X.property σ]
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.2
    refine ⟨_, A.plus σ (A.group.symm u) (by simpa using hu),
      _, A.minus σ (A.group.symm v) (by simpa using hv), ?_⟩
    rw [map_mul, smul_mul', map_mul]

/-- The two Cartan sources undergo a common Weyl change in their charts,
and the chosen square roots transform with that same change of indices. -/
def CommonAction (t : P.rootIndex → Kˣ) : Prop :=
  ∀ σ : K ≃ₐ[F] K, ∃ (w : (p).rootDatum.weylGroup) (z' y' : RegularCartan p),
    A.lie (σ • A.lie.symm z.vector) = z'.vector ∧
    E.lie (σ • E.lie.symm y.vector) = y'.vector ∧
    z'.x = z.x.comp (toralAction K (p).rootDatum w) ∧
    y'.x = y.x.comp (toralAction K (p).rootDatum w) ∧
    ∀ i, σ (t i : K) = (t (w.val.indexEquiv ((P.galoisAction σ).indexEquiv i)) : K)

variable {c : P.base.support → ℤ} (r : KostantRootMaps P.toSplitPinning c)

/-- The two fixed targets admit transport from the two toral vectors by
one geometric element up to a Galois-fixed left factor. -/
theorem common_transport (hp : ∀ σ, P.galoisAction σ ∈ (p).basedRootDatumAut)
    (hw : IsUnit (Nat.card (p).rootDatum.weylGroup : K))
    (hc : ∀ i, IsUnit (c i : K)) {t : P.rootIndex → Kˣ}
    (h : SquareRatio z y t) (ha : CommonAction A E t)
    (hA : A.group = (B).symm) (hE : E.group = (B).symm)
    {X Y : GeometricLie.Fixed K M} (hx : A.cell r X.val) (hy : E.cell r Y.val) :
    ∃ g m : Points K M, (∀ σ : K ≃ₐ[F] K, σ • m = m) ∧
      g • A.lie.symm z.vector = X.val ∧ (m * g) • E.lie.symm y.vector = Y.val := by
  obtain ⟨C, hC⟩ := exists_cellLift r (z := z) hx
  obtain ⟨D, hD⟩ := exists_cellLift r (z := y) hy
  refine ⟨B C, B (D * ratio p t * C⁻¹), ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨w, z', y', hz, hy', ez, ey, ht⟩ := ha τ
    have u := normalized_galois τ A (X := X) hC.normalized
    have v := normalized_galois τ E (X := Y) hD.normalized
    rw [hz, hA, MulEquiv.symm_symm] at u
    rw [hy', hE, MulEquiv.symm_symm] at v
    have eq := ratio_invariant r hw hc h hC hD w ez ey u v
    have hq := ratio_galois P τ (hp τ) (t := t) (t' := t ∘ w.val.indexEquiv) ht
    rw [map_mul, map_mul, map_inv, smul_mul', smul_mul', smul_inv', hq]
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg B eq
  · apply A.lie.injective
    rw [A.act, hA, MulEquiv.symm_apply_apply, Equiv.apply_symm_apply, hC.normalized.1]
  · apply E.lie.injective
    rw [← map_mul, inv_mul_cancel_right, E.act, hE, MulEquiv.symm_apply_apply,
      Equiv.apply_symm_apply, map_mul, Module.End.mul_apply]
    have he : adjoint MK K (ratio p t) y.vector = y.vector := toralVector_fixed p y.ξ _
    rw [he, hD.normalized.1]

end Langlands.Endoscopy.Weighted.PinnedTransition

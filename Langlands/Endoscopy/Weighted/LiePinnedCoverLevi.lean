import Langlands.Endoscopy.Weighted.LiePinnedAction
import Langlands.Endoscopy.Weighted.LiePinnedCoordinates
import Langlands.GroupScheme.Reductive.AdjointRootSpan
import Langlands.GroupScheme.Reductive.GeometricAdjoint
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.LinearAlgebra.RootDatumIsogenyRigidity

/-! # The ambient lattice of a pinned Levi in a cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard ConnectedCentreDatum LieTorusTwist
open Langlands.LinearAlgebra.RootDatumIsogeny
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]

/-- The simple roots of the covering Levi inside the adjoint ambient group.
    For a source with a central torus we require injectivity on geometric
    cocharacters. The selected subset of ambient roots is Galois stable. -/
structure LiePinnedCoverLevi (M N : DiagramPinned F K) where
  adjoint : IsAdjoint N.group
  torus : M.pin.torus ⟶ N.pin.torus
  source : IsSemisimple M.group ∨ Function.Injective (fun y : M.datum.Y =>
    y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map torus)
  simple : M.datum.base.support ↪ N.datum.base.support
  restrict : ∀ i, (CommGroupScheme.baseChange (algebraBaseMap F K)).map torus ≫
    N.datum.datum.root (simple i) = M.datum.datum.root i
  stable : ∀ (τ : K ≃ₐ[F] K) i, ∃ k,
    characterLattice.galoisRepresentation F K N.pin.torus τ (N.datum.datum.root (simple i)) =
      N.datum.datum.root (simple k)

namespace LiePinnedCoverLevi

variable {M N : DiagramPinned F K} (P : LiePinnedCoverLevi M N)

/-- Include the simple root coordinates in the whole character group. -/
def inclusion : Q M.datum →ₗ[ℤ] N.datum.X :=
  (Q N.datum).subtype.comp (lieLeviRoots M.datum N.datum P.simple)

theorem inclusion_simple (i : M.datum.base.support) :
    P.inclusion (M.datum.base.toWeightBasisInt i) = N.datum.datum.root (P.simple i) := by
  rw [inclusion, LinearMap.comp_apply, lieLeviRoots, Module.Basis.constr_basis]
  exact N.datum.base.coe_toWeightBasisInt_apply (P.simple i)

include P in
theorem rootSpan_eq_top : Q N.datum = ⊤ :=
  (P.adjoint.baseChange_fieldExtension (K := K)).rootSpan_eq_top N.pin.isSplitTorus
    N.pin.isMaximalTorus N.pin.rootDatum N.pin.isRootDatum N.pin.isReduced

/-- Restrict a character in the adjoint ambient group by setting the
    complementary simple root coordinates to zero. -/
def projection : N.datum.X →ₗ[ℤ] Q M.datum :=
  (lieLeviProjection M.datum N.datum P.simple).comp
    (LinearMap.id.codRestrict (Q N.datum) (by rw [P.rootSpan_eq_top]; intro; trivial))

theorem projection_inclusion (q : Q M.datum) : P.projection (P.inclusion q) = q :=
  lieLeviProjection_roots M.datum N.datum P.simple q

variable [IsGalois F K] {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj N.pin.torus).toGrp)
  (hu : ∀ (τ : K ≃ₐ[F] K) χ, characterLattice.galoisRepresentation F K M.pin.torus τ χ =
    (U.pin (galoisMap F L K τ)).weightMap χ)

omit [IsGalois F K] in
include hu in
theorem pin_simple (τ : K ≃ₐ[F] K) (i k : M.datum.base.support)
    (hk : characterLattice.galoisRepresentation F K N.pin.torus τ
      (N.datum.datum.root (P.simple i)) = N.datum.datum.root (P.simple k)) :
    U.pinRoots (galoisMap F L K τ) (M.datum.base.toWeightBasisInt i) =
      M.datum.base.toWeightBasisInt k := by
  apply Subtype.ext
  rw [U.pinRoots_val, M.datum.base.coe_toWeightBasisInt_apply,
    M.datum.base.coe_toWeightBasisInt_apply]
  refine (hu τ (M.datum.datum.root i)).symm.trans ?_
  have h := characterLattice.galoisRepresentation_naturality F K P.torus τ
    (N.datum.datum.root (P.simple i))
  rw [P.restrict i, hk, P.restrict k] at h
  exact h

include hu in
theorem inclusion_equivariant (σ : L ≃ₐ[F] L) (q : Q M.datum) :
    (N.twist hL).weights σ (P.inclusion q) = P.inclusion (U.pinRoots σ q) := by
  obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
  have h : ((N.twist hL).weights (galoisMap F L K τ)).comp P.inclusion =
      P.inclusion.comp (U.pinRoots (galoisMap F L K τ)) := by
    apply M.datum.base.toWeightBasisInt.ext
    intro i
    obtain ⟨k, hk⟩ := P.stable τ i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, P.pin_simple hu τ i k hk,
      P.inclusion_simple, P.inclusion_simple, ← N.twist_weights]
    exact hk
  exact DFunLike.congr_fun h q

/-- Ambient characters with their actual action and lifts of adjoint
    cocharacters of the Levi. -/
def ambientRoots : LieAmbientRoots U N.datum.X where
  action := (N.twist hL).weights
  incl := P.inclusion
  equivariant := P.inclusion_equivariant hL hu
  lift b := by
    refine ⟨P.projection.dualMap b, ?_⟩
    exact LinearMap.ext fun q => congrArg b (P.projection_inclusion q)

omit [IsGalois F K] in
theorem finite_quotient (hM : IsSemisimple M.group) : Finite (M.datum.X ⧸ Q M.datum) :=
  (splitSemisimpleRootDatum K _ M.pin.isConnectedReductive _ M.pin.isSplitTorus _
    M.pin.isMaximalTorus _ M.pin.rootDatum M.pin.isRootDatum).1.mp
    (isSemisimpleFieldExtension F K M.group hM)

include P hu in
private theorem pin_eq_one_of_semisimple (hM : IsSemisimple M.group)
    (σ : L ≃ₐ[F] L) (h : ∀ m, (N.twist hL).weights σ m = m) :
    U.pin σ = 1 := by
  have := finite_quotient (M := M) hM
  have he : (U.pin σ).weightMap = LinearMap.id := by
    apply linearMap_eq_of_eqOn_finite_quotient
      (fun hn _ _ hxy => nsmul_injective_of_isPerfPair M.datum.datum.toLinearMap hn hxy)
      (Q M.datum)
    intro x hx
    let q : Q M.datum := ⟨x, hx⟩
    have e := P.inclusion_equivariant hL hu σ q
    rw [h] at e
    have ep := congrArg P.projection e
    rw [P.projection_inclusion, P.projection_inclusion] at ep
    exact (U.pinRoots_val σ q).symm.trans (congrArg Subtype.val ep.symm)
  apply RootPairing.Equiv.weightHom_injective M.datum.datum
  exact LinearEquiv.ext (fun x => DFunLike.congr_fun he x)

include P hu in
theorem pin_eq_one (σ : L ≃ₐ[F] L) (h : ∀ m, (N.twist hL).weights σ m = m) :
    U.pin σ = 1 := by
  rcases P.source with hM | hinj
  · exact P.pin_eq_one_of_semisimple hL hu hM σ h
  obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
  have hN : N.pin.galoisAction τ = 1 := by
    apply RootPairing.Equiv.weightHom_injective N.pin.rootDatum
    exact LinearEquiv.ext fun x => (N.twist_weights hL τ x).trans (h x)
  have hM : M.pin.galoisAction τ = 1 := by
    apply RootPairing.Equiv.coweightHom_injective M.pin.rootDatum
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    change cocharacterLattice.galoisRepresentation F K M.pin.torus τ⁻¹ y = y
    apply hinj
    refine (cocharacterLattice.galoisRepresentation_postcompose F K P.torus τ⁻¹ y).symm.trans ?_
    exact DFunLike.congr_fun (congrArg (fun a => a.coweightEquiv) hN) _
  apply RootPairing.Equiv.weightHom_injective M.datum.datum
  apply LinearEquiv.ext
  intro x
  exact (hu τ x).symm.trans (DFunLike.congr_fun (congrArg (fun a => a.weightEquiv) hM) x)

end LiePinnedCoverLevi
end Langlands.Endoscopy.Weighted

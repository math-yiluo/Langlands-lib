import Langlands.Endoscopy.Weighted.RationalKostant
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.Rational.GeometricBorelOppositeCocharacter
import Langlands.GroupScheme.Descent.QuasiSplitDatum

/-! # Rational cocharacters and the pinning defined by a regular direction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom]

local instance affineBaseChangeDirections {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F E)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

section Direction
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {Q : GaloisPinningData F (SeparableClosure F) M} [IsAffineHom Q.torus.toGrp.X.hom]
    {A : LeviCoordinates Q.toSplitPinning D Set.univ}
local notation "K" => SeparableClosure F

/-- Descend a functional via the action on characters, before choosing a pinning. -/
theorem exists_direction_of_weight {U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom U.toGrp.X.hom]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp)
    (w : D.X ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
    (ha : ∀ (σ : K ≃ₐ[F] K) (x : D.X),
      characterLattice.galoisRepresentation F K U σ (w x) = w ((ρ (π.proj σ)).weightEquiv x))
    (z : D.X →ₗ[ℤ] ℤ) (hz : ∀ g x, z ((ρ g).weightEquiv x) = z x) :
    ∃ ν : cocharacterLattice U, ∀ x : D.X,
      latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) (w x)
        (cocharacterLattice.baseChange (algebraBaseMap F K) U ν) = z x := by
  let T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U
  have := hs.isPerfPair_latticePairing
  let e := (latticePairing T).flip.toPerfPair
  let y : cocharacterLattice T := e.symm (w.symm.dualMap z)
  have hy (x : D.X) : latticePairing T (w x) y = z x := by
    have he : e y = w.symm.dualMap z := e.apply_symm_apply _
    have hx := LinearMap.congr_fun he (w x)
    change latticePairing T (w x) y = z (w.symm (w x)) at hx
    rwa [w.symm_apply_apply] at hx
  have hfix : y ∈ (cocharacterLattice.galoisRepresentation F K U).invariants := by
    intro σ
    apply e.injective
    apply LinearMap.ext
    intro χ
    obtain ⟨x, rfl⟩ := w.surjective χ
    change latticePairing T (w x)
      (cocharacterLattice.galoisRepresentation F K U σ y) = latticePairing T (w x) y
    rw [latticePairing_galoisRepresentation_right]
    rw [ha, hy, hy, hz]
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices F K U).2.2 ⟨y, hfix⟩
  have heq : cocharacterLattice.baseChange (algebraBaseMap F K) U ν = y :=
    congrArg Subtype.val hν
  exact ⟨ν, by rw [heq]; exact hy⟩

/-- Dualize an invariant integral functional and descend the resulting cocharacter
through the splitting field, keeping its exact evaluations on roots. -/
theorem exists_direction (h : RationalKostant.Compatible π ρ Q A)
    (z : D.X →ₗ[ℤ] ℤ) (hz : ∀ g x, z ((ρ g).weightEquiv x) = z x) :
    ∃ ν : cocharacterLattice Q.torus, ∀ a : Q.rootIndex,
      Q.rootDatum.root' a (cocharacterLattice.baseChange (algebraBaseMap F K) Q.torus ν) =
        z (D.datum.root (A.index a).val) := by
  obtain ⟨ν, hν⟩ := exists_direction_of_weight (π := π) (ρ := ρ) Q.isSplitTorus A.weight
    h.action z hz
  refine ⟨ν, fun a => ?_⟩
  change Q.rootDatum.toLinearMap (Q.rootDatum.root a) _ = _
  rw [Q.isRootDatum.1]
  change latticePairing _ (Q.toSplitPinning.rootDatum.root a) _ = _
  rw [← A.root]
  exact hν _

end Direction

section Regular
variable {E : Type u} [Field E] [Algebra F E]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ M)
    {J : Type u} [Finite J]
    {P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))}
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E)).map t) P)
    [P.IsReduced]
    (ν : cocharacterLattice T)
    (hν : ∀ a, P.root' a (cocharacterLattice.baseChange (algebraBaseMap F E) T ν) ≠ 0)
    (hM : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F E)).obj M))
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (ht : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E)).map t))

/-- Use the chamber of the given rational cocharacter for the pinning on the given torus. -/
def regularPinning : GaloisPinningData F E M :=
  let d := GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType
    t hP ν hν hM hT ht
  { torus := T
    inclusion := t
    isConnectedReductive := hM
    isSplitTorus := hT
    isMaximalTorus := ht
    rootIndex := J
    rootDatum := P
    isRootDatum := hP
    isReduced := inferInstance
    base := d.pinning.base
    pinning := d.pinning.pinning }

/-- The action on the base and vectors is the ordinary Galois action. -/
theorem preserves_regularPinning (σ : E ≃ₐ[F] E) :
    KostantGalois.PreservesPinning σ (regularPinning t hP ν hν hM hT ht) := by
  have hb : (regularPinning t hP ν hν hM hT ht).galoisAction σ ∈
      (regularPinning t hP ν hν hM hT ht).toSplitPinning.basedRootDatumAut := by
    intro a
    exact (RootPairing.Base.mem_support_equiv_iff_of_isPos P
      (IsRootDatumOf.regularCocharacterBase F E (P := P)
        (cocharacterLattice.baseChange (algebraBaseMap F E) T ν) hν)
      (IsRootDatumOf.galoisRootIndexEquiv F E t hP σ)
      (characterLattice.galoisEquiv F E T σ)
      (IsRootDatumOf.galoisRootIndexEquiv_root F E t hP σ)
      (IsRootDatumOf.galoisRootIndexEquiv_regularCocharacterBase_isPos F E t hP _ hν
        (fun τ => cocharacterLattice.galoisRepresentation_baseChange F E T τ ν) σ) a).symm
  refine ⟨hb, fun a => ?_⟩
  exact (GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType
    t hP ν hν hM hT ht).rootVectors_compatible σ a

omit [LocallyOfFiniteType M.X.hom] [Finite J] [P.IsReduced] in
include hP hν hM hT ht in
/-- The parabolic of this cocharacter becomes a Borel over the splitting field. -/
theorem quasiSplit_of_direction [IsAffine M.X.left] [Algebra.IsAlgebraic F E] (h : IsConnectedReductive M) :
    IsQuasiSplit M := by
  let i := CommGroupScheme.groupHom ν ≫ t
  let b := algebraBaseMap F E
  have hc := Dynamic.Affine.isClosedSubgroup_parabolicHom i
  refine ⟨h, _, Dynamic.Affine.parabolicHom i, ?_⟩
  refine IsGeometricBorelSubgroup.of_baseChange_of_algebraicExtension (K := E) ?_ hc
  have hrep := (Dynamic.Affine.isRepresentedBy_parabolicHom i).baseChange b
  unfold i at hrep
  rw [← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hrep
  refine isGeometricBorel_of_regular_of_isSplitTorus hM hT ht _ ?_ (hc.baseChange b) hrep
  intro α hα
  rw [← hP.2.1] at hα
  obtain ⟨a, rfl⟩ := hα
  rw [← hP.1]
  exact hν a

end Regular
end Langlands.Endoscopy.Weighted.LocalModel

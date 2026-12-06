import Langlands.GroupScheme.Rational.SplitChevalleySystem
import Langlands.GroupScheme.Rational.A2OrbitPieces
import Langlands.GroupScheme.Rational.SteinbergFactorGaloisTransport
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.LinearAlgebra.RootDatumOrbitPairs

/-! # Galois action on the signs of Chevalley root coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

open GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable (P : GaloisCompatiblePinningData k K G)

local notation "T_K" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) P.torus
local notation "j_K" =>
  CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) P.inclusion

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono

private theorem baseChange_inclusion_eq_comp : j_K =
    CommGroupScheme.groupHom P.torusIso.inv ≫ P.pinning.inclusion := by
  rw [P.inclusion_eq]
  change _ = CommGroupScheme.groupHom (P.torusIso.inv ≫ P.torusIso.hom) ≫ _
  rw [P.torusIso.inv_hom_id]
  exact (Category.id_comp _).symm

private def torusGroupComparison : (T_K).toGrp ≅ P.pinning.torus.toGrp where
  hom := CommGroupScheme.groupHom P.torusIso.inv
  inv := CommGroupScheme.groupHom P.torusIso.hom
  hom_inv_id := congrArg Additive.toMul P.torusIso.inv_hom_id
  inv_hom_id := congrArg Additive.toMul P.torusIso.hom_inv_id

private theorem baseChange_inclusion_isClosed : IsClosedSubgroup j_K := by
  rw [P.baseChange_inclusion_eq_comp]
  exact P.pinning.isMaximalTorus.2.1.iso_comp P.torusGroupComparison

private local instance : Mono (j_K).hom.hom.left := by
  have : IsClosedImmersion (j_K).hom.hom.left := P.baseChange_inclusion_isClosed
  infer_instance

private theorem normalizerTransport_square :
    P.pinning.inclusion ≫ (Iso.refl G_K).hom = CommGroupScheme.groupHom P.torusIso.hom ≫ j_K := by
  rw [Iso.refl_hom, Category.comp_id, P.inclusion_eq]

private def normalizerTransport :
    normalizerPoints P.pinning.inclusion ≃* normalizerPoints (T := T_K) j_K :=
  normalizerPointsTransportEquiv P.torusIso (Iso.refl G_K) P.normalizerTransport_square

private theorem normalizerTransport_coe (n : normalizerPoints P.pinning.inclusion) :
    (P.normalizerTransport n : rationalPoints G_K) = (n : rationalPoints G_K) := by
  change (n : rationalPoints G_K) ≫ (Iso.refl G_K).hom.hom.hom = _
  rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

/-- Coefficient conjugation on the normalizer of the pinning torus. -/
def pinningNormalizerGaloisAut (σ : K ≃ₐ[k] K) : MulAut (normalizerPoints P.pinning.inclusion) :=
  P.normalizerTransport.trans
    ((normalizerGaloisAction k K P.inclusion σ).trans P.normalizerTransport.symm)

private theorem normalizerTransport_galois (σ : K ≃ₐ[k] K) (n : normalizerPoints P.pinning.inclusion) :
    P.normalizerTransport (P.pinningNormalizerGaloisAut σ n) =
      normalizerGaloisAction k K P.inclusion σ (P.normalizerTransport n) := by
  change P.normalizerTransport (P.normalizerTransport.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem pinningNormalizerGaloisAut_coe (σ : K ≃ₐ[k] K) (n : normalizerPoints P.pinning.inclusion) :
    (P.pinningNormalizerGaloisAut σ n : rationalPoints G_K) =
      rationalConjugate k K G σ (n : rationalPoints G_K) := by
  calc
    _ = (P.normalizerTransport (P.pinningNormalizerGaloisAut σ n) : rationalPoints G_K) :=
      (P.normalizerTransport_coe _).symm
    _ = _ := by
      rw [P.normalizerTransport_galois, normalizerGaloisAction_coe, P.normalizerTransport_coe]

theorem isGaloisImage_iff (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex) :
    P.IsGaloisImage σ α β ↔ P.rootIndexAction σ α = β := by
  change P.transportedRootDatum.root β =
    characterLattice.galoisRepresentation k K P.torus σ (P.transportedRootDatum.root α) ↔ _
  rw [← P.transportedRoot_rootIndexAction]
  exact ⟨fun h => P.transportedRootDatum.root.injective h.symm, fun h => h ▸ rfl⟩

/-- The action on characters after identifying the pinned torus with the descended torus
over the splitting field. -/
def pinningCharacterGalois (σ : K ≃ₐ[k] K) :
    characterLattice P.pinning.torus →ₗ[ℤ] characterLattice P.pinning.torus :=
  let e := (characterLattice.congr P.torusIso).toIntLinearEquiv
  e.symm.toLinearMap.comp ((characterLattice.galoisRepresentation k K P.torus σ).comp
    e.toLinearMap)

theorem pinningCharacterGalois_root (σ : K ≃ₐ[k] K) (α : P.pinning.rootIndex) :
    P.pinningCharacterGalois σ (P.pinning.rootDatum.root α) =
      P.pinning.rootDatum.root (P.rootIndexAction σ α) := by
  apply (characterLattice.congr P.torusIso).injective
  rw [← P.transportedRootDatum_root, P.transportedRoot_rootIndexAction,
    P.transportedRootDatum_root]
  exact (characterLattice.congr P.torusIso).apply_symm_apply _

theorem rootIndexAction_pairing (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex) :
    P.pinning.rootDatum.pairing (P.rootIndexAction σ α) (P.rootIndexAction σ β) =
      P.pinning.rootDatum.pairing α β := by
  have hsplit : IsSplitTorus (T_K).toGrp :=
    IsSplitTorus.of_iso P.torusGroupComparison P.pinning.isSplitTorus
  have := P.pinning.isConnectedReductive.smooth
  have : Finite (weylImage (T := T_K) j_K) :=
    splitTorusWeylImageFinite K _ _ hsplit _ P.baseChange_inclusion_isClosed
  have h := (IsRootDatumOf.galoisRootDatumAction k K P.inclusion
    P.transportedRootDatum_isRootDatum σ).toHom.pairing (i := α) (j := β)
  change P.transportedRootDatum.pairing (P.rootIndexAction σ α) (P.rootIndexAction σ β) =
    P.transportedRootDatum.pairing α β at h
  simpa only [← RootPairing.root_coroot_eq_pairing, transportedRootDatum,
    torusTransportRootDatum_root, torusTransportRootDatum_coroot,
    torusTransportRootDatum_pairing] using h

theorem action_isPairingCompatible :
    LinearAlgebra.RootDatumOrbitPairs.IsPairingCompatible P.pinning.base P.action :=
  fun σ => ⟨P.rootIndexAction σ, P.rootIndexAction_pairing σ,
    fun a => (P.rootIndexAction_simple σ a).symm⟩

private local instance : InvolutiveNeg P.pinning.rootIndex := P.pinning.rootDatum.indexNeg

theorem rootIndexAction_neg (σ : K ≃ₐ[k] K) (α : P.pinning.rootIndex) :
    P.rootIndexAction σ (-α) = -(P.rootIndexAction σ α) := by
  apply P.pinning.rootDatum.root.injective
  rw [← P.pinningCharacterGalois_root]
  change P.pinningCharacterGalois σ
    (P.pinning.rootDatum.root (P.pinning.rootDatum.reflectionPerm α α)) =
    P.pinning.rootDatum.root
      (P.pinning.rootDatum.reflectionPerm (P.rootIndexAction σ α) (P.rootIndexAction σ α))
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg,
    P.pinningCharacterGalois_root]

private theorem transportedRoot_normalizerRootPerm (n : normalizerPoints P.pinning.inclusion)
    (α : P.pinning.rootIndex) :
    P.transportedRootDatum.root (P.pinning.normalizerRootPerm n α) =
      weylAction (T := T_K) j_K (P.normalizerTransport n) (P.transportedRootDatum.root α) := by
  rw [P.transportedRootDatum_root, P.transportedRootDatum_root, SplitPinning.root_normalizerRootPerm]
  exact (weylAction_transport P.torusIso (Iso.refl G_K) P.normalizerTransport_square n _).symm

/-- The permutation induced by a coefficient-conjugated normalizer point acts on
the coefficient-conjugated roots. -/
theorem normalizerRootPerm_galois (σ : K ≃ₐ[k] K)
    (n : normalizerPoints P.pinning.inclusion) (α : P.pinning.rootIndex) :
    P.pinning.normalizerRootPerm (P.pinningNormalizerGaloisAut σ n) (P.rootIndexAction σ α) =
      P.rootIndexAction σ (P.pinning.normalizerRootPerm n α) := by
  apply P.transportedRootDatum.root.injective
  rw [P.transportedRoot_normalizerRootPerm, P.transportedRoot_rootIndexAction,
    P.normalizerTransport_galois, weylAction_normalizerGaloisAction,
    ← P.transportedRoot_normalizerRootPerm, ← P.transportedRoot_rootIndexAction]

theorem rationalConjugate_simpleUnitPoint (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    rationalConjugate k K G σ (P.rootMaps a).unitPoint = (P.rootMaps (P.action σ a)).unitPoint :=
  SplitPinning.RootMapsGaloisCompatible.unitPoints k K P.pinning P.rootMaps P.action
    P.rootMaps_compatible σ a

/-- Galois transport permutes the actual pinned lifts of the simple reflections. -/
theorem pinningNormalizerGaloisAut_titsNormalizerPoint (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    P.pinningNormalizerGaloisAut σ (P.pinning.titsNormalizerPoint a) =
      P.pinning.titsNormalizerPoint (P.action σ a) := by
  apply Subtype.ext
  rw [P.pinningNormalizerGaloisAut_coe]
  unfold SplitPinning.titsNormalizerPoint SplitPinning.titsReflectionRepresentatives
  rw [P.pinning.normalizedSimpleRootParametrizations_eq P.rootMaps]
  exact SplitPinning.canonicalSimpleReflectionRepresentatives_rationalConjugate k K
    P.inclusion P.pinning P.torusIso P.inclusion_eq P.rootMaps P.action P.action_root
    P.rationalConjugate_simpleUnitPoint σ a

theorem pinningNormalizerGaloisAut_mem_titsNormalizer (σ : K ≃ₐ[k] K)
    {n : normalizerPoints P.pinning.inclusion} (hn : n ∈ P.pinning.titsNormalizer) :
    P.pinningNormalizerGaloisAut σ n ∈ P.pinning.titsNormalizer := by
  have h : P.pinning.titsNormalizer ≤ P.pinning.titsNormalizer.comap (P.pinningNormalizerGaloisAut σ).toMonoidHom := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    change P.pinningNormalizerGaloisAut σ (P.pinning.titsNormalizerPoint a) ∈
      P.pinning.titsNormalizer
    rw [P.pinningNormalizerGaloisAut_titsNormalizerPoint]
    exact P.pinning.titsNormalizerPoint_mem _
  exact h hn

variable {P}

theorem conj_rootPoints_of_refinesPinning {x : ∀ α, P.pinning.RootParametrization α}
    (hx : P.pinning.IsChevalleySystem x) (hm : P.RefinesPinning x)
    {n : normalizerPoints P.pinning.inclusion} (hn : n ∈ P.pinning.titsNormalizer) (α : P.pinning.rootIndex) :
    EqOrInv (MulAut.conj (n : rationalPoints G_K) (x α).unitPoint)
      (x (P.pinning.normalizerRootPerm n α)).unitPoint :=
  SplitPinning.conj_rootPoints_of_mem_titsNormalizer
    (fun a β => hx.conj_titsNormalizerPoint P.rootMaps hm a β) hn α

/-- The sign classes of a Chevalley system refining the given pinning are Galois stable. -/
theorem isGaloisStableUpToSign_of_refinesPinning {x : ∀ α, P.pinning.RootParametrization α}
    (hx : P.pinning.IsChevalleySystem x) (hm : P.RefinesPinning x) : P.IsGaloisStableUpToSign x := by
  intro σ α β hβ
  have hβ' := (P.isGaloisImage_iff σ α β).mp hβ
  subst β
  obtain ⟨n, hn, a, ha⟩ := P.pinning.exists_titsNormalizer_send_simple α
  have h := conj_rootPoints_of_refinesPinning hx hm hn a
  rw [ha] at h
  have h₁ := h.map (rationalConjugate k K G σ)
  let n' := P.pinningNormalizerGaloisAut σ n
  simp only [MulAut.conj_apply, map_mul, map_inv, ← P.pinningNormalizerGaloisAut_coe] at h₁
  change EqOrInv (MulAut.conj (n' : rationalPoints G_K)
    (rationalConjugate k K G σ (x a).unitPoint)) (rationalConjugate k K G σ (x α).unitPoint) at h₁
  have hs : EqOrInv (rationalConjugate k K G σ (x a).unitPoint)
      (x (P.action σ a)).unitPoint := by
    have h := (show EqOrInv _ _ from hm a).map (rationalConjugate k K G σ)
    rw [P.rationalConjugate_simpleUnitPoint] at h
    exact h.trans (EqOrInv.symm (hm (P.action σ a)))
  have h₂ := conj_rootPoints_of_refinesPinning hx hm
    (P.pinningNormalizerGaloisAut_mem_titsNormalizer σ hn) (P.action σ a)
  have he : P.pinning.normalizerRootPerm n' (P.action σ a : P.pinning.rootIndex) = P.rootIndexAction σ α := by
    rw [← P.rootIndexAction_simple, P.normalizerRootPerm_galois, ha]
  rw [he] at h₂
  exact h₁.symm.trans ((hs.map (MulAut.conj (n' : rationalPoints G_K))).trans h₂)

/-- Any two Chevalley systems refining the same pinning give the same sign class at
every root. -/
theorem refiningChevalleySystems_eqOrInv {x y : ∀ α, P.pinning.RootParametrization α}
    (hx : P.pinning.IsChevalleySystem x) (hy : P.pinning.IsChevalleySystem y)
    (hmx : P.RefinesPinning x) (hmy : P.RefinesPinning y) (α : P.pinning.rootIndex) :
    EqOrInv (x α).unitPoint (y α).unitPoint := by
  obtain ⟨n, hn, a, ha⟩ := P.pinning.exists_titsNormalizer_send_simple α
  have h₁ := conj_rootPoints_of_refinesPinning hx hmx hn a
  have h₂ := conj_rootPoints_of_refinesPinning hy hmy hn a
  rw [ha] at h₁ h₂
  have h : EqOrInv (x a).unitPoint (y a).unitPoint :=
    (show EqOrInv _ _ from hmx a).trans (EqOrInv.symm (hmy a))
  exact h₁.symm.trans ((h.map (MulAut.conj (n : rationalPoints G_K))).trans h₂)

theorem exists_refiningChevalleySystem (P : GaloisCompatiblePinningData k K G) :
    ∃ x : ∀ α, P.pinning.RootParametrization α, P.pinning.IsChevalleySystem x ∧ P.RefinesPinning x := by
  obtain ⟨x, hx, hm⟩ := P.pinning.exists_chevalleySystem P.rootMaps
  exact ⟨x, hx, fun a => Or.inl (hm a)⟩

end Langlands.GroupScheme.GaloisCompatiblePinningData

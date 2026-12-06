import Langlands.Geometry.Building.ChevalleyCommonSplittingField
import Langlands.Geometry.Building.ChevalleyWeylAlignment
import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyParity
import Langlands.Geometry.Building.UnramifiedAffineRootRestrictionReduction
import Langlands.GroupScheme.Rational.AdjacentSimpleRootCommutator

/-! # The pinning parameters for two Chevalley points in the same apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building

open ChevalleyWeylAlignment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "G_K" => (GroupScheme.baseChange b).obj G

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

variable (P Q : GaloisCompatiblePinningData k K G)

local notation "p" => P.pinning
local notation "q" => Q.pinning
local notation "T_Q" => (CommGroupScheme.baseChange b).obj Q.torus
local notation "j_P" => (GroupScheme.baseChange b).map P.inclusion
local notation "j_Q" => (GroupScheme.baseChange b).map Q.inclusion
local notation "αP" => fun j => characterLattice.congr P.torusIso ((p).rootDatum.root j)
local notation "αQ" => fun j => characterLattice.congr Q.torusIso ((q).rootDatum.root j)

private local instance : Mono (q).inclusion.hom.hom.left := (q).isMaximalTorus.2.1.mono
private local instance : Mono (j_Q).hom.hom.left := Q.isMaximalTorus_baseChange.2.1.mono

private theorem baseChangePinning_square :
    (q).inclusion ≫ (Iso.refl G_K).hom = CommGroupScheme.groupHom Q.torusIso.hom ≫ j_Q :=
  (Category.comp_id _).trans Q.inclusion_eq

private def galoisPinningDatumAut [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[k] K) : (q).rootDatum.Aut :=
  StarActionIndependence.conjAut
    (torusTransportRootDatumEquiv Q.torusIso (q).rootDatum).symm
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus k K Q.inclusion
      Q.isSplitTorus_baseChange Q.isMaximalTorus_baseChange.2.1
      (ChevalleyOrigin.isRootDatumOf_transport Q) σ)

private theorem galoisPinningDatumAut_root [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[k] K) (j : (q).rootIndex) :
    αQ ((galoisPinningDatumAut Q σ).indexEquiv j) =
      characterLattice.galoisRepresentation k K Q.torus σ (αQ j) := by
  exact IsRootDatumOf.galoisRootIndexEquiv_root k K Q.inclusion
    (ChevalleyOrigin.isRootDatumOf_transport Q) σ j

private theorem perm_mem_support_iff {J : Type u} {S : Finset J} (s : Equiv.Perm J)
    (f : Equiv.Perm S) (hf : ∀ a : S, s a = (f a).val) (j : J) :
    s j ∈ S ↔ j ∈ S := by
  constructor
  · intro hj
    obtain ⟨a, ha⟩ := f.surjective ⟨s j, hj⟩
    have he := s.injective ((hf a).trans (congrArg Subtype.val ha))
    exact he ▸ a.property
  · intro hj
    rw [hf ⟨j, hj⟩]
    exact (f ⟨j, hj⟩).property

private theorem titsNormalizerPoint_galois (σ : K ≃ₐ[k] K) (a : (q).base.support) :
    rationalConjugate k K G σ ((q).titsNormalizerPoint a) =
      ((q).titsNormalizerPoint (Q.action σ a) : rationalPoints G_K) := by
  change rationalConjugate k K G σ ((q).titsReflectionRepresentatives a).point =
    ((q).titsReflectionRepresentatives (Q.action σ a)).point
  unfold SplitPinning.titsReflectionRepresentatives
  rw [(q).normalizedSimpleRootParametrizations_eq Q.rootMaps]
  exact SplitPinning.canonicalSimpleReflectionRepresentatives_rationalConjugate
    k K Q.inclusion q Q.torusIso Q.inclusion_eq Q.rootMaps Q.action Q.action_root
    (SplitPinning.RootMapsGaloisCompatible.unitPoints k K q Q.rootMaps Q.action
      Q.rootMaps_compatible) σ a

section Alignment

variable (e : Q.torus ≅ P.torus)
  (he : CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e).hom ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion =
      (GroupScheme.baseChange (algebraBaseMap k K)).map Q.inclusion)

local notation "e_K" => (CommGroupScheme.baseChange b).mapIso e

/-- Lift the comparison of the descended tori to an isomorphism of the pinning tori. -/
def chevalleyPinningTorusIso : (q).torus ≅ (p).torus :=
  Q.torusIso ≪≫ e_K ≪≫ P.torusIso.symm

local notation "t" => chevalleyPinningTorusIso P Q e

include he in
private theorem pinningTorusComparison_square :
    (q).inclusion ≫ (Iso.refl G_K).hom =
      CommGroupScheme.groupHom (t).hom ≫ (p).inclusion := by
  rw [Iso.refl_hom, Category.comp_id, Q.inclusion_eq, P.inclusion_eq, ← he]
  change CommGroupScheme.groupHom Q.torusIso.hom ≫
      CommGroupScheme.groupHom (e_K).hom ≫ j_P =
    (CommGroupScheme.groupHom Q.torusIso.hom ≫ CommGroupScheme.groupHom (e_K).hom ≫
      CommGroupScheme.groupHom P.torusIso.inv) ≫ CommGroupScheme.groupHom P.torusIso.hom ≫ j_P
  simp only [Category.assoc]
  have h : CommGroupScheme.groupHom P.torusIso.inv ≫ CommGroupScheme.groupHom P.torusIso.hom =
      𝟙 _ := congrArg CommGroupScheme.groupHom P.torusIso.inv_hom_id
  rw [← Category.assoc (CommGroupScheme.groupHom P.torusIso.inv), h, Category.id_comp]

private local instance : (q).rootDatum.IsReduced := (q).isReduced
private local instance : Module.IsTorsionFree ℤ (characterLattice (q).torus) :=
  isTorsionFree_weight (q).rootDatum

include he in
private theorem exists_pinningWeylAlignment [LocallyOfFiniteType G.X.hom] :
    ∃ (w : weylPerms (q).base) (m : (p).base.support ≃ (q).base.support),
      (∀ a, weylAction (q).inclusion (pinnedWeylRepresentative q w) ((q).rootDatum.root (m a)) =
        (t).hom ≫ (p).rootDatum.root a) ∧
      ∀ σ : K ≃ₐ[k] K, rationalConjugate k K G σ (pinnedWeylRepresentative q w) =
        (pinnedWeylRepresentative q w : rationalPoints G_K) := by
  classical
  obtain ⟨E, hE, _⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    (q).isConnectedReductive (p).isConnectedReductive (q).isSplitTorus (p).isSplitTorus
    (q).isMaximalTorus (p).isMaximalTorus (Iso.refl G_K) t
    (pinningTorusComparison_square P Q e he) (q).isRootDatum (p).isRootDatum
  let c := (p).base.map E
  have hmem (j : (p).rootIndex) : E.indexEquiv j ∈ c.support ↔ j ∈ (p).base.support := by
    simp only [c, RootPairing.Base.support_map_eq, Finset.mem_image, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right]
  obtain ⟨w, hw⟩ := exists_weylPermutation_matching_bases (q).base c
  let m₁ : (p).base.support ≃ c.support := Equiv.subtypeEquiv E.indexEquiv fun j => (hmem j).symm
  let m₂ : (q).base.support ≃ c.support :=
    Equiv.subtypeEquiv (w : Equiv.Perm (q).rootIndex) fun j => (hw j).symm
  let m := m₁.trans m₂.symm
  refine ⟨w, m, ?_, ?_⟩
  · intro a
    have ha : (w : Equiv.Perm (q).rootIndex) (m a) = E.indexEquiv a :=
      congrArg Subtype.val (m₂.apply_symm_apply (m₁ a))
    rw [pinnedWeylRepresentative_root, ha, ← E.root_weightMap_apply, hE]
  · intro σ
    let A := galoisPinningDatumAut Q σ
    let s := A.indexEquiv
    have hq (a : (q).base.support) : s a = (Q.action σ a).val := by
      apply (q).rootDatum.root.injective
      apply (characterLattice.congr Q.torusIso).injective
      exact (galoisPinningDatumAut_root Q σ a).trans (Q.action_root σ a).symm
    have hbase (j : (q).rootIndex) : s j ∈ (q).base.support ↔ j ∈ (q).base.support :=
      perm_mem_support_iff s (Q.action σ) hq j
    have hroot (j : (p).rootIndex) : αQ (E.indexEquiv j) = (e_K).hom ≫ αP j := by
      change Q.torusIso.inv ≫ (q).rootDatum.root (E.indexEquiv j) = _
      rw [← E.root_weightMap_apply, hE]
      simp only [chevalleyPinningTorusIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc, characterLattice.congr_apply]
    have hp (a : (p).base.support) : s (E.indexEquiv a) = E.indexEquiv (P.action σ a) := by
      apply (q).rootDatum.root.injective
      apply (characterLattice.congr Q.torusIso).injective
      change αQ (s (E.indexEquiv a)) = αQ (E.indexEquiv (P.action σ a))
      rw [galoisPinningDatumAut_root Q σ, hroot, hroot]
      dsimp only
      rw [P.action_root]
      exact characterLattice.galoisRepresentation_naturality k K e.hom σ (αP a)
    have hc (j : (q).rootIndex) : s j ∈ c.support ↔ j ∈ c.support :=
      perm_mem_support_iff s (m₁.symm.trans ((P.action σ).trans m₁))
        (fun a => by
          obtain ⟨a, rfl⟩ := m₁.surjective a
          change s (E.indexEquiv a) = E.indexEquiv (P.action σ (m₁.symm (m₁ a)))
          rw [m₁.symm_apply_apply, hp]) j
    apply pinnedWeylRepresentative_fixed q c hw s (isWeylLike_indexEquiv A) hbase hc
      (rationalConjugate k K G σ).toMonoidHom
    intro a
    have ha : Q.action σ a = ⟨s a, (hbase a).mpr a.property⟩ := Subtype.ext (hq a).symm
    exact (titsNormalizerPoint_galois Q σ a).trans
      (congrArg (fun a => ((q).titsNormalizerPoint a : rationalPoints G_K)) ha)

private theorem pinningTorusComparison_character (a : characterLattice (p).torus) :
    characterLattice.congr Q.torusIso ((t).hom ≫ a) =
      (e_K).hom ≫ characterLattice.congr P.torusIso a := by
  simp only [chevalleyPinningTorusIso, characterLattice.congr_apply, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 800000 in
private theorem pinningWeylAlignment_equivariant
    (n : normalizerPoints (q).inclusion) (m : (p).base.support ≃ (q).base.support)
    (hm : ∀ a, weylAction (q).inclusion n ((q).rootDatum.root (m a)) =
      (t).hom ≫ (p).rootDatum.root a)
    (hn : ∀ σ : K ≃ₐ[k] K, rationalConjugate k K G σ n = (n : rationalPoints G_K))
    (σ : K ≃ₐ[k] K) (a : (p).base.support) :
    m (P.action σ a) = Q.action σ (m a) := by
  let n_K : normalizerPoints (T := T_Q) j_Q :=
    normalizerPointsTransportEquiv Q.torusIso (Iso.refl G_K)
    (baseChangePinning_square Q) n
  have hnK : (n_K : rationalPoints G_K) = (n : rationalPoints G_K) := by
    simp only [n_K, normalizerPointsTransportEquiv_apply, Iso.refl_hom, Grp.id_hom_hom,
      Category.comp_id]
  have hfix : normalizerGaloisAction k K Q.inclusion σ n_K = n_K := by
    apply Subtype.ext
    rw [normalizerGaloisAction_coe, hnK, hn]
  let W := weylAction (T := T_Q) j_Q
  have hroot (a : (p).base.support) : W n_K (αQ (m a)) = (e_K).hom ≫ αP a :=
    (weylAction_transport Q.torusIso (Iso.refl G_K) (baseChangePinning_square Q) n
      ((q).rootDatum.root (m a))).trans
      ((congrArg (characterLattice.congr Q.torusIso) (hm a)).trans
        (pinningTorusComparison_character P Q e ((p).rootDatum.root a)))
  apply Subtype.ext
  apply (q).rootDatum.root.injective
  apply (characterLattice.congr Q.torusIso).injective
  apply (W n_K).injective
  calc
    _ = (e_K).hom ≫ αP (P.action σ a) := hroot _
    _ = characterLattice.galoisRepresentation k K Q.torus σ ((e_K).hom ≫ αP a) :=
      (congrArg ((e_K).hom ≫ ·) (P.action_root σ a)).trans
        (characterLattice.galoisRepresentation_naturality k K e.hom σ (αP a)).symm
    _ = W n_K (characterLattice.galoisRepresentation k K Q.torus σ (αQ (m a))) := by
      rw [← hroot a]
      have h := (weylAction_normalizerGaloisAction k K Q.inclusion σ n_K (αQ (m a))).symm
      rw [hfix] at h
      exact h
    _ = _ := congrArg (W n_K) (Q.action_root σ (m a)).symm

end Alignment

section Parameters

variable {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) [FiniteDimensional k K] [IsGalois k K]
  (B : IntegerValuationBuildingData v G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjQ : (torusCentralizer B.i).IsRepresentedBy Q.inclusion)
  (hjcP : IsClosedSubgroup P.inclusion) (hjcQ : IsClosedSubgroup Q.inclusion)

local notation "e" => B.chevalleyCentralizerIso P Q hjP hjQ
local notation "e_K" => (CommGroupScheme.baseChange b).mapIso e
local notation "t" => chevalleyPinningTorusIso P Q e
local notation "ω" => henselianSeparableAddValuation v hH K
local notation "s_P" => (Additive.ofMul (torusCentralizerFactor B.i hjP) : B.S ⟶ P.torus)
local notation "hS" => B.isMaximalSplitTorus.isSplitSubtorus.1
local notation "o_P" => henselianSplitChevalleyOrigin hv hH P
local notation "o_Q" => henselianSplitChevalleyOrigin hv hH Q

set_option maxHeartbeats 800000 in
/-- Over a common splitting field, the displacement of two relative Chevalley points
gives the valuations of an equivariant family of nonzero simple-root parameters. -/
theorem exists_equivariantParameters_of_chevalleyPoint_eq_vadd (d : V B.S)
    (hd : B.chevalleyPoint hv hH Q hjQ hjcQ =
      (rootAnnihilator B.i).mkQ d +ᵥ B.chevalleyPoint hv hH P hjP hjcP) :
    ∃ c : (p).base.support → Kˣ,
      (∀ (σ : K ≃ₐ[k] K) (a : (p).base.support),
        (c (P.action σ a) : K) = σ (c a : K)) ∧
      ∀ a : (p).base.support, (eval B.S (QuasiSplitAdjointTorusLattice.simpleRestriction
        B P hjP a) d : WithTop ℝ) = ω (c a : K) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let ec := B.chevalleyCentralizerIso P Q hjP hjQ
  have hec := B.chevalleyCentralizerIso_baseChange_comp P Q hjP hjQ
  obtain ⟨w, m, hw, hfix⟩ := exists_pinningWeylAlignment P Q ec hec
  let n := pinnedWeylRepresentative q w
  let g (a : (p).base.support) := (P.rootMaps a).unitPoint
  let z (a : (p).base.support) := (n : rationalPoints G_K)⁻¹ * g a * (n : rationalPoints G_K)
  have ht := torusTransport_inverse_square t (Iso.refl G_K)
    (pinningTorusComparison_square P Q ec hec)
  have ht' : (p).inclusion = CommGroupScheme.groupHom (t).inv ≫ (q).inclusion := by
    simpa only [Iso.symm_hom, Iso.refl_inv, Category.comp_id] using ht
  have hz (a : (p).base.support) :
      z a ∈ rootGroupPoints (q).inclusion ((q).rootDatum.root (m a)) := by
    have hg : g a ∈ rootGroupPoints (q).inclusion (weylAction (q).inclusion n
        ((q).rootDatum.root (m a))) := by
      rw [hw]
      have h := rootGroupPoints_eq_of_torusIso (t).symm ht' ((p).rootDatum.root a)
      exact h.symm ▸ (P.rootMaps a).unitPoint_mem
    have h := RelativeRoot.normalizer_conj_mem_iff (q).inclusion ((q).rootDatum.root (m a)) n (z a)
    simp only [GroupScheme.constantPoint_self] at h
    have heq : (n : rationalPoints G_K) * z a * (n : rationalPoints G_K)⁻¹ = g a := by
      dsimp only [z]
      group
    exact h.mp (heq.symm ▸ hg)
  choose c hc using fun a => ((Q.rootMaps (m a)).toRootParametrization).exists_rationalPoint_eq (hz a)
  have hc0 (a : (p).base.support) : c a ≠ 0 := by
    intro ha
    have hf := hc a
    rw [ha] at hf
    have hone : z a = 1 := hf.symm.trans (by simp [SplitPinning.RootParametrization.rationalPoint])
    apply (P.rootMaps a).unitPoint_ne_one
    change g a = 1
    calc
      _ = (n : rationalPoints G_K) * z a * (n : rationalPoints G_K)⁻¹ := by dsimp only [z]; group
      _ = _ := by rw [hone, mul_one, mul_inv_cancel]
  refine ⟨fun a => Units.mk0 (c a) (hc0 a), ?_, ?_⟩
  · intro σ a
    change c (P.action σ a) = σ (c a)
    have hm := pinningWeylAlignment_equivariant P Q ec n m hw hfix σ a
    have hunit := SplitPinning.RootMapsGaloisCompatible.unitPoints k K p P.rootMaps P.action
      P.rootMaps_compatible σ a
    have hn : rationalConjugate k K G σ n = (n : rationalPoints G_K) := hfix σ
    have hzσ : rationalConjugate k K G σ (z a) = z (P.action σ a) := by
      simp only [z, g, map_mul, map_inv, hn, hunit]
    have h := SplitPinning.RootMapsGaloisCompatible.rationalPoint k K Q.rootMaps_compatible
      σ (m a) (c a)
    rw [hc, hzσ, ← hm, ← hc] at h
    exact (Q.rootMaps (m (P.action σ a))).toRootParametrization.rationalPoint_injective h
  · intro a
    let order := fun x : Kˣ => (henselianUnitsOrder v hH K x).toAdd
    let horder := henselianUnitsOrder_coe v hH K
    let hvalues := three_le_encard_range_henselianSeparableAddValuation v hH K hv
    let o₀ := (q).chevalleyApartmentOrigin (q).chevalleyGroup ω order horder hvalues
    have hfix₀ : n • o₀ = o₀ :=
      pinnedWeylRepresentative_fixes_chevalleyOrigin q (q).chevalleyGroup ω order horder hvalues w
    let β := (t).hom ≫ (p).rootDatum.root a
    have hβ : weylAction (q).inclusion n⁻¹ β = (q).rootDatum.root (m a) := by
      change weylAction (q).inclusion n⁻¹ ((t).hom ≫ (p).rootDatum.root a) = _
      rw [← hw a, map_inv]
      exact (weylAction (q).inclusion n).symm_apply_apply _
    have hval₀ : o₀.val β (g a) = ω (c a) := by
      calc
        _ = (n • o₀).val β (g a) :=
          congrArg (fun x => x.val β (g a)) hfix₀.symm
        _ = o₀.val ((q).rootDatum.root (m a)) (z a) := by
          rw [KPApartmentData.val_smul, RootFunctionFamily.smul_apply, hβ]
        _ = _ := by
          rw [← hc]
          exact (q).chevalleyApartmentOrigin_normalizedRootValue (q).chevalleyGroup ω order horder
            hvalues (m a) (Q.rootMaps (m a)) (c a)
    have hchar : (characterLattice.congr e_K) (characterLattice.congr Q.torusIso β) = αP a := by
      rw [pinningTorusComparison_character P Q ec]
      change (e_K).inv ≫ (e_K).hom ≫ αP a = αP a
      exact Iso.inv_hom_id_assoc e_K _
    let ψ := RootFunctionFamily.transportEquiv e_K (Iso.refl G_K) (o_Q).val
    have hvalQ : ψ (αP a) (g a) = ω (c a) := by
      rw [← hchar]
      change RootFunctionFamily.transportEquiv e_K (Iso.refl G_K) (o_Q).val
        (characterLattice.congr e_K (characterLattice.congr Q.torusIso β)) (g a) = _
      rw [RootFunctionFamily.transportEquiv_apply, AddEquiv.symm_apply_apply,
        rationalPoints.map_apply, Iso.refl_inv, Grp.id_hom_hom, Category.comp_id]
      exact (Q.chevalleyOrigin_value (q).chevalleyGroup ω order horder hvalues β (g a)).trans hval₀
    have hvalP : (o_P).val (αP a) (g a) = 0 :=
      (henselianSplitChevalleyOrigin_simpleValue hv hH P a 1).trans (AddValuation.map_one _)
    have hshift : ψ = descentCocharacterMap k K s_P hS d +ᵥ (o_P).val :=
      B.transport_splitChevalleyOrigin_of_chevalleyPoint_eq_vadd hv hH P Q hjP hjQ hjcP hjcQ d hd
    let χ := QuasiSplitAdjointTorusLattice.simpleRestriction B P hjP a
    have hχ : (CommGroupScheme.baseChange b).map s_P ≫ αP a =
        characterLattice.baseChange b B.S χ :=
      (QuasiSplitAdjointTorusLattice.baseChange_simpleRestriction B P hjP a).symm
    calc
      (eval B.S χ d : WithTop ℝ) = ψ (αP a) (g a) := by
        rw [hshift, RootFunctionFamily.vadd_apply, hvalP, zero_add]
        exact congrArg WithTop.some (eval_descentCocharacterMap_of_comp_eq hS s_P (αP a) χ hχ d).symm
      _ = _ := hvalQ

end Parameters

end Langlands.Geometry.Building

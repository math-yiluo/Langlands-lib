import Langlands.Geometry.Building.QuasiSplitAdjustedChevalleyJumpsStatement
import Langlands.Geometry.Building.QuasiSplitAdjustedChevalleyJumpsSpecialness
import Langlands.Geometry.Building.PinnedRelativeSimpleRoots
import Langlands.Geometry.Building.OrthogonalChevalleyJumps
import Langlands.Geometry.Building.SimpleChevalleyJumpComparison
import Langlands.Geometry.Building.SplitGaloisExtension
import Langlands.Geometry.Building.SplitRelativeRootGroupProductProof
import Langlands.GroupScheme.Rational.AdjacentSimpleRootSpecialLinearProof
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Reductive.TorusTransportPinning

/-! # Jump sets and special points at the adjusted Chevalley point -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory
open Langlands.GroupScheme.RelativeRootSystem

namespace Langlands.Geometry.Building

section RootFields

open SimpleRootFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "Φ" => roots (T := T_K) (G := G_K) j_K
local notation "f" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "F" => rootOrbitField k K P.inclusion
local notation "fiber" => rootRestrictionFiber k K P.inclusion f
local notation "step" => fun β : Φ => henselianValueStep hv hH (F β)
local notation "μ" => rootFieldMu P.inclusion hH
local notation "R" => torusTransportRootDatum P.torusIso P.pinning.rootDatum

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

attribute [local instance] rootsGaloisAction

omit [FiniteDimensional k K] [IsGalois k K] in
private theorem fiber_nonempty (a : relativeRoots B.i) : (fiber a.val).Nonempty := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  exact rootRestrictionFiber_nonempty k K P.inclusion f
    B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange
    ⟨a.val, hcomp.symm ▸ a.property⟩

include hjc in
private theorem exists_smul_of_lifts {a : characterLattice B.S} {β : Φ} {gamma : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber a) : ∃ σ : K ≃ₐ[k] K, σ • β = gamma := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  rw [← rootOrbit_eq_restrictionFiber_of_torusCentralizer k K f P.inclusion
    (hcomp.symm ▸ B.isMaximalSplitTorus) hjc (hcomp.symm ▸ hj) P.isSplitTorus_baseChange
    (ChevalleyOrigin.isRootDatumOf_transport P) a hβ] at hgamma
  exact MulAction.mem_orbit_iff.mp hgamma

include hjc in
private theorem step_eq_of_lifts {a : characterLattice B.S} {β : Φ} {gamma : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber a) : step gamma = step β := by
  obtain ⟨σ, rfl⟩ := exists_smul_of_lifts B P hj hjc hβ hgamma
  exact henselianValueStep_rootOrbitField_smul P.inclusion hH hv σ β

omit [FiniteDimensional k K] [IsGalois k K] in
include hj hjc in
private theorem orbitSum_ne_zero [Fintype (K ≃ₐ[k] K)] (β : Φ) :
    CharacterAveraging.galoisOrbitSum k K P.torus β.val ≠ 0 := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  exact SimpleRootFiber.galoisOrbitSum_ne_zero k K f P.inclusion
    (hcomp.symm ▸ B.isMaximalSplitTorus) (hcomp.symm ▸ hj) P.isSplitTorus_baseChange β

include hjc in
private theorem exists_partner_of_lifts {a : characterLattice B.S} {β : Φ} {gamma : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber (2 • a))
    (hgammaβ : gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K) :
    ∃ δ : Φ, RootPartnerFields.IsRootPartner k K P.inclusion β δ ∧
      gamma.val = β.val + δ.val := by
  let δ : Φ := ⟨gamma.val - β.val, hgammaβ⟩
  have hadd : gamma.val = β.val + δ.val := by dsimp [δ]; abel
  have hδ : δ ∈ fiber a := by
    have hs := B.isMaximalSplitTorus.isSplitSubtorus.1
    have hβ' := (restrictCharacter_eq_iff k K f hs _ _).mpr hβ
    have hgamma' := (restrictCharacter_eq_iff k K f hs _ _).mpr hgamma
    apply (restrictCharacter_eq_iff k K f hs _ _).mp
    change restrictCharacter k K f hs (gamma.val - β.val) = a
    rw [map_sub, hgamma', hβ', two_nsmul, add_sub_cancel_right]
  have hR := ChevalleyOrigin.isRootDatumOf_transport P
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  let : (R).IsReduced := torusTransportRootDatum_isReduced P.torusIso P.pinning.rootDatum
  let : HasUniqueDiv (TensorProduct ℤ ℚ (characterLattice T_K)) := HasUniqueDiv.of_module_rat _
  let : IsAddTorsionFree (characterLattice T_K) :=
    P.isSplitTorus_baseChange.character_toRat_injective.isAddTorsionFree
      Langlands.LinearAlgebra.RationalSpan.toRat
  let : HasUniqueDiv (characterLattice T_K) := ⟨fun _ hn x y hxy =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) hxy⟩
  refine ⟨δ, ⟨exists_smul_of_lifts B P hj hjc hβ hδ, ?_, hadd ▸ gamma.property⟩, hadd⟩
  intro heq
  obtain ⟨p, hp⟩ := RootPartnerFields.exists_root_eq k K hR β
  obtain ⟨m, hm⟩ := RootPartnerFields.exists_root_eq k K hR gamma
  apply (R).nsmul_notMem_range_root (n := 2) (i := p)
  exact ⟨m, by rw [hm, hadd, heq, hp, two_nsmul]⟩

include hjc in
private theorem eq_of_partner_sums {a : characterLattice B.S} {β : Φ} {gamma : Φ} {gamma' : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber (2 • a)) (hgamma' : gamma' ∈ fiber (2 • a))
    (h₁ : gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K)
    (h₂ : gamma'.val - β.val ∈ roots (T := T_K) (G := G_K) j_K) :
    gamma' = gamma := by
  classical
  let : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  have hR := ChevalleyOrigin.isRootDatumOf_transport P
  have hT := P.isSplitTorus_baseChange
  have hclosed := P.isMaximalTorus_baseChange.2.1
  obtain ⟨δ, hδ, hsum⟩ := exists_partner_of_lifts B P hj hjc hβ hgamma h₁
  obtain ⟨δ', hδ', hsum'⟩ := exists_partner_of_lifts B P hj hjc hβ hgamma' h₂
  obtain ⟨p, hp⟩ := RootPartnerFields.exists_root_eq k K hR β
  obtain ⟨q, hq⟩ := RootPartnerFields.exists_root_eq k K hR δ
  obtain ⟨q', hq'⟩ := RootPartnerFields.exists_root_eq k K hR δ'
  have h := RootPartnerFields.isOrbitPartner k K hT hclosed hR hδ hp hq
  have h' := RootPartnerFields.isOrbitPartner k K hT hclosed hR hδ' hp hq'
  have he := h.unique (RootPartnerFields.orbitSum_ne_zero k K hT hclosed hR
    (orbitSum_ne_zero B P hj hjc)) h'
  apply Subtype.ext
  rw [hsum', hsum, ← hq', ← hq, he]

include hjc in
private theorem mu_eq_of_lifts {a : characterLattice B.S} {β : Φ} {gamma : Φ} {β' : Φ} {gamma' : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber (2 • a))
    (hβ' : β' ∈ fiber a) (hgamma' : gamma' ∈ fiber (2 • a))
    (h₁ : gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K)
    (h₂ : gamma'.val - β'.val ∈ roots (T := T_K) (G := G_K) j_K) :
    μ β' gamma' = μ β gamma := by
  obtain ⟨σ, rfl⟩ := exists_smul_of_lifts B P hj hjc hβ hβ'
  have hdiff : (σ • gamma).val - (σ • β).val ∈ roots (T := T_K) (G := G_K) j_K := by
    rw [rootsGaloisAction_coe, rootsGaloisAction_coe, ← map_sub]
    exact (σ • (⟨gamma.val - β.val, h₁⟩ : Φ)).property
  rw [eq_of_partner_sums B P hj hjc hβ'
    (rootsGaloisAction_mem_restrictionFiber k K P.inclusion f _ σ hgamma) hgamma' hdiff h₂]
  exact rootFieldMu_smul P.inclusion hH σ β gamma

include hjc in
private theorem mu_mem_of_lifts {a : characterLattice B.S} {β : Φ} {gamma : Φ}
    (hβ : β ∈ fiber a) (hgamma : gamma ∈ fiber (2 • a))
    (hdiff : gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K) :
    μ β gamma ∈ valueLattice (step β) := by
  classical
  let : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hR := ChevalleyOrigin.isRootDatumOf_transport P
  have hT := P.isSplitTorus_baseChange
  have hclosed := P.isMaximalTorus_baseChange.2.1
  obtain ⟨δ, hδ, hadd⟩ := exists_partner_of_lifts B P hj hjc hβ hgamma hdiff
  have hle : F gamma ≤ F β :=
    RootPartnerFields.rootOrbitField_le k K hT hclosed hR (orbitSum_ne_zero B P hj hjc) hδ hadd
  let : Algebra (F gamma) (F β) := Langlands.Algebra.QuadraticFixedFields.nestedAlgebra _ _ hle
  let : IsScalarTower (F gamma) (F β) K :=
    Langlands.Algebra.QuadraticFixedFields.nestedAlgebra_isScalarTower _ _ hle
  let : Algebra.IsQuadraticExtension (F gamma) (F β) :=
    RootPartnerFields.isQuadraticExtension k K hT hclosed hR (orbitSum_ne_zero B P hj hjc) hδ hadd
  let : Algebra.IsSeparable (F gamma) (F β) := RootPartnerFields.isSeparable k K (j := P.inclusion)
  exact rootFieldMu_mem_valueLattice P.inclusion hH hv β gamma

private def IsChevalleyAdjustment (w : V B.S) : Prop :=
  ∀ (t : P.pinning.base.support) (a : characterLattice B.S), P.simpleRoot t ∈ fiber a →
    (2 • a ∉ relativeRoots B.i → eval B.S a w = 0) ∧
    ∀ β gamma : Φ, β ∈ fiber a → gamma ∈ fiber (2 • a) →
      gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K → eval B.S a w = μ β gamma / 2

include hjc in
private theorem exists_chevalleyAdjustment : ∃ w, IsChevalleyAdjustment B hH P hj w := by
  classical
  let c (a : characterLattice B.S) : ℝ :=
    if h : ∃ β gamma : Φ, β ∈ fiber a ∧ gamma ∈ fiber (2 • a) ∧
        gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K then
      μ h.choose h.choose_spec.choose / 2
    else 0
  obtain ⟨w, hw⟩ := P.exists_eval_simpleRestriction B hj hjc c
  refine ⟨w, fun t a ht => ?_⟩
  have ha := (P.simpleRoot_mem_rootRestrictionFiber_iff B hj t a).mp ht
  have hwa : eval B.S a w = c a := ha ▸ hw t
  refine ⟨fun hno2 => ?_, fun β gamma hβ hgamma hdiff => ?_⟩
  · have hnone : ¬ ∃ β gamma : Φ, β ∈ fiber a ∧ gamma ∈ fiber (2 • a) ∧
        gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K := by
      rintro ⟨β, gamma, _, hgamma, _⟩
      let : Smooth G.X.hom := B.isConnectedReductive.smooth
      let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
      let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
      have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
        torusCentralizerFactor_comp B.i hj
      have hs := B.isMaximalSplitTorus.isSplitSubtorus.1
      obtain ⟨m, hm⟩ := RootPartnerFields.exists_root_eq k K
        (ChevalleyOrigin.isRootDatumOf_transport P) gamma
      have hmroot := restrictCharacter_root_mem k K f P.inclusion
        (ChevalleyOrigin.isRootDatumOf_transport P) (hcomp.symm ▸ B.isMaximalSplitTorus)
        (hcomp.symm ▸ hj) P.isSplitTorus_baseChange m
      rw [hm, (restrictCharacter_eq_iff k K f hs _ _).mpr hgamma, hcomp] at hmroot
      exact hno2 hmroot
    rw [hwa]
    simp only [c, dite_eq_right hnone]
  · have hex : ∃ β gamma : Φ, β ∈ fiber a ∧ gamma ∈ fiber (2 • a) ∧
        gamma.val - β.val ∈ roots (T := T_K) (G := G_K) j_K := ⟨β, gamma, hβ, hgamma, hdiff⟩
    obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec.choose_spec
    have he := mu_eq_of_lifts B hH P hj hjc hβ hgamma h₁ h₂ hdiff h₃
    rw [hwa]
    simp only [c, dite_eq_left hex, he]

open Classical in
private def jumpStep (a : characterLattice B.S) (β : Φ) : ℝ :=
  if 2 • a ∈ relativeRoots B.i then step β / 2 else step β

private def HasAdjustedJumpSets (x : B.Apartment) (a : relativeRoots B.i) : Prop :=
  ∀ β ∈ fiber a.val,
    (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
      (ψ ∈ B.apartment.extendedAffineRoots ↔ ψ x ∈ valueLattice (jumpStep B hv hH P a.val β)) ∧
      (ψ ∈ B.affineRoots ↔ ψ x ∈ valueLattice (step β))) ∧
    ∀ (h2 : 2 • a.val ∈ relativeRoots B.i) (gamma : Φ), gamma ∈ fiber (2 • a.val) →
      ∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i ⟨2 • a.val, h2⟩ →
        (ψ ∈ B.affineRoots ↔ ψ x ∈ unitaryDoubleJumpLattice (step β) (step gamma))

local notation "o" => B.chevalleyPoint hv hH P hj hjc
local notation "q" => (rootAnnihilator B.i).mkQ

private theorem affine_eval_vadd (x : B.Apartment) (a : relativeRoots B.i) (w : V B.S)
    {ψ : B.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ.linear = rootForm B.i a) :
    ψ (q w +ᵥ x) = eval B.S a.val w + ψ x := by
  rw [AffineMap.map_vadd, hψ]
  rfl

private theorem simple_adjusted_jumps {w : V B.S} (hw : IsChevalleyAdjustment B hH P hj w)
    (t : P.pinning.base.support) (a : relativeRoots B.i) (ht : P.simpleRoot t ∈ fiber a.val)
    (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i) :
    HasAdjustedJumpSets B hv hH P hj (q (-w) +ᵥ o) a := by
  classical
  intro β hβ
  by_cases h2 : 2 • a.val ∈ relativeRoots B.i
  · obtain ⟨base, pair, hbase, hpair, hdiff, hunitary⟩ :=
      B.exists_unitaryChevalleyJumps_of_simpleRoot hv hH P hj hjc splitRelativeRootGroupProduct
        adjacentSimpleRootSpecialLinear t a ht ha h2
    have hwa := (hw t a.val ht).2 base pair hbase hpair hdiff
    have hstep := step_eq_of_lifts B hv hH P hj hjc hbase hβ
    refine ⟨fun ψ hψ => ?_, fun h2' gamma hgamma ψ hψ => ?_⟩
    · have hshift : ψ (q (-w) +ᵥ o) = ψ o - μ base pair / 2 := by
        rw [affine_eval_vadd B o a (-w) hψ, map_neg, hwa]
        ring
      rw [jumpStep, ite_eq_left h2, hstep, hshift]
      exact hunitary.1 ψ hψ
    · have hstep' := step_eq_of_lifts B hv hH P hj hjc hpair hgamma
      have hshift : ψ (q (-w) +ᵥ o) = ψ o - μ base pair := by
        rw [affine_eval_vadd B o ⟨2 • a.val, h2'⟩ (-w) hψ, map_neg, eval_nsmul_char, hwa]
        push_cast
        ring
      rw [hstep, hstep', hshift]
      exact hunitary.2 ψ hψ
  · have hstep := step_eq_of_lifts B hv hH P hj hjc ht hβ
    have hwa := (hw t a.val ht).1 h2
    refine ⟨fun ψ hψ => ?_, fun h => (h2 h).elim⟩
    have hshift : ψ (q (-w) +ᵥ o) = ψ o := by
      rw [affine_eval_vadd B o a (-w) hψ, map_neg, hwa, neg_zero, zero_add]
    rw [jumpStep, ite_eq_right h2, hstep, hshift]
    exact B.rootFieldChevalleyJumps_of_simpleRoot hv hH P hj hjc splitRelativeRootGroupProduct
      t a ht ha h2 ψ hψ

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional k K] [IsGalois k K] in
include hjc in
private theorem exists_weyl_lift (n : normalizerPoints B.i) {a : characterLattice B.S}
    {β : Φ} (hβ : β ∈ fiber a) :
    ∃ β' ∈ fiber (weylAction B.i n a), F β' = F β := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left :=
    P.isMaximalTorus_baseChange.2.1.mono
  let nK : normalizerPoints (T := T_K) j_K :=
    B.splitNormalizerExtend (K := K) P.inclusion hjc hj n
  let act := weylAction (T := T_K) j_K nK
  have hroot : act β.val ∈ roots (T := T_K) (G := G_K) j_K :=
    (weylAction_mem_roots_iff («R» := CommRingCat.of K) (T := T_K) (G := G_K)
      (i := j_K) nK β.val).mpr β.property
  let β' : Φ := ⟨_, hroot⟩
  refine ⟨β', ?_, ?_⟩
  · let fK := (CommGroupScheme.baseChange b).map f
    let iK := (GroupScheme.baseChange b).map B.i
    let : Mono (iK : ((CommGroupScheme.baseChange b).obj B.S).toGrp ⟶ G_K).hom.hom.left := by
      let : Mono B.i.hom.hom := Over.mono_of_mono_left _
      change Mono ((Over.pullback b).map B.i.hom.hom).left
      infer_instance
    have hcomp : CommGroupScheme.groupHom fK ≫ j_K = iK := by
      change (GroupScheme.baseChange b).map (CommGroupScheme.groupHom f) ≫
        (GroupScheme.baseChange b).map P.inclusion = _
      rw [← Functor.map_comp]
      exact congrArg ((GroupScheme.baseChange b).map) (torusCentralizerFactor_comp B.i hj)
    have hsquare (j : ((CommGroupScheme.baseChange b).obj B.S).toGrp ⟶ G_K)
        [Mono j.hom.hom.left] (hj' : CommGroupScheme.groupHom fK ≫ j_K = j)
        (m : normalizerPoints j) (hm : (m : rationalPoints G_K) = nK.val) :
        fK ≫ β'.val = weylAction j m (fK ≫ β.val) := by
      subst j
      exact commonNormalizer_weylAction_comp fK m nK hm β.val
    change fK ≫ β'.val = characterLattice.baseChange b B.S (weylAction B.i n a)
    rw [characterBaseChange_weylAction B.i n,
      ← show fK ≫ β.val = characterLattice.baseChange b B.S a from hβ]
    exact hsquare iK hcomp (normalizerPointsFieldExtend (K := K) B.i n) rfl
  · apply IntermediateField.ext
    intro x
    rw [mem_rootOrbitField_iff, mem_rootOrbitField_iff]
    have hstab (σ : K ≃ₐ[k] K) :
        characterLattice.galoisRepresentation k K P.torus σ β'.val = β'.val ↔
          characterLattice.galoisRepresentation k K P.torus σ β.val = β.val := by
      have hn : normalizerGaloisAction k K P.inclusion σ nK = nK := by
        apply Subtype.ext
        rw [normalizerGaloisAction_coe, B.splitNormalizerExtend_coe,
          GaloisPointComparison.rationalConjugate_rationalExtend]
      have he := weylAction_normalizerGaloisAction k K P.inclusion σ nK β.val
      rw [hn] at he
      change characterLattice.galoisRepresentation k K P.torus σ (act β.val) = act β.val ↔ _
      rw [← he]
      exact act.injective.eq_iff
    simp only [hstab]

private def affineThrough (x : B.Apartment) (a : relativeRoots B.i) :
    B.Apartment →ᵃ[ℝ] ℝ :=
  (rootForm B.i a).toAffineMap.comp (AffineEquiv.vaddConst ℝ x).symm.toAffineMap

private theorem affineThrough_linear (x : B.Apartment) (a : relativeRoots B.i) :
    (affineThrough B x a).linear = rootForm B.i a := by
  simp [affineThrough]

private theorem affineThrough_apply (x : B.Apartment) (a : relativeRoots B.i) :
    affineThrough B x a x = 0 := by
  simp [affineThrough]

set_option maxHeartbeats 800000 in
include hjc in
private theorem adjusted_jumps_of_weyl {x : B.Apartment} (n : normalizerPoints B.i)
    (hn : n • x = x) (a : relativeRoots B.i)
    (h : HasAdjustedJumpSets B hv hH P hj x
      ⟨weylAction B.i n a.val, weylAction_mapsTo_relativeRoots B.i n a.property⟩) :
    HasAdjustedJumpSets B hv hH P hj x a := by
  classical
  let a' : relativeRoots B.i :=
    ⟨weylAction B.i n a.val, weylAction_mapsTo_relativeRoots B.i n a.property⟩
  change HasAdjustedJumpSets B hv hH P hj x a' at h
  have hmap : weylAction B.i n (2 • a.val) = 2 • a'.val := by
    rw [two_smul, two_smul]
    exact (weylAction B.i n).map_add a.val a.val
  have hdouble : 2 • a'.val ∈ relativeRoots B.i ↔ 2 • a.val ∈ relativeRoots B.i := by
    rw [← hmap]
    exact weylAction_mem_roots_iff n (2 • a.val)
  have hfix : n⁻¹ • x = x := inv_smul_eq_iff.mpr hn.symm
  have heval (ψ : B.Apartment →ᵃ[ℝ] ℝ) :
      B.apartment.conjugateAffineFunctional n ψ x = ψ x := by
    rw [B.apartment.conjugateAffineFunctional_apply, hfix]
  have hord (ψ : B.Apartment →ᵃ[ℝ] ℝ) :
      B.apartment.conjugateAffineFunctional n ψ ∈ B.affineRoots ↔ ψ ∈ B.affineRoots :=
    B.apartment.conjugateAffineFunctional_mem_affineRoots_iff n ψ
  intro β hβ
  obtain ⟨β', hβ', hF⟩ := exists_weyl_lift B P hj hjc n hβ
  have hstep : step β' = step β :=
    congrArg (fun E : IntermediateField k K => henselianValueStep hv hH E) hF
  obtain ⟨hroot, hlong⟩ := h β' hβ'
  refine ⟨fun ψ hψ => ?_, fun h2 gamma hgamma ψ hψ => ?_⟩
  · have hJ : jumpStep B hv hH P a'.val β' = jumpStep B hv hH P a.val β := by
      rw [jumpStep, jumpStep, hdouble, hstep]
    have hlin : (B.apartment.conjugateAffineFunctional n ψ).linear = rootForm B.i a' :=
      B.apartment.conjugateAffineFunctional_linear_eq_rootForm n hψ
    simpa only [B.apartment.conjugateAffineFunctional_mem_extendedAffineRoots_iff, hord,
      heval, hJ, hstep] using hroot _ hlin
  · obtain ⟨gamma', hgamma', hFg⟩ := exists_weyl_lift B P hj hjc n hgamma
    have hgamma'' : gamma' ∈ fiber (2 • a'.val) := by
      rwa [← hmap]
    have hstepg : step gamma' = step gamma :=
      congrArg (fun E : IntermediateField k K => henselianValueStep hv hH E) hFg
    have he : (⟨weylAction B.i n (2 • a.val), weylAction_mapsTo_relativeRoots B.i n h2⟩ :
        relativeRoots B.i) = ⟨2 • a'.val, hdouble.mpr h2⟩ :=
      Subtype.ext hmap
    have hlin := B.apartment.conjugateAffineFunctional_linear_eq_rootForm n hψ
    rw [he] at hlin
    simpa only [hord, heval, hstep, hstepg] using hlong (hdouble.mpr h2) gamma' hgamma'' _ hlin

private theorem hasVanishingExtendedRoot_of_adjusted_jumps {x : B.Apartment}
    {a : relativeRoots B.i} (h : HasAdjustedJumpSets B hv hH P hj x a) :
    B.HasVanishingExtendedRoot x a := by
  obtain ⟨β, hβ⟩ := fiber_nonempty B P hj a
  have hlin := affineThrough_linear B x a
  have hz := affineThrough_apply B x a
  refine ⟨_, ((h β hβ).1 _ hlin).1.mpr ?_, hlin, hz⟩
  exact ⟨0, by simp [hz]⟩

include hjc in
private theorem all_adjusted_jumps {w : V B.S} (hw : IsChevalleyAdjustment B hH P hj w)
    {ν : cocharacterLattice B.S} (hν : IsGenericCocharacter B.i ν)
    (hs : simpleRelativeRoots B.i ν = Set.range (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj))
    (a : relativeRoots B.i) (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i) :
    HasAdjustedJumpSets B hv hH P hj (q (-w) +ᵥ o) a := by
  let x := q (-w) +ᵥ o
  have hsimple (c : relativeRoots B.i) (hc : c.val ∈ simpleRelativeRoots B.i ν) :
      HasAdjustedJumpSets B hv hH P hj x c := by
    have hc' := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots
      B.isConnectedReductive B.isMaximalSplitTorus ν hc
    rw [hs] at hc
    obtain ⟨t, ht⟩ := hc
    exact simple_adjusted_jumps B hv hH P hj hjc hw t c
      ((P.simpleRoot_mem_rootRestrictionFiber_iff B hj t c.val).mpr ht) hc'
  have hx (c : relativeRoots B.i) (hc : c.val ∈ simpleRelativeRoots B.i ν) :
      B.HasVanishingExtendedRoot x c :=
    hasVanishingExtendedRoot_of_adjusted_jumps B hv hH P hj (hsimple c hc)
  obtain ⟨n, hn, hn'⟩ := B.exists_normalizer_to_simple x hν hx ⟨a.val, ha⟩
  exact adjusted_jumps_of_weyl B hv hH P hj hjc n hn a (hsimple _ hn')

private theorem hasVanishingExtendedRoot_vadd_iff {x x₀ : B.Apartment}
    {a : relativeRoots B.i} (h : HasAdjustedJumpSets B hv hH P hj x a)
    (h₀ : B.HasVanishingExtendedRoot x₀ a) (w' : V B.S) {β : Φ} (hβ : β ∈ fiber a.val) :
    B.HasVanishingExtendedRoot (q w' +ᵥ x₀) a ↔
      eval B.S a.val w' ∈ valueLattice (jumpStep B hv hH P a.val β) := by
  obtain ⟨ξ, hξ, hξlin, hξzero⟩ := h₀
  obtain ⟨m, hm⟩ := ((h β hβ).1 ξ hξlin).1.mp hξ
  have hoff (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm B.i a) :
      ψ x = ψ x₀ + ξ x := by
    have hξx := ξ.map_vadd x₀ (x -ᵥ x₀)
    rw [vsub_vadd, hξlin, hξzero, vadd_eq_add, add_zero] at hξx
    calc
      ψ x = ψ ((x -ᵥ x₀) +ᵥ x₀) := by rw [vsub_vadd]
      _ = ψ x₀ + ξ x := by rw [AffineMap.map_vadd, vadd_eq_add, hψ, hξx, add_comm]
  have hlevel (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm B.i a)
      (hzero : ψ (q w' +ᵥ x₀) = 0) :
      ψ x ∈ valueLattice (jumpStep B hv hH P a.val β) ↔
        eval B.S a.val w' ∈ valueLattice (jumpStep B hv hH P a.val β) := by
    rw [affine_eval_vadd B x₀ a w' hψ] at hzero
    have hψ₀ : ψ x₀ = -eval B.S a.val w' := by linarith only [hzero]
    rw [hoff ψ hψ, hψ₀]
    constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨m - n, ?_⟩ <;>
      dsimp only at hm hn ⊢ <;> rw [Int.cast_sub, sub_mul, hm, hn] <;> ring
  constructor
  · rintro ⟨ψ, hψ, hlin, hzero⟩
    exact (hlevel ψ hlin hzero).mp (((h β hβ).1 ψ hlin).1.mp hψ)
  · intro hm'
    let ψ := affineThrough B (q w' +ᵥ x₀) a
    have hlin : ψ.linear = rootForm B.i a := affineThrough_linear B _ a
    have hzero : ψ (q w' +ᵥ x₀) = 0 := affineThrough_apply B _ a
    exact ⟨ψ, ((h β hβ).1 ψ hlin).1.mpr ((hlevel ψ hlin hzero).mpr hm'), hlin, hzero⟩

private theorem chevalleyPoint_isSpecial {w : V B.S} (hw : IsChevalleyAdjustment B hH P hj w)
    {ν : cocharacterLattice B.S} (hν : IsGenericCocharacter B.i ν)
    (hs : simpleRelativeRoots B.i ν = Set.range (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj))
    (h : ∀ a : relativeRoots B.i, a.val ∈ RelativeRoot.indivisibleRoots B.i →
      HasAdjustedJumpSets B hv hH P hj (q (-w) +ᵥ o) a) :
    AffineRootSystem.IsSpecialPoint B.affineRoots o := by
  classical
  refine (B.isSpecialPoint_iff_simple o hν).mpr ?_
  intro a ha
  have ha' := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots
    B.isConnectedReductive B.isMaximalSplitTorus ν ha
  rw [hs] at ha
  obtain ⟨t, ht⟩ := ha
  have htf := (P.simpleRoot_mem_rootRestrictionFiber_iff B hj t a.val).mpr ht
  have hx := hasVanishingExtendedRoot_of_adjusted_jumps B hv hH P hj (h a ha')
  have ho : q w +ᵥ (q (-w) +ᵥ o) = o := by
    rw [← add_vadd, map_neg, add_neg_cancel, zero_vadd]
  rw [← ho]
  apply (hasVanishingExtendedRoot_vadd_iff B hv hH P hj (h a ha') hx w htf).mpr
  by_cases h2 : 2 • a.val ∈ relativeRoots B.i
  · obtain ⟨base, pair, hbase, hpair, hdiff, _⟩ :=
      B.exists_unitaryChevalleyJumps_of_simpleRoot hv hH P hj hjc splitRelativeRootGroupProduct
        adjacentSimpleRootSpecialLinear t a htf ha' h2
    obtain ⟨n, hn⟩ := mu_mem_of_lifts B hv hH P hj hjc hbase hpair hdiff
    have hstep := step_eq_of_lifts B hv hH P hj hjc htf hbase
    rw [jumpStep, ite_eq_left h2, ← hstep, (hw t a.val htf).2 base pair hbase hpair hdiff]
    refine ⟨n, ?_⟩
    rw [← hn]
    ring
  · rw [(hw t a.val htf).1 h2]
    exact ⟨0, by simp⟩

private theorem hasVanishingExtendedRoot_vadd_iff_forall {x x₀ : B.Apartment}
    {a : relativeRoots B.i} (h : HasAdjustedJumpSets B hv hH P hj x a)
    (h₀ : B.HasVanishingExtendedRoot x₀ a) (w' : V B.S) :
    B.HasVanishingExtendedRoot (q w' +ᵥ x₀) a ↔
      ∀ β ∈ fiber a.val, eval B.S a.val w' ∈ valueLattice (jumpStep B hv hH P a.val β) := by
  constructor
  · intro hz β hβ
    exact (hasVanishingExtendedRoot_vadd_iff B hv hH P hj h h₀ w' hβ).mp hz
  · intro hz
    obtain ⟨β, hβ⟩ := fiber_nonempty B P hj a
    exact (hasVanishingExtendedRoot_vadd_iff B hv hH P hj h h₀ w' hβ).mpr (hz β hβ)

end RootFields

private theorem mem_unitaryDoubleJumpLattice_iff (rootStep baseStep r : ℝ) :
    r ∈ unitaryDoubleJumpLattice rootStep baseStep ↔
      if baseStep = rootStep then ∃ n : ℤ, r = n * rootStep
      else ∃ n : ℤ, r = (2 * n + 1) * rootStep := by
  by_cases he : baseStep = rootStep
  · rw [unitaryDoubleJumpLattice, ite_eq_left he, ite_eq_left he]
    simp only [valueLattice, Set.mem_range, eq_comm]
  · rw [unitaryDoubleJumpLattice, ite_eq_right he, ite_eq_right he]
    simp only [Set.mem_range, eq_comm]

set_option maxHeartbeats 1000000 in
/-- The jump sets at the adjusted quasi-split Chevalley point and the tests for
specialness from either Chevalley origin. -/
theorem quasiSplitAdjustedChevalleyJumps : QuasiSplitAdjustedChevalleyJumpsStatement.{u} := by
  classical
  intro k K _ _ _ _ _ G _ v hv hH B P hj hjc
  change (∃ w, IsChevalleyAdjustment B hH P hj w) ∧ _
  refine ⟨exists_chevalleyAdjustment B hH P hj hjc, ?_⟩
  intro w hw
  change IsChevalleyAdjustment B hH P hj w at hw
  obtain ⟨ν, hν, hs⟩ := P.exists_simpleRelativeRoots_eq_range_simpleRestriction B hj hjc
  let o := B.chevalleyPoint hv hH P hj hjc
  let q := (rootAnnihilator B.i).mkQ
  let o' := q (-w) +ᵥ o
  let f : B.S ⟶ P.torus := Additive.ofMul (torusCentralizerFactor B.i hj)
  have hjumps (a : relativeRoots B.i) (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i) :
      HasAdjustedJumpSets B hv hH P hj o' a :=
    all_adjusted_jumps B hv hH P hj hjc hw hν hs a ha
  constructor
  · intro a β hβ ha
    obtain ⟨hroot, hlong⟩ := hjumps a ((B.mem_indivisibleRoots_iff_no_half a).mpr ha) β hβ
    refine ⟨fun ψ hψ => ?_, fun h2 gamma hgamma ψ hψ => ?_⟩
    · simpa only [jumpStep, valueLattice, Set.mem_range, eq_comm] using hroot ψ hψ
    · exact (hlong h2 gamma hgamma ψ hψ).trans (mem_unitaryDoubleJumpLattice_iff _ _ _)
  · have ho := chevalleyPoint_isSpecial B hv hH P hj hjc hw hν hs hjumps
    have ho' : AffineRootSystem.IsSpecialPoint B.affineRoots o' :=
      (B.isSpecialPoint_iff_indivisible o').mpr fun a ha =>
        hasVanishingExtendedRoot_of_adjusted_jumps B hv hH P hj (hjumps a ha)
    intro x₀ hx₀ w'
    have hx₀special : AffineRootSystem.IsSpecialPoint B.affineRoots x₀ := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₀
      rcases hx₀ with rfl | rfl
      · exact ho
      · exact ho'
    have htest (a : relativeRoots B.i) (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i) :
        B.HasVanishingExtendedRoot (q w' +ᵥ x₀) a ↔
          ∀ β ∈ rootRestrictionFiber k K P.inclusion f a.val,
            ∃ n : ℤ, eval B.S a.val w' = n * jumpStep B hv hH P a.val β := by
      have hzero := (B.isSpecialPoint_iff_indivisible x₀).mp hx₀special a ha
      simpa only [valueLattice, Set.mem_range, eq_comm] using
        hasVanishingExtendedRoot_vadd_iff_forall B hv hH P hj (hjumps a ha) hzero w'
    constructor
    · rw [B.isSpecialPoint_iff_indivisible]
      constructor
      · intro h a ha hhalf
        let ar : relativeRoots B.i := ⟨a, ha⟩
        have hi := (B.mem_indivisibleRoots_iff_no_half ar).mpr hhalf
        exact (htest ar hi).mp (h ar hi)
      · intro h a ha
        exact (htest a ha).mpr (h a.val a.property ((B.mem_indivisibleRoots_iff_no_half a).mp ha))
    · rw [B.isSpecialPoint_iff_simple _ hν]
      constructor
      · intro h t a ht
        have ha : a ∈ simpleRelativeRoots B.i ν := by
          rw [hs]
          exact ⟨t, (P.simpleRoot_mem_rootRestrictionFiber_iff B hj t a).mp ht⟩
        have hi := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots
          B.isConnectedReductive B.isMaximalSplitTorus ν ha
        exact (htest ⟨a, hi.1⟩ hi).mp (h ⟨a, hi.1⟩ ha)
      · intro h a ha
        have hi := ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots
          B.isConnectedReductive B.isMaximalSplitTorus ν ha
        rw [hs] at ha
        obtain ⟨t, ht⟩ := ha
        have htf := (P.simpleRoot_mem_rootRestrictionFiber_iff B hj t a.val).mpr ht
        exact (htest a hi).mpr (h t a.val htf)

end Langlands.Geometry.Building

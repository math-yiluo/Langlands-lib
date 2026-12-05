import Langlands.Geometry.Building.ChevalleyPinningTranslation
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Rational.SimpleRootFiberPinning
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.Geometry.Building.QuasiSplitAdjointTorusLatticeProof

/-! # Relative simple roots of a compatible pinning -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Geometry.Building

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

open SimpleRootFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "f" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "hS" => B.isMaximalSplitTorus.isSplitSubtorus.1
local notation "res" => restrictCharacter k K f hS

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

theorem simpleRoot_mem_rootRestrictionFiber_iff
    (t : P.pinning.base.support) (a : characterLattice B.S) :
    P.simpleRoot t ∈ rootRestrictionFiber k K P.inclusion f a ↔
      QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t = a :=
  (restrictCharacter_eq_iff k K f hS _ _).symm

variable (hjc : IsClosedSubgroup P.inclusion)

include hjc in
private theorem largestSplitSubtorus_centralizerFactor :
    IsLargestSplitSubtorus (CommGroupScheme.groupHom f) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : IsAffine P.torus.toGrp.X.left := isAffine_of_isAffineHom P.torus.toGrp.X.hom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ P.inclusion) := by
    rw [hcomp]
    exact B.isMaximalSplitTorus
  exact (hf.of_comp hjc).isLargestSplitSubtorus

variable [FiniteDimensional k K] [IsGalois k K]

set_option maxHeartbeats 650000 in
include hjc in
private theorem exists_scaledPairings_simpleRestriction (c : P.pinning.base.support → ℤ)
    (hc : ∀ (σ : K ≃ₐ[k] K) t, c (P.action σ t) = c t) :
    ∃ d : ℤ, 0 < d ∧ ∃ ν : cocharacterLattice B.S,
      ∀ t, latticePairing B.S (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t) ν = d * c t := by
  classical
  let : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  obtain ⟨d, hd, lambda, hlambda⟩ := P.pinning.isSplitTorus.exists_scaled_pairings
    (fun t : P.pinning.base.support => P.pinning.rootDatum.root t)
    P.pinning.linearIndependent_toRat_simpleRoot c
  let lambdaK := cocharacterLattice.congr P.torusIso lambda
  have hK (t : P.pinning.base.support) :
      latticePairing T_K (P.simpleRoot t).val lambdaK = d * c t := by
    rw [show (P.simpleRoot t).val =
      characterLattice.congr P.torusIso (P.pinning.rootDatum.root t) from rfl,
      latticePairing_congr]
    exact hlambda t
  let lambda₀ := CocharacterAveraging.descendedOrbitSum k K P.torus lambdaK
  obtain ⟨g, hg, _⟩ := (P.largestSplitSubtorus_centralizerFactor B hj hjc).2
    (Gm (Spec (CommRingCat.of k))) (CommGroupScheme.groupHom lambda₀) isSplitTorus_gm
  let ν : cocharacterLattice B.S := Additive.ofMul g
  have hν : ν ≫ f = lambda₀ := congrArg Additive.ofMul hg
  refine ⟨(Fintype.card (K ≃ₐ[k] K) : ℤ) * d, mul_pos (by exact_mod_cast Fintype.card_pos) hd,
    ν, fun t => ?_⟩
  change latticePairing B.S (res (P.simpleRoot t).val) ν = _
  rw [← restrictCharacter_pairing k K f hS, hν, CocharacterAveraging.baseChange_descendedOrbitSum]
  simp only [CocharacterAveraging.galoisOrbitSum, CocharacterAveraging.orbitSum, map_sum]
  rw [Finset.sum_congr rfl fun σ _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_assoc]
  rw [latticePairing_galoisRepresentation_right]
  change latticePairing T_K
    (characterLattice.galoisRepresentation k K P.torus σ⁻¹
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root t))) lambdaK = _
  rw [← P.action_root σ⁻¹ t]
  exact (hK (P.action σ⁻¹ t)).trans (congrArg (d * ·) (hc σ⁻¹ t))

set_option maxHeartbeats 650000 in
include hjc in
/-- Prescribed values on the distinct simple restrictions are realized by a real
cocharacter of the maximal split torus. -/
theorem exists_eval_simpleRestriction (c : characterLattice B.S → ℝ) :
    ∃ w : V B.S, ∀ t, eval B.S (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t) w = c (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t) := by
  classical
  let Δ := Set.range (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj)
  let : Fintype Δ := (Set.finite_range _).fintype
  have hν (a : Δ) := P.exists_scaledPairings_simpleRestriction B hj hjc
    (fun t => if QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t = a.val then 1 else 0)
    (fun σ t => by rw [QuasiSplitAdjointTorusLattice.simpleRestriction_action B P hj σ t])
  choose d hd ν hν using hν
  refine ⟨∑ a : Δ, (c a.val / (d a : ℝ)) ⊗ₜ[ℤ] ν a, fun t => ?_⟩
  let a₀ : Δ := ⟨QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t, Set.mem_range_self t⟩
  rw [map_sum, Finset.sum_eq_single a₀]
  · rw [eval_tmul, hν, ite_eq_left rfl, mul_one]
    exact div_mul_cancel₀ _ (by exact_mod_cast (hd a₀).ne')
  · intro a _ ha
    have hne : QuasiSplitAdjointTorusLattice.simpleRestriction B P hj t ≠ a.val := fun h => ha (Subtype.ext h.symm)
    rw [eval_tmul, hν, ite_eq_right hne]
    simp
  · exact fun h => (h (Finset.mem_univ _)).elim

set_option maxHeartbeats 1000000 in
include hjc in
/-- A generic cocharacter can be chosen so that its relative simple roots are
exactly the restrictions of the simple roots of the supplied pinning. -/
theorem exists_simpleRelativeRoots_eq_range_simpleRestriction :
    ∃ ν : cocharacterLattice B.S, IsGenericCocharacter B.i ν ∧
      simpleRelativeRoots B.i ν = Set.range (QuasiSplitAdjointTorusLattice.simpleRestriction B P hj) := by
  classical
  let p := P.pinning
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ P.inclusion) :=
    hcomp.symm ▸ B.isMaximalSplitTorus
  have hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := hcomp.symm ▸ hj
  have hR := ChevalleyOrigin.isRootDatumOf_transport P
  let r : characterLattice p.torus →+ characterLattice B.S :=
    (res).comp (characterLattice.congr P.torusIso).toAddMonoidHom
  have hr (m : p.rootIndex) : r (p.rootDatum.root m) ∈ relativeRoots B.i := by
    rw [← hcomp]
    exact restrictCharacter_root_mem k K f P.inclusion hR hf hcent P.isSplitTorus_baseChange m
  have hrep {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
      ∃ m : p.rootIndex, r (p.rootDatum.root m) = a := by
    rw [← hcomp] at ha
    obtain ⟨_, χ, hχ, hχa⟩ :=
      (mem_roots_iff_exists_splittingField_restriction hS P.isSplitTorus_baseChange f P.inclusion
        a).mp ha
    rw [← hR.2.1] at hχ
    obtain ⟨m, rfl⟩ := hχ
    exact ⟨m, (restrictCharacter_eq_iff k K f hS _ _).mpr hχa⟩
  obtain ⟨d, hd, ν, hν⟩ := P.exists_scaledPairings_simpleRestriction B hj hjc (fun _ => 1)
    (fun _ _ => rfl)
  have hpair (m : p.rootIndex) :
      latticePairing B.S (r (p.rootDatum.root m)) ν = d * p.base.height m := by
    obtain ⟨coeff, _, _, hcoeff⟩ := p.base.exists_root_eq_sum_int m
    rw [RootPairing.Base.height_eq_sum hcoeff, hcoeff, map_sum, map_sum, LinearMap.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    have h := hν ⟨s, hs⟩
    change latticePairing B.S (r (p.rootDatum.root s)) ν = d * 1 at h
    rw [h, mul_one, mul_comm]
  have hpos (m : p.rootIndex) (hm : p.base.IsPos m) :
      r (p.rootDatum.root m) ∈ positiveRelativeRoots B.i ν :=
    ⟨hr m, by rw [hpair]; exact mul_pos hd hm⟩
  refine ⟨ν, ?_, Set.ext fun a => ?_⟩
  · intro a ha
    obtain ⟨m, rfl⟩ := hrep ha
    rw [hpair]
    exact mul_ne_zero hd.ne' (p.base.height_ne_zero m)
  · constructor
    · intro ha
      obtain ⟨m, rfl⟩ := hrep ha.1.1
      have h : p.base.IsPos m := by
        have hm := ha.1.2
        rw [hpair] at hm
        exact pos_of_mul_pos_right hm hd.le
      have hs : p.base.IsPos m ∧
          (r (p.rootDatum.root m) ∈ simpleRelativeRoots B.i ν → m ∈ p.base.support) := by
        apply h.induction_on_add
        · intro s hs
          exact ⟨p.base.isPos_of_mem_support hs, fun _ => hs⟩
        · intro s t m hm hs ht
          refine ⟨hs.1.add (p.base.isPos_of_mem_support ht) hm, fun hsimple => ?_⟩
          exact (hsimple.2 ⟨_, hpos s hs.1, _, hpos t (p.base.isPos_of_mem_support ht),
            by rw [hm, map_add]⟩).elim
      exact ⟨⟨m, hs.2 ha⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨hpos t.val (p.base.isPos_of_mem_support t.property), ?_⟩
      rintro ⟨a₁, h₁, a₂, h₂, hadd⟩
      obtain ⟨m₁, hm₁⟩ := hrep h₁.1
      obtain ⟨m₂, hm₂⟩ := hrep h₂.1
      have hlower (m : p.rootIndex) {a : characterLattice B.S}
          (hm : r (p.rootDatum.root m) = a) (ha : 0 < latticePairing B.S a ν) :
          d ≤ latticePairing B.S a ν := by
        rw [← hm, hpair] at ha ⊢
        have hh : 0 < p.base.height m := pos_of_mul_pos_right ha hd.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ p.base.height m by omega)
          hd.le
      have h₁' := hlower m₁ hm₁ h₁.2
      have h₂' := hlower m₂ hm₂ h₂.2
      have ht := hν t
      rw [hadd, map_add, LinearMap.add_apply, mul_one] at ht
      omega

end Langlands.GroupScheme.GaloisCompatiblePinningData

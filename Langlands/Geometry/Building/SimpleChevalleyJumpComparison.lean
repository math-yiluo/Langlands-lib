import Langlands.Geometry.Building.ChevalleyPinningTranslation
import Langlands.Geometry.Building.UnitaryChevalleyFiberJumps

/-! # Unitary jumps at the Chevalley point of a compatible pinning -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.FieldTheory
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

private theorem add_int_mul_mem_valueLattice_iff (c r : ℝ) (n : ℤ) :
    r + (n : ℝ) * c ∈ valueLattice c ↔ r ∈ valueLattice c := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m - n, by push_cast; linear_combination hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + n, by push_cast; linear_combination hm⟩

private theorem add_even_mul_mem_unitaryDoubleJumpLattice_iff (c d r : ℝ) (n : ℤ) :
    r + 2 * (n : ℝ) * c ∈ unitaryDoubleJumpLattice c d ↔
      r ∈ unitaryDoubleJumpLattice c d := by
  unfold unitaryDoubleJumpLattice
  split
  · simpa only [Int.cast_mul, Int.cast_ofNat] using
      add_int_mul_mem_valueLattice_iff c r (2 * n)
  · constructor
    · rintro ⟨m, hm⟩
      exact ⟨m - n, by push_cast; linear_combination hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + n, by push_cast; linear_combination hm⟩

namespace IntegerValuationBuildingData

section JumpSets

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)

/-- The extended and ordinary levels in direction `a` and the ordinary levels in
direction `2a`, with a trace-one correction and two root-field steps. -/
def HasUnitaryJumpSets (a : relativeRoots B.i) (h2 : 2 • a.val ∈ relativeRoots B.i)
    (x : B.Apartment) (correction rootStep doubleStep : ℝ) : Prop :=
  (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
    (ψ ∈ B.apartment.extendedAffineRoots ↔
      ψ x - correction / 2 ∈ valueLattice (rootStep / 2)) ∧
    (ψ ∈ B.affineRoots ↔ ψ x - correction / 2 ∈ valueLattice rootStep)) ∧
  (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i ⟨2 • a.val, h2⟩ →
    (ψ ∈ B.affineRoots ↔ ψ x - correction ∈ unitaryDoubleJumpLattice rootStep doubleStep))

end JumpSets

open SimpleRootFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "bK" => algebraBaseMap k K
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) P.inclusion
local notation "Φ" => roots (T := T_K) (G := G_K) j_K
local notation "f" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "F" => rootOrbitField k K P.inclusion

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

attribute [local instance] rootsGaloisAction

set_option maxHeartbeats 1800000 in
/-- In a multipliable indivisible direction lifting to a simple root of the pinning,
subtracting the trace-one correction from the levels at its Chevalley point gives
the unitary root-field lattices. -/
theorem exists_unitaryChevalleyJumps_of_simpleRoot
    (hProd : SplitRelativeRootGroupProductStatement.{u})
    (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})
    (t : P.pinning.base.support) (a : relativeRoots B.i)
    (ht : P.simpleRoot t ∈ rootRestrictionFiber k K P.inclusion f a.val)
    (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i)
    (h2 : 2 • a.val ∈ relativeRoots B.i) :
    ∃ (base pair : Φ),
      base ∈ rootRestrictionFiber k K P.inclusion f a.val ∧
      pair ∈ rootRestrictionFiber k K P.inclusion f (2 • a.val) ∧ pair.val - base.val ∈
        roots (T := T_K) (G := G_K) j_K ∧
      B.HasUnitaryJumpSets a h2 (B.chevalleyPoint hv hH P hj hjc)
        (rootFieldMu P.inclusion hH base pair) (henselianValueStep hv hH (F base))
        (henselianValueStep hv hH (F pair)) := by
  let j := P.inclusion
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ j = B.i := torusCentralizerFactor_comp B.i hj
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j) :=
    hcomp.symm ▸ B.isMaximalSplitTorus
  have hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j :=
    hcomp.symm ▸ hj
  have hT := P.isSplitTorus_baseChange
  have hi := P.isMaximalTorus_baseChange
  have hGK : IsConnectedReductive G_K :=
    B.isConnectedReductive.baseChange_of_algebraicExtension (K := K)
  let : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left := hi.2.1.mono
  let : Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left := hf.isSplitSubtorus.mono
  obtain ⟨J, hJ, R, hR, hred⟩ := rootDatumExistence K G_K hGK T_K hT j_K hi
  let : Finite J := hJ
  let : R.IsReduced := hred
  have hRoot : HasRelativeRootSystem (CommGroupScheme.groupHom f ≫ j) :=
    ArthurRelative.hasRelativeRootSystem B.isConnectedReductive hf
  have haInd : a.val ∈ RelativeRoot.indivisibleRoots (CommGroupScheme.groupHom f ≫ j) :=
    hcomp.symm ▸ ha
  have h2a : 2 • a.val ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j) := hcomp.symm ▸ h2
  obtain ⟨ν, hν, haν⟩ := RelativeRoot.exists_isGenericCocharacter_mem_simpleRelativeRoots
    (CommGroupScheme.groupHom f ≫ j) hRoot hf.1.1 haInd
  let Q := fiberPinning k K f j hR hf hcent hT ν hν hGK hi
  obtain ⟨s, hs⟩ : (P.simpleRoot t).val ∈ Set.range R.root := by
    rw [hR.2.1]
    exact (P.simpleRoot t).property
  have hfs : restrictCharacter k K f hf.1.1 (R.root s) = a.val := by
    rw [restrictCharacter_eq_iff, hs]
    exact ht
  obtain ⟨q, _, hq⟩ := exists_mem_fiberSet k K f j hR hf hcent hT ν hν hGK hi haν s hfs
  have hqeq : (Q.simpleRoot q).val = (P.simpleRoot t).val := by
    change characterLattice.congr (Iso.refl _) (R.root q.val) = (P.simpleRoot t).val
    simpa only [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp, hq] using hs
  let base := baseRoot k K f j hR hf hcent hT ν hν hGK hi haν
  let pair := pairRoot k K f j hR hf hcent hT ν hν hGK hi hjc haν h2a
  let p := basePoint k K f j hR hf hcent hT ν hν hGK hi haν
  let p' := partner k K f j hR hf hcent hT ν hν hGK hi p
  have hp := basePoint_mem k K f j hR hf hcent hT ν hν hGK hi haν
  have hp' := partner_mem k K f j hR hf hcent hT ν hν hGK hi hjc haν h2a hp
  have hbase : base ∈ rootRestrictionFiber k K j f a.val :=
    rootOf_mem_restrictionFiber k K f j hR hf hcent hT ν hν hGK hi p hp
  have hpair : pair ∈ rootRestrictionFiber k K j f (2 • a.val) := by
    apply (restrictCharacter_eq_iff k K f hf.1.1 _ _).mp
    change restrictCharacter k K f hf.1.1 (R.root p.val + R.root p'.val) = 2 • a.val
    rw [map_add, show restrictCharacter k K f hf.1.1 (R.root p.val) = a.val from hp,
      show restrictCharacter k K f hf.1.1 (R.root p'.val) = a.val from hp', two_nsmul]
  have hdifference : pair.val - base.val ∈ roots (T := T_K) (G := G_K) j_K := by
    change R.root p.val + R.root p'.val - R.root p.val ∈ _
    rw [add_sub_cancel_left]
    exact root_mem_roots k K j hR p'.val
  have htOrbit : P.simpleRoot t ∈ MulAction.orbit (K ≃ₐ[k] K) base := by
    rw [baseRoot_orbit k K f j hR hf hcent hT ν hν hGK hi hjc haν]
    exact ht
  obtain ⟨σ, hσ⟩ := htOrbit
  have hstep : henselianValueStep hv hH (F (P.simpleRoot t)) =
      henselianValueStep hv hH (F base) := hσ ▸
    henselianValueStep_rootOrbitField_smul j hH hv σ base
  obtain ⟨w, hw, hwa⟩ := P.exists_chevalleyPoint_vadd_and_mem_valueLattice hv hH B
    Q rfl (by rfl) hj hj hjc hjc t q (by exact hqeq) a.val ht
  rw [hstep] at hwa
  obtain ⟨n, hn⟩ := hwa
  have jumps := unitaryChevalleyFiberJumps (B := B) k K f j hR hf hcent hT ν hν hGK hi
    hjc haν h2a hv hH hcomp hProd hAdj a rfl h2
  let x := B.chevalleyPoint hv hH P hj hjc
  let correction := rootFieldMu j hH base pair
  let c := henselianValueStep hv hH (F base)
  let d := henselianValueStep hv hH (F pair)
  change (n : ℝ) * c = eval B.S a.val w at hn
  refine ⟨base, pair, hbase, hpair, hdifference, ?_⟩
  unfold HasUnitaryJumpSets
  constructor
  · intro ψ hψ
    obtain ⟨hExtended, hOrdinary⟩ := jumps.1 ψ hψ
    have hshift :
        ψ (B.chevalleyPoint hv hH Q hj hjc) - correction / 2 =
          ψ x - correction / 2 + (n : ℝ) * c := by
      rw [hw, AffineMap.map_vadd, hψ]
      change eval B.S a.val w + ψ x - correction / 2 = _
      rw [← hn]
      ring
    change (ψ ∈ B.apartment.extendedAffineRoots ↔
        ψ (B.chevalleyPoint hv hH Q hj hjc) - correction / 2 ∈ valueLattice (c / 2)) at hExtended
    change (ψ ∈ B.affineRoots ↔
        ψ (B.chevalleyPoint hv hH Q hj hjc) - correction / 2 ∈ valueLattice c) at hOrdinary
    rw [hshift] at hExtended hOrdinary
    have hhalf : ((2 * n : ℤ) : ℝ) * (c / 2) = (n : ℝ) * c := by push_cast; ring
    refine ⟨hExtended.trans ?_, hOrdinary.trans (add_int_mul_mem_valueLattice_iff _ _ _)⟩
    rw [← hhalf]
    exact add_int_mul_mem_valueLattice_iff _ _ _
  · intro ψ hψ
    have hDouble := jumps.2 ψ hψ
    have hshift :
        ψ (B.chevalleyPoint hv hH Q hj hjc) - correction =
          ψ x - correction + 2 * (n : ℝ) * c := by
      rw [hw, AffineMap.map_vadd, hψ]
      change eval B.S (2 • a.val) w + ψ x - correction = _
      rw [eval_nsmul_char, ← hn]
      ring
    change (ψ ∈ B.affineRoots ↔
        ψ (B.chevalleyPoint hv hH Q hj hjc) - correction ∈ unitaryDoubleJumpLattice c d) at hDouble
    rw [hshift] at hDouble
    exact hDouble.trans (add_even_mul_mem_unitaryDoubleJumpLattice_iff _ _ _ _)

end IntegerValuationBuildingData

end Langlands.Geometry.Building

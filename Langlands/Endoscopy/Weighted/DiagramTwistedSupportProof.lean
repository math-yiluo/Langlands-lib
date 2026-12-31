import Langlands.Endoscopy.Weighted.DiagramCycleDifferential
import Langlands.GroupScheme.Lie.RootOrbitRelativeWeights
import Langlands.GroupScheme.Reductive.TitsKernelIndexData

/-! # Signed fixed tangent weights of a translated pinned automorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo.Local GaloisPointComparison
  RealTorusSpace Function DiagramRootCycle
open scoped CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 160000

namespace DiagramTwistedSupport
section Components

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq J]
  (q : J → Submodule K V) (hq : DirectSum.IsInternal q)
  (f : I → J) (hf : Injective f) (τ : Equiv.Perm I) (A : Module.End K V)
  (hA : ∀ i w, w ∈ q (f i) → ∀ n : ℕ, (A ^ n) w ∈ q (f ((τ ^ n) i)))

include hq hf hA in
private theorem fixed_component [Finite I] (B : Set I) {v : V} (hv : v ∈ ⨆ i : B, q (f i.val))
    (h0 : v ≠ 0) (he : A v = v) : ∃ i ∈ B, ∃ w ∈ q (f i), w ≠ 0 ∧
      (A ^ minimalPeriod τ i) w = w := by
  let := Fintype.ofFinite B
  have hs := Langlands.LinearAlgebra.sum_weightComponentProjection_of_mem q hq
    (fun i : B => f i.val) (hf.comp Subtype.val_injective) hv
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne h0)
  let π := weightComponentProjection q hq (f i.val)
  let n := minimalPeriod τ i.val
  refine ⟨i.val,i.property,π v,Langlands.LinearAlgebra.weightComponentProjection_mem q hq _ _,hi,?_⟩
  have hc : (A ^ n) (π v) = π ((A ^ n) v) := by
    refine Submodule.iSup_induction (fun j : B => q (f j.val))
      (motive := fun w => (A ^ n) (π w) = π ((A ^ n) w)) hv ?_ ?_ ?_
    · intro j w hw
      have h := hA _ _ hw n
      have hfix : (τ ^ n) i.val = i.val := isPeriodicPt_minimalPeriod τ i.val
      by_cases hj : j.val = i.val
      · rw [hj] at hw h
        rw [hfix] at h
        rw [show π w = w from weightComponentProjection_of_mem q hq _ hw]
        exact (weightComponentProjection_of_mem q hq _ h).symm
      · have hn : (τ ^ n) j.val ≠ i.val := fun e => hj ((τ ^ n).injective (e.trans hfix.symm))
        rw [show π w = 0 from weightComponentProjection_of_mem_ne q hq _ hw (hf.ne hj),map_zero]
        exact (weightComponentProjection_of_mem_ne q hq _ h (hf.ne hn)).symm
    · simp only [map_zero]
    · intro x y hx hy
      simp only [map_add,hx,hy]
  exact hc.trans (congrArg π ((Module.End.pow_apply A n v).trans (iterate_fixed he n)))

include hq hf hA in
private theorem orbit_sum_ne_zero [Finite I] (i : I) {v : V} (hv : v ∈ q (f i)) (h0 : v ≠ 0) :
    ∑ k ∈ Finset.range (minimalPeriod τ i), (A ^ k) v ≠ 0 := by
  have hd := minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts i)
  intro h
  apply h0
  have hh := congrArg (weightComponentProjection q hq (f i)) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)] at hh
  · rw [pow_zero,Module.End.one_apply,weightComponentProjection_of_mem q hq _ hv] at hh
    exact hh
  · intro k hk hk0
    exact weightComponentProjection_of_mem_ne q hq _ (hA i v hv k) (hf.ne fun e => hk0
      (IsPeriodicPt.eq_zero_of_lt_minimalPeriod (show IsPeriodicPt τ k i from e)
        (Finset.mem_range.mp hk)))

private theorem fixed_sum {v : V} {d : ℕ} (he : (A ^ d) v = v) :
    A (∑ k ∈ Finset.range d, (A ^ k) v) = ∑ k ∈ Finset.range d, (A ^ k) v := by
  let u := fun k : ℕ => (A ^ k) v
  have h := (Finset.sum_range_succ' u d).symm.trans (Finset.sum_range_succ u d)
  have hd : u d = u 0 := he.trans (by simp [u])
  rw [hd] at h
  rw [map_sum]
  exact (Finset.sum_congr rfl fun k _ => show A ((A ^ k) v) = u (k + 1) by
    rw [show u (k + 1) = (A ^ (k+1)) v from rfl,pow_succ',Module.End.mul_apply]).trans
    (add_right_cancel h)

end Components

variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} (C : DiagramRootCycle (datumOfPinning p))
  (σ : p.Iso p) (hσ : ∀ x, C.θ.coweightEquiv.symm x = x ≫ σ.torusIso.hom)
  {S : CommGroupScheme (Spec (CommRingCat.of K))} (hS : IsSplitTorus S.toGrp) (j : S ⟶ p.torus)
  (hj : ∀ x, x ∈ LinearMap.range (cocharacterMapInt j) ↔ C.θ.coweightEquiv.symm x = x)
  (u : rationalPoints p.torus.toGrp)

include hσ in
private theorem power_mem (i : p.rootIndex) (v : Additive (lieKernel G K))
    (hv : v ∈ weightSpace p.inclusion (p.rootDatum.root i)) (n : ℕ) :
    (translated σ u ^ n) v ∈ weightSpace p.inclusion (p.rootDatum.root ((C.perm ^ n) i)) := by
  by_cases h0 : v = 0
  · rw [h0,map_zero]
    exact Submodule.zero_mem _
  have h : v ∈ line p i := ⟨hv,h0⟩
  rw [C.translated_power σ hσ u h]
  have hw := ((C.differential σ hσ).power n).lines i _ h
  rw [C.power_perm] at hw
  exact Submodule.smul_mem _ _ hw.1

private theorem restrict (p : SplitPinning G) (j : S ⟶ p.torus) (i : p.rootIndex) :
    latticePairing S (j ≫ p.rootDatum.root i) = (p.rootDatum.root' i).comp (cocharacterMapInt j) := by
  ext y
  rw [latticePairing_precomp,← p.isRootDatum.1]
  rfl

include hj in
private theorem restrict_ne_zero (i : p.rootIndex) : j ≫ p.rootDatum.root i ≠ 0 := by
  obtain ⟨x,hx,he⟩ := C.regular
  obtain ⟨y,hy⟩ := (hj x).mpr hx
  intro h
  have hh := congrArg (fun χ => latticePairing S χ y) h
  simp only [restrict,LinearMap.comp_apply,map_zero,LinearMap.zero_apply,hy] at hh
  exact he i hh

include hj hS in
private theorem restrict_power (i : p.rootIndex) (k : ℕ) :
    j ≫ p.rootDatum.root ((C.perm ^ k) i) = j ≫ p.rootDatum.root i := by
  apply hS.isPerfPair_latticePairing.bijective_left.1
  rw [restrict,restrict]
  ext y
  exact C.restrict_eq (Equiv.Perm.sameCycle_pow_right.mpr .rfl)
    ((hj _).mp (LinearMap.mem_range_self _ y))

include hj in
private theorem double_test (i : p.rootIndex) : C.Double i ↔
    ∃ a, ∀ y, p.rootDatum.root' i (cocharacterMapInt j y) =
      2 * p.rootDatum.root' a (cocharacterMapInt j y) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun y => ha _ ((hj _).mp (LinearMap.mem_range_self _ y))⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,fun x hx => ?_⟩
    obtain ⟨y,rfl⟩ := (hj x).mpr hx
    exact ha y

include hσ hj in
private theorem cycle_criterion [CharZero K] (i : p.rootIndex) {v : Additive (lieKernel G K)}
    (hv : v ∈ line p i) : (translated σ u ^ minimalPeriod C.perm i) v = v ↔
      ∃ χ : characterLattice p.torus,
        (∀ x, latticePairing _ χ x = diagramRootSum (D := datumOfPinning p)
          C.θ (minimalPeriod C.perm i) i x) ∧
        (Lie.characterValue χ (rationalCoeffEquiv K p.torus.toGrp u) : K) =
          (if ∃ a, ∀ y, p.rootDatum.root' i (cocharacterMapInt j y) =
            2 * p.rootDatum.root' a (cocharacterMapInt j y) then -1 else 1) := by
  let χ := C.orbitCharacter i (minimalPeriod C.perm i)
  have hs (t : K) : (t * (if C.Double i then (-1 : K) else 1)) • v = v ↔
      t = (if C.Double i then (-1 : K) else 1) := by
    rw [← (smul_left_injective K hv.2).eq_iff (a := t) (b := if C.Double i then -1 else 1)]
    split <;> simp [neg_eq_iff_eq_neg]
  rw [C.translated_return σ hσ u hv,hs,← double_test C j hj i]
  constructor
  · exact fun h => ⟨χ,C.orbitCharacter_apply i,h⟩
  · rintro ⟨ψ,hψ,h⟩
    have he : ψ = χ := p.isSplitTorus.isPerfPair_latticePairing.bijective_left.1
      (LinearMap.ext fun x => (hψ x).trans (C.orbitCharacter_apply i x).symm)
    rwa [he] at h

end DiagramTwistedSupport

open DiagramTwistedSupport in
/-- The nonzero fixed weights are precisely the restrictions of roots passing
the signed orbit character test. -/
theorem diagramTwistedSupport : DiagramTwistedSupportStatement := by
  intro K _ _ _ G _ p σ θ hb hσ S hS j g _ hj u
  let C : DiagramRootCycle (datumOfPinning p) := {
    θ := θ
    based := fun i => by
      change i ∈ p.base.support ↔ θ.indexEquiv i ∈ (p.base.support : Set p.rootIndex)
      conv_rhs => rw [← hb]
      constructor
      · exact fun hi => ⟨i,hi,rfl⟩
      · rintro ⟨b,hb,he⟩
        exact θ.indexEquiv.injective he ▸ hb }
  have := p.isConnectedReductive.smooth
  have hq := isInternal_weightSpace_of_isSplitTorus K G p.torus p.isSplitTorus p.inclusion
  have hA := power_mem C σ hσ u
  apply Set.Subset.antisymm
  · rintro _ ⟨χ,⟨hχ,v,h0,hv,he⟩,rfl⟩
    let B : Set p.rootIndex := {i | j ≫ p.rootDatum.root i = χ}
    have hsub : weightSpace (CommGroupScheme.groupHom j ≫ p.inclusion) χ ≤
        ⨆ i : B, weightSpace p.inclusion (p.rootDatum.root i.val) := by
      rw [weightSpace_comp_eq_iSup_roots p.isSplitTorus hS j p.inclusion χ hχ]
      refine iSup_le fun b => ?_
      have hmem : b.val.val ∈ Set.range p.rootDatum.root := by
        rw [p.isRootDatum.2.1]
        exact b.val.property
      obtain ⟨i,hi⟩ := hmem
      have hi' : i ∈ B := by
        change j ≫ p.rootDatum.root i = χ
        rw [hi,b.property]
      exact le_iSup_of_le (⟨i,hi'⟩ : B) (by dsimp; rw [hi])
    obtain ⟨i,hi,w,hw,hw0,hw'⟩ := fixed_component _ hq _ p.rootDatum.root.injective
      C.perm (translated σ u) hA B (hsub hv) h0 he
    refine ⟨i,(cycle_criterion C σ hσ j hj u i (v := w) ⟨hw,hw0⟩).mp hw',?_⟩
    exact (restrict p j i).symm.trans (congrArg (latticePairing S) hi)
  · rintro _ ⟨i,hi,rfl⟩
    have hv := vector_line p i
    have he := (cycle_criterion C σ hσ j hj u i hv).mpr hi
    refine ⟨j ≫ p.rootDatum.root i,⟨restrict_ne_zero C j hj i,_,
      orbit_sum_ne_zero _ hq _ p.rootDatum.root.injective C.perm (translated σ u) hA i hv.1 hv.2,
      ?_,fixed_sum (translated σ u) he⟩,restrict p j i⟩
    refine Submodule.sum_mem _ fun k _ => ?_
    have hm := mem_weightSpace_precomp_torus_hom p.inclusion _ j (hA i _ hv.1 k)
    rwa [restrict_power C hS j hj i k] at hm

end Langlands.Endoscopy.Weighted

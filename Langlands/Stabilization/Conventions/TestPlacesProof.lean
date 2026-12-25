import Langlands.Stabilization.Conventions.TestPlaces

/-! # The ordinary unit condition and finite levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints

universe u

/-- A set of places contains `exceptional P` exactly when it contains every
infinite place and `P` holds at each finite place outside it. -/
private theorem subset_exceptional_iff {k : Type u} [Field k] (P : FinitePlace k → Prop)
    (V : Set (Place k)) :
    exceptional P ⊆ V ↔ (∀ w, Sum.inl w ∈ V) ∧ ∀ v : FinitePlace k, Sum.inr v ∉ V → P v := by
  constructor
  · intro h
    exact ⟨fun w => h (show Sum.inl w ∈ exceptional P from trivial),
      fun v hv => by_contra fun hn => hv (h (show Sum.inr v ∈ exceptional P from hn))⟩
  · rintro ⟨hi, hf⟩ (w | v) h
    · exact hi w
    · by_contra hv
      exact h (hf v hv)

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  (K : ∀ i : Place k, Subgroup (PlaceGroupPoints k G i))
  (f : AdelicGroupPoints k G → ℂ)

theorem unitAt_iff (v : FinitePlace k) :
    unitAt K f v ↔ sphericalAt K f v ∧ supportedAtLevel K f v := by
  let i : Place k := .inr v
  let pr := atPlace k G i
  let ins := ofPlace k G i
  have proj (a : PlaceGroupPoints k G i) : pr (ins a) = a := atPlace_ofPlace_same k G i a
  have other (j : Place k) (hj : j ≠ i) (a : PlaceGroupPoints k G i) :
      atPlace k G j (ins a) = 1 := atPlace_ofPlace_of_ne k G i j hj a
  constructor
  · intro h
    have factor (x : AdelicGroupPoints k G) :
        ∃ y : AdelicGroupPoints k G, pr y = 1 ∧
          ∀ j, j ≠ i → atPlace k G j x = atPlace k G j y := by
      refine ⟨(ins (pr x))⁻¹ * x, ?_, ?_⟩
      · rw [map_mul, map_inv, proj, inv_mul_cancel]
      · intro j hj
        rw [map_mul, map_inv, other j hj, inv_one, one_mul]
    refine ⟨?_, ?_⟩
    · intro a ha x
      obtain ⟨y, hy, he⟩ := factor x
      have heq (z : AdelicGroupPoints k G)
          (hz : ∀ j, j ≠ i → atPlace k G j z = atPlace k G j y)
          (hm : pr z ∈ K i ↔ pr x ∈ K i) : f z = f x := by
        rw [h z y hy hz, h x y hy he]
        by_cases hx : pr x ∈ K i
        · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hm.mp hx), Set.indicator_of_notMem hx]
      constructor
      · refine heq (ins a * x) (fun j hj => ?_) ?_
        · rw [map_mul, other j hj, one_mul, he j hj]
        · rw [map_mul, proj, (K i).mul_mem_cancel_left ha]
      · refine heq (x * ins a) (fun j hj => ?_) ?_
        · rw [map_mul, other j hj, mul_one, he j hj]
        · rw [map_mul, proj, (K i).mul_mem_cancel_right ha]
    · intro x hx
      obtain ⟨y, hy, he⟩ := factor x
      by_contra hn
      exact hx ((h x y hy he).trans (Set.indicator_of_notMem hn _))
  · rintro ⟨hs, hc⟩ x y hy he
    by_cases hx : pr x ∈ K i
    · have heq : ins (pr x) * y = x := by
        apply ext_atPlace k G
        intro j
        by_cases hj : j = i
        · subst j
          change pr (ins (pr x) * y) = pr x
          rw [map_mul, proj, show pr y = 1 from hy, mul_one]
        · rw [map_mul, other j hj, one_mul, he j hj]
      rw [Set.indicator_of_mem hx]
      exact (congrArg f heq.symm).trans (hs _ hx y).1
    · rw [Set.indicator_of_notMem hx]
      exact by_contra fun hn => hx (hc x hn)

theorem mwUnitSets_iff (R V : Set (Place k)) :
    V ∈ mwUnitSets K f R ↔ V ∈ arthurTestSets K f ∧ R ⊆ V ∧
      ∀ v : FinitePlace k, Sum.inr v ∉ V → supportedAtLevel K f v := by
  simp only [mwUnitSets, arthurTestSets, allowed, Set.mem_ofPred_eq, Set.union_subset_iff,
    subset_exceptional_iff, unitAt_iff]
  exact ⟨fun ⟨hf, hr, hi, hv⟩ => ⟨⟨hf, hi, fun v h => (hv v h).1⟩, hr, fun v h => (hv v h).2⟩,
    fun ⟨⟨hf, hi, hv⟩, hr, hc⟩ => ⟨hf, hr, hi, fun v h => ⟨hv v h, hc v h⟩⟩⟩

private theorem lift_one (hint : IsUniformlyIntegral k G K) :
    hint.compactProductLift.lift 1 = 1 := by
  apply ext_atPlace k G
  intro i
  rw [map_one]
  exact hint.compactProductLift.eval_lift 1 i

private theorem finite_single (i : FinitePlace k) (a : PlaceGroupPoints k G (.inr i)) :
    ofFinite k G (finite k G (ofPlace k G (.inr i) a)) = ofPlace k G (.inr i) a := by
  apply ext_atPlace k G
  rintro (w | v)
  · rw [atPlace_ofPlace_of_ne _ _ _ _ (by simp)]
    change atInfinitePlace k G w _ = 1
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]
  · change atFinitePlace k G v _ = atFinitePlace k G v _
    rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]

theorem sphericalAt_eventually (hint : IsUniformlyIntegral k G K)
    (hl : ∃ L : Subgroup (FiniteAdelicGroupPoints k G), IsOpen (L : Set (FiniteAdelicGroupPoints k G)) ∧
      ∀ a ∈ L, ofFinite k G a ∈ biStabilizer f) :
    ∀ᶠ v : FinitePlace k in cofinite, sphericalAt K f v := by
  classical
  obtain ⟨L, hopen, hL⟩ := hl
  let Φ := fun y : ∀ i, K i => finite k G (hint.compactProductLift.lift y)
  have ho : IsOpen (Φ ⁻¹' (L : Set (FiniteAdelicGroupPoints k G))) :=
    hopen.preimage ((finite k G).continuous_toFun.comp hint.compactProductLift.continuous_lift)
  have h1 : Φ 1 ∈ L := by
    simp only [Φ, lift_one K hint, map_one, one_mem]
  obtain ⟨S, U, hU, hsub⟩ := isOpen_pi_iff.mp ho 1 h1
  have hev : ∀ᶠ i : Place k in cofinite, i ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually hev] with v hv
  intro a ha
  let y : ∀ i, K i := Pi.mulSingle (.inr v) ⟨a, ha⟩
  have hy : y ∈ (S : Set (Place k)).pi U := by
    refine Set.mem_pi.mpr fun i hi => ?_
    have hne : i ≠ .inr v := fun e => hv (e ▸ hi)
    rw [show y i = 1 from Pi.mulSingle_eq_of_ne hne _]
    exact (hU i hi).2
  have he : hint.compactProductLift.lift y = ofPlace k G (.inr v) a := by
    apply ext_atPlace k G
    intro j
    refine (hint.compactProductLift.eval_lift y j).trans ?_
    by_cases h : j = .inr v
    · subst j
      rw [atPlace_ofPlace_same]
      simp [y]
    · rw [atPlace_ofPlace_of_ne _ _ _ _ h, show y j = 1 from Pi.mulSingle_eq_of_ne h _]
      rfl
  have hmem := hL (Φ y) (hsub hy)
  rw [show Φ y = finite k G (ofPlace k G (.inr v) a) by unfold Φ; rw [he], finite_single] at hmem
  exact hmem

theorem supportedAtLevel_eventually [LocallyOfFiniteType G.X.hom]
    (hae : ∀ x : AdelicGroupPoints k G, ∀ᶠ v : FinitePlace k in cofinite,
      atPlace k G (.inr v) x ∈ K (.inr v))
    (hop : ∀ v : FinitePlace k, IsOpen (K (.inr v) : Set (PlaceGroupPoints k G (.inr v))))
    (hc : HasCompactSupport f) : ∀ᶠ v : FinitePlace k in cofinite, supportedAtLevel K f v := by
  classical
  let U := fun S : Finset (FinitePlace k) =>
    (offSubgroup k G S (fun v => K (.inr v)) : Set (AdelicGroupPoints k G))
  have hcov : tsupport f ⊆ ⋃ S, U S := by
    intro x _
    have h := eventually_cofinite.mp (hae x)
    refine Set.mem_iUnion.mpr ⟨h.toFinset, fun v hv => ?_⟩
    exact by_contra fun hn => hv (h.mem_toFinset.mpr hn)
  have hdir : Directed (· ⊆ ·) U := by
    intro S T
    exact ⟨S ∪ T, fun _ hx v hv => hx v fun h => hv (Finset.mem_union_left _ h),
      fun _ hx v hv => hx v fun h => hv (Finset.mem_union_right _ h)⟩
  obtain ⟨S, hS⟩ := hc.isCompact.elim_directed_cover U
    (fun S => isOpen_offSubgroup k G S _ hae hop) hcov hdir
  have hev : ∀ᶠ v : FinitePlace k in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  exact hev.mono fun v hv x hx => hS (subset_tsupport f hx) v hv

omit [IsAffine G.X.left] in
private theorem exceptional_finite {P : FinitePlace k → Prop}
    (h : ∀ᶠ v in cofinite, P v) : (exceptional P).Finite := by
  have he : ∀ᶠ i : Place k in cofinite, i ∉ exceptional P :=
    eventually_place_of_finite k (p := fun i => i ∉ exceptional P)
      (h.mono fun _ hv hn => hn hv)
  simpa using eventually_cofinite.mp he

theorem testPlaces : TestPlacesStatement.{u} := by
  intro k _ _ G _ _ K f
  refine ⟨unitAt_iff K f, mwUnitSets_iff K f, ?_, ?_⟩
  · intro hint hl
    exact ⟨⟨exceptional_finite (sphericalAt_eventually K f hint hl), Set.Subset.rfl⟩,
      fun _ h => h.2⟩
  · intro hint hae hop hf R hR
    obtain ⟨L, hL, hl⟩ := hf.2.2
    obtain ⟨M, hM, hm⟩ := hf.1.2.2
    have hs := sphericalAt_eventually K f hint
      ⟨L ⊓ M, hL.inter hM, fun a ha x => ⟨hl a ha.1 x, hm a ha.2 x⟩⟩
    have hc := supportedAtLevel_eventually K f hae hop hf.2.1
    have hu := exceptional_finite ((hs.and hc).mono fun v h => (unitAt_iff K f v).mpr h)
    exact ⟨⟨hR.union hu, Set.Subset.rfl⟩, fun _ h => h.2⟩

end Langlands.Stabilization.Conventions

import Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLifting
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Clopen cuts of actual central-character tests and simultaneous lifting -/

open scoped CategoryTheory.MonObj
open Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe s l

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} (M : H.Measures) (hc : M.Converges)
  {Y : Type s} [TopologicalSpace Y] (π : ∀ i, (H.C i).points → Y)

private theorem orbital_eq_of_agree (i : H.I) (x : H.Reg i) (f g : H.Test)
    (h : ∀ y : (H.C i).points, (f i).val (y⁻¹ * x.val * y) = (g i).val (y⁻¹ * x.val * y)) :
    (M.tests hc).orbital ⟨i, x⟩ f = (M.tests hc).orbital ⟨i, x⟩ g := by
  have he : H.restrictOrbit i x f = H.restrictOrbit i x g := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => exact h y
  change M.normalized hc ⟨i, x⟩ f = M.normalized hc ⟨i, x⟩ g
  apply (M.normalized_eq_iff hc _ f g).mpr
  simp only [LocalTestData.Measures.classical, integrateForms, LinearMap.coe_mk,
    AddHom.coe_mk, he]

/-- A clopen cut preserves the test conditions at finite places and restricts
normalized orbital evaluation to the corresponding indices. -/
theorem finitePlace_cut (hcont : ∀ i, Continuous (π i))
    (hZ : ∀ i z x, π i (H.embed i z * x) = π i x)
    (hconj : ∀ i (x y : (H.C i).points), π i (y⁻¹ * x * y) = π i x)
    (U : Set Y) (hU : IsClopen U) (a : (M.tests hc).Q) :
    ∃ b : (M.tests hc).Q, ∀ k : H.Index,
      (π k.1 k.2.val ∈ U → (M.tests hc).eval k b = (M.tests hc).eval k a) ∧
      (π k.1 k.2.val ∉ U → (M.tests hc).eval k b = 0) := by
  obtain ⟨f, rfl⟩ := (M.tests hc).kernel.mkQ_surjective a
  have htest (i : H.I) : (π i ⁻¹' U).indicator (f i).val ∈ H.componentTests i := by
    obtain ⟨hlc, heq, K, hK, hsup⟩ := (f i).property
    refine ⟨(LocallyConstant.indicator ⟨(f i).val, hlc⟩ (hU.preimage (hcont i))).isLocallyConstant,
      ?_, K, hK, ?_⟩
    · intro z x
      by_cases hx : π i x ∈ U
      · rw [Set.indicator_of_mem (show H.embed i z * x ∈ π i ⁻¹' U by
            change π i (H.embed i z * x) ∈ U
            rwa [hZ]), Set.indicator_of_mem (show x ∈ π i ⁻¹' U from hx)]
        exact heq z x
      · rw [Set.indicator_of_notMem (show H.embed i z * x ∉ π i ⁻¹' U by
            change π i (H.embed i z * x) ∉ U
            rwa [hZ]), Set.indicator_of_notMem (show x ∉ π i ⁻¹' U from hx), mul_zero]
    · intro x hx
      apply hsup x
      intro hz
      apply hx
      by_cases h : x ∈ π i ⁻¹' U
      · exact (Set.indicator_of_mem h _).trans hz
      · exact Set.indicator_of_notMem h _
  let g : H.Test := fun i => ⟨_, htest i⟩
  refine ⟨(M.tests hc).classOf g, ?_⟩
  rintro ⟨i, x⟩
  constructor
  · intro hx
    apply orbital_eq_of_agree M hc i x g f
    intro y
    exact Set.indicator_of_mem (show y⁻¹ * x.val * y ∈ π i ⁻¹' U by
      change π i (y⁻¹ * x.val * y) ∈ U
      rw [hconj]
      exact hx) _
  · intro hx
    refine (orbital_eq_of_agree M hc i x g 0 ?_).trans (map_zero _)
    intro y
    exact Set.indicator_of_notMem (show y⁻¹ * x.val * y ∉ π i ⁻¹' U by
      change π i (y⁻¹ * x.val * y) ∉ U
      rw [hconj]
      exact hx) _

end

private theorem transfer_cut_zero {A B : Tests.{0,0}} {Y : Type s}
    {p : A.Index → Y} {q : B.Index → Y} {T : A.Q →ₗ[ℂ] B.Q} {m : Matching A B}
    (ht : m.IsTransfer T) (hd : m.Determines) (hs : MatchedInvariants m p q id)
    {U : Set Y} {a b : A.Q} (hz : ∀ k, q k ∈ U → B.eval k (T a) = 0)
    (hb : ∀ i, (p i ∈ U → A.eval i b = A.eval i a) ∧ (p i ∉ U → A.eval i b = 0)) :
    T b = 0 := by
  apply hd.eq_of_eval_eq
  intro k
  have row (z : A.Q) : B.eval k.val (T z) =
      ∑ i ∈ (m.coeff k).support, m.coeff k i * A.eval i z := by
    change T.dualMap (B.eval k.val) z = _
    rw [dualMap_eval ht k]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [map_zero, row]
  by_cases hk : q k.val ∈ U
  · rw [← hz k.val hk, row]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hb i).1 (by rw [hs k i hi]; exact hk)]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [(hb i).2 (by rw [hs k i hi]; exact hk), mul_zero]

theorem finitePlaceGermLifting : FinitePlaceGermLiftingStatement.{s,l} := by
  classical
  intro F _ _ v H M hc Y _ _ _ _ π hcont hZ hconj A p L _ B q T m S hm f
  constructor
  · intro hlocal
    have hpiece (c : S) : ∃ b : A.Q, (∀ j, T j b = 0) ∧
        ∀ d : S, b - (if c = d then f d else 0) ∈ vanishing A (classFilter p d.val) := by
      have hV (j : L) : ∃ V ∈ 𝓝 c.val, ∀ k, q j k ∈ V → (B j).eval k (T j (f c)) = 0 := by
        obtain ⟨V, hv, hsub⟩ := mem_comap.mp (hlocal c c.property j)
        exact ⟨V, hv, fun _ hk => hsub hk⟩
      choose V hV hzero using hV
      have haway : (↑(S.erase c.val) : Set Y)ᶜ ∈ 𝓝 c.val :=
        (S.erase c.val).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨U, hU, hcU, hsub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
        (inter_mem haway (iInter_mem.mpr hV))
      obtain ⟨b, hb⟩ := finitePlace_cut M hc π hcont hZ hconj U hU (f c)
      refine ⟨b, fun j => ?_, ?_⟩
      · exact transfer_cut_zero (hm j).1 (hm j).2.1 (hm j).2.2.1
          (fun k hk => hzero j k (Set.mem_iInter.mp (hsub hk).2 j)) hb
      intro d
      by_cases he : c = d
      · subst d
        rw [ite_eq_left (show c = c from rfl)]
        change ∀ᶠ i in classFilter p c.val, A.eval i (b - f c) = 0
        filter_upwards [preimage_mem_comap (m := p) (hU.isOpen.mem_nhds hcU)] with i hi
        rw [map_sub, (hb i).1 hi, sub_self]
      · rw [ite_eq_right he, sub_zero]
        have hd : d.val ∉ U := fun hdU => (hsub hdU).1
          (Finset.mem_erase.mpr ⟨fun h => he (Subtype.ext h.symm), d.property⟩)
        change ∀ᶠ i in classFilter p d.val, A.eval i b = 0
        filter_upwards [preimage_mem_comap (m := p) (hU.compl.isOpen.mem_nhds hd)] with i hi
        exact (hb i).2 hi
    choose b hb hv using hpiece
    obtain ⟨g, hg⟩ := A.kernel.mkQ_surjective (∑ c : S, b c)
    change A.classOf g = _ at hg
    refine ⟨g, ?_, ?_⟩
    · intro j
      rw [hg, map_sum]
      exact Finset.sum_eq_zero fun c _ => hb c j
    · intro d hd
      rw [hg]
      have hsum := Submodule.sum_mem (vanishing A (classFilter p d))
        (t := Finset.univ) (fun c _ => hv c ⟨d, hd⟩)
      simpa only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum
  · rintro ⟨g, hg, hv⟩ c hcs j
    have hnear : RowsNear (m j) (classFilter p c) (classFilter (q j) c) :=
      rowsNear_of_invariants (hm j).2.2.1 continuous_id c
    have h := hnear.transfer_vanishing (hm j).1 ((hm j).2.2.2 c hcs) (hv c hcs)
    rwa [map_sub, hg, zero_sub, Submodule.neg_mem_iff] at h

end Langlands.Stabilization.Ordinary.Local

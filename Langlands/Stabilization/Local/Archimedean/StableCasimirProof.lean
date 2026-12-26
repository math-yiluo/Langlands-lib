import Langlands.Stabilization.Local.Archimedean.StableCasimir
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

/-! # Proof of the stable Casimir proposition (Mœglin–Waldspurger IX.2.2) -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Local.Archimedean

open Multiplicative

open scoped Classical

universe u

namespace StableCasimir

section Lattices

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]

/-- The lattice `N_R = ∑_{i ∈ R} ℤ α_i^∨ + (θ - 1) Y`, so that `dualFixedCentre P θ R` is the group
of characters of `Y` trivial on `N_R`. -/
def corootLattice (P : RootDatum ι X Y) (θ : Y →+ Y) (R : Set ι) : Submodule ℤ Y :=
  Submodule.span ℤ (P.coroot '' R) ⊔ LinearMap.range (θ.toIntLinearMap - LinearMap.id)

theorem dualSplitRank_eq (P : RootDatum ι X Y) (θ : Y →+ Y) (R : Set ι) :
    dualSplitRank P θ R = Module.finrank ℤ (Y ⧸ corootLattice P θ R) := rfl

/-- The kernel of a character of `Y`, as a `ℤ`-submodule. -/
def charKer (s : Multiplicative Y →* ℂˣ) : Submodule ℤ Y where
  carrier := {y | s (ofAdd y) = 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [ofAdd_add, map_mul, ha, hb, mul_one]
  zero_mem' := by simp
  smul_mem' k a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [ofAdd_zsmul, map_zpow, ha, one_zpow]

theorem mem_charKer {s : Multiplicative Y →* ℂˣ} {y : Y} : y ∈ charKer s ↔ s (ofAdd y) = 1 :=
  Iff.rfl

variable {P : RootDatum ι X Y} {θ : Y →+ Y}

theorem mem_dualFixedCentre_iff {R : Set ι} {s : Multiplicative Y →* ℂˣ} :
    s ∈ dualFixedCentre P θ R ↔ corootLattice P θ R ≤ charKer s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact h1 i hi
    · rintro _ ⟨y, rfl⟩
      rw [mem_charKer]
      simp [ofAdd_sub, h2 y]
  · intro h
    refine ⟨fun i hi => h (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)),
      fun y => ?_⟩
    have hy : θ y - y ∈ corootLattice P θ R :=
      Submodule.mem_sup_right ⟨y, by simp⟩
    have h' := h hy
    rw [mem_charKer, ofAdd_sub, map_div, div_eq_one] at h'
    exact h'

theorem coroot_mem_corootLattice {R : Set ι} {i : ι} (hi : i ∈ R) :
    P.coroot i ∈ corootLattice P θ R :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem corootLattice_mono {R R' : Set ι} (h : R' ⊆ R) :
    corootLattice P θ R' ≤ corootLattice P θ R :=
  sup_le_sup_right (Submodule.span_mono (Set.image_mono h)) _

theorem dualFixedCentre_anti {R R' : Set ι} (h : R' ⊆ R) :
    dualFixedCentre P θ R ≤ dualFixedCentre P θ R' :=
  fun _ hs => ⟨fun i hi => hs.1 i (h hi), hs.2⟩

/-- Characters separate points: an element of `Y` on which every character trivial on `N` is
trivial lies in `N`. -/
theorem mem_of_forall_charKer {N : Submodule ℤ Y} {z : Y}
    (h : ∀ s : Multiplicative Y →* ℂˣ, N ≤ charKer s → s (ofAdd z) = 1) : z ∈ N := by
  by_contra hz
  have hne : N.mkQ z ≠ 0 := by
    rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨t, ht⟩ := Elliptic.DualRealization.exists_char_ne_one hne
  let s : Multiplicative Y →* ℂˣ :=
    t.comp (AddMonoidHom.toMultiplicative N.mkQ.toAddMonoidHom)
  apply ht
  refine h s fun y hy => ?_
  rw [mem_charKer]
  change t (ofAdd (N.mkQ y)) = 1
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hy, ofAdd_zero, map_one]

/-- Rank additivity for `N' ≤ N`: `rk(Y / N') = rk(Y / N) + rk(N / N')`. -/
theorem finrank_quotient_eq [Module.Finite ℤ Y] {N' N : Submodule ℤ Y} (h : N' ≤ N) :
    Module.finrank ℤ (Y ⧸ N') = Module.finrank ℤ (Y ⧸ N) + Module.finrank ℤ (N.map N'.mkQ) := by
  rw [← Submodule.finrank_quotient_add_finrank (N.map N'.mkQ),
    (Submodule.quotientQuotientEquivQuotient N' N h).finrank_eq]

/-- Ellipticity: if `Z_R` has finite index in `Z_{R'}` for `R' ⊆ R`, then `a_{R'} = a_R`. -/
theorem dualSplitRank_eq_of_relIndex_ne_zero [Module.Finite ℤ Y] {R R' : Set ι} (hR : R' ⊆ R)
    (h : (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ R') ≠ 0) :
    dualSplitRank P θ R' = dualSplitRank P θ R := by
  set m := (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ R') with hm
  have key : ∀ y ∈ corootLattice P θ R, m • y ∈ corootLattice P θ R' := by
    intro y hy
    apply mem_of_forall_charKer
    intro s hs
    have hsR' : s ∈ dualFixedCentre P θ R' := mem_dualFixedCentre_iff.mpr hs
    haveI : (dualFixedCentre P θ R).Normal :=
      ⟨fun n hn g => by convert hn using 1; exact mul_inv_cancel_comm g n⟩
    have hpow : s ^ m ∈ dualFixedCentre P θ R := Subgroup.pow_relIndex_mem _ hsR'
    have h1 := mem_dualFixedCentre_iff.mp hpow hy
    rw [mem_charKer, MonoidHom.pow_apply] at h1
    rw [ofAdd_nsmul, map_pow]
    exact h1
  have h0 : Module.finrank ℤ ((corootLattice P θ R).map (corootLattice P θ R').mkQ) = 0 := by
    refine Module.finrank_eq_zero_iff.mpr ?_
    rintro ⟨w, hw⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    refine ⟨(m : ℤ), by exact_mod_cast h, ?_⟩
    apply Subtype.ext
    change (m : ℤ) • (corootLattice P θ R').mkQ y = 0
    rw [natCast_zsmul, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact key y hy
  rw [dualSplitRank_eq, dualSplitRank_eq, finrank_quotient_eq (corootLattice_mono hR), h0,
    add_zero]

/-- If every coroot `α_r^∨`, `r ∈ R`, has a nonzero multiple in `N_{R'}`, then `Z_R` has finite
index in `Z_{R'}`. -/
theorem relIndex_ne_zero_of_smul_mem [Finite ι] {R R' : Set ι}
    (h : ∀ r ∈ R, ∃ m : ℕ, m ≠ 0 ∧ m • P.coroot r ∈ corootLattice P θ R') :
    (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ R') ≠ 0 := by
  choose m hm0 hm using h
  let φ : dualFixedCentre P θ R' →* (R → ℂˣ) :=
    { toFun := fun s r => (s : Multiplicative Y →* ℂˣ) (ofAdd (P.coroot r))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : φ.ker = (dualFixedCentre P θ R).subgroupOf (dualFixedCentre P θ R') := by
    ext s
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hs
      exact ⟨fun r hr => congrFun hs ⟨r, hr⟩, s.2.2⟩
    · intro hs
      funext r
      exact hs.1 r r.2
  have hfin : (Set.range φ).Finite := by
    refine Set.Finite.subset
      (Set.Finite.pi (t := fun r : R => (rootsOfUnity (m r r.2) ℂ : Set ℂˣ)) ?_) ?_
    · intro r
      haveI : NeZero (m r r.2) := ⟨hm0 r r.2⟩
      haveI : Finite ((rootsOfUnity (m r r.2) ℂ : Set ℂˣ)) :=
        inferInstanceAs (Finite (rootsOfUnity (m r r.2) ℂ))
      exact Set.toFinite _
    · rintro _ ⟨s, rfl⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_const]
      intro r
      rw [SetLike.mem_coe, mem_rootsOfUnity]
      have h1 := mem_dualFixedCentre_iff.mp s.2 (hm r r.2)
      rw [mem_charKer, ofAdd_nsmul, map_pow] at h1
      exact h1
  have hfin' : Finite φ.range := by
    rw [← MonoidHom.coe_range] at hfin
    exact hfin.to_subtype
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker]
  exact Nat.card_ne_zero.mpr ⟨⟨1⟩, hfin'⟩

/-- Finiteness of the root kernels: when `a_J = a_R + 1`, every coroot of `R` has a nonzero
multiple in `N_{J ∪ {i}}` for `i ∈ R ∖ J`. -/
theorem exists_smul_mem_insert [Module.Finite ℤ Y] {J R : Set ι} (hJ : IsLeviRootSet P θ J)
    (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1) {i : ι} (hiR : i ∈ R)
    (hiJ : i ∉ J) {r : ι} (hr : r ∈ R) :
    ∃ m : ℕ, m ≠ 0 ∧ m • P.coroot r ∈ corootLattice P θ (insert i J) := by
  set NJ := corootLattice P θ J with hNJ
  set W := (corootLattice P θ R).map NJ.mkQ with hW
  have hW1 : Module.finrank ℤ W = 1 := by
    have h1 : dualSplitRank P θ J = dualSplitRank P θ R + Module.finrank ℤ W :=
      finrank_quotient_eq (corootLattice_mono (P := P) (θ := θ) hJR)
    rw [hd] at h1
    omega
  have hi : ∀ n : ℕ, n ≠ 0 → n • P.coroot i ∉ NJ := by
    intro n hn hmem
    apply hiJ
    exact (hJ i).mpr ⟨n, Nat.pos_of_ne_zero hn, fun s hs => mem_dualFixedCentre_iff.mp hs hmem⟩
  let wr : W := ⟨NJ.mkQ (P.coroot r), Submodule.mem_map_of_mem (coroot_mem_corootLattice hr)⟩
  let wi : W := ⟨NJ.mkQ (P.coroot i), Submodule.mem_map_of_mem (coroot_mem_corootLattice hiR)⟩
  have hnot : ¬ LinearIndependent ℤ ![wr, wi] := by
    intro hli
    have h2 := hli.fintype_card_le_finrank
    rw [hW1, Fintype.card_fin] at h2
    omega
  rw [LinearIndependent.pair_iff] at hnot
  push_neg at hnot
  obtain ⟨a, b, hab, hne⟩ := hnot
  have hmem : a • P.coroot r + b • P.coroot i ∈ NJ := by
    have h3 : (a • wr + b • wi : W).1 = 0 := by rw [hab]; rfl
    have h4 : NJ.mkQ (a • P.coroot r + b • P.coroot i) = 0 := by
      rw [map_add, map_zsmul NJ.mkQ, map_zsmul NJ.mkQ]
      exact h3
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
  by_cases ha : a = 0
  · have hb := hne ha
    subst ha
    rw [zero_smul, zero_add] at hmem
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
    · rw [natCast_zsmul] at hmem
      exact absurd hmem (hi n (by rintro rfl; exact hb rfl))
    · rw [neg_smul, neg_mem_iff, natCast_zsmul] at hmem
      exact absurd hmem (hi n (by rintro rfl; exact hb (by simp)))
  · have h1 : a • P.coroot r ∈ corootLattice P θ (insert i J) := by
      have e : a • P.coroot r = (a • P.coroot r + b • P.coroot i) - b • P.coroot i := by abel
      rw [e]
      exact sub_mem (corootLattice_mono (Set.subset_insert i J) hmem)
        (Submodule.smul_mem _ b (coroot_mem_corootLattice (Set.mem_insert i J)))
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · rw [natCast_zsmul] at h1
      exact ⟨n, by rintro rfl; exact ha rfl, h1⟩
    · rw [neg_smul, neg_mem_iff, natCast_zsmul] at h1
      exact ⟨n, by rintro rfl; exact ha (by simp), h1⟩

/-- `k_R(i) = [Z_{J ∪ {i}} : Z_R]` is finite and positive when `a_J = a_R + 1` and
`i ∈ R ∖ J`. -/
theorem stableRootIndex_ne_zero [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    {i : ι} (hiR : i ∈ R) (hiJ : i ∉ J) : stableRootIndex P θ J R i ≠ 0 :=
  relIndex_ne_zero_of_smul_mem fun _ hr => exists_smul_mem_insert hJ hJR hd hiR hiJ hr

/-- The terms of the identity (4): for `s ∈ Z_J` with `α_i^∨(s) = 1`, `i ∈ R ∖ J`, the group
`G_{R(s)}` has the same `d = 1` as `G_R`, and `i(R, s) k_{R(s)}(i)⁻¹ = k_R(i)⁻¹`. -/
theorem endoscopic_term [Finite ι] [Module.Finite ℤ Y] {J R : Set ι} (hJ : IsLeviRootSet P θ J)
    (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    {s : Multiplicative Y →* ℂˣ} (hs : s ∈ dualFixedCentre P θ J) {i : ι} (hiR : i ∈ R)
    (hiJ : i ∉ J) (hsi : s (ofAdd (P.coroot i)) = 1) :
    dualSplitRank P θ J = dualSplitRank P θ (endoscopicRootSet P R s) + 1 ∧
      (endoscopicIndex P θ R s : ℂ) *
          ((stableRootIndex P θ J (endoscopicRootSet P R s) i : ℂ))⁻¹ =
        ((stableRootIndex P θ J R i : ℂ))⁻¹ := by
  have hk := stableRootIndex_ne_zero hJ hJR hd hiR hiJ
  have h1 : endoscopicRootSet P R s ⊆ R := fun j hj => hj.1
  have h2 : insert i J ⊆ endoscopicRootSet P R s := by
    intro j hj
    rcases hj with rfl | hj
    · exact ⟨hiR, hsi⟩
    · exact ⟨hJR hj, hs.1 j hj⟩
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _
    (dualFixedCentre_anti (P := P) (θ := θ) h1) (dualFixedCentre_anti (P := P) (θ := θ) h2)
  have ha : (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ (endoscopicRootSet P R s)) ≠ 0 := by
    intro h0
    apply hk
    rw [stableRootIndex, ← hmul, h0, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [dualSplitRank_eq_of_relIndex_ne_zero h1 ha]
    exact hd
  · rw [endoscopicIndex, stableRootIndex, stableRootIndex, ← hmul]
    push_cast
    rw [mul_inv]

end Lattices

section Quotient

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {θ : Y →+ Y}

/-- The classes `q ∈ Z_J / Z_R` on which `α_i^∨` is trivial. -/
def rootKernelClasses (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι) (i : ι) :
    Set (dualCentreQuotient P θ J R) :=
  {q | ((Quotient.out q : dualFixedCentre P θ J) : Multiplicative Y →* ℂˣ)
    (ofAdd (P.coroot i)) = 1}

/-- There are `k_R(i)` classes in `Z_J / Z_R` on which `α_i^∨` is trivial. -/
theorem card_rootKernelClasses {J R : Set ι} {i : ι} (hiR : i ∈ R) :
    Nat.card (rootKernelClasses P θ J R i) = stableRootIndex P θ J R i := by
  have hle : dualFixedCentre P θ (insert i J) ≤ dualFixedCentre P θ J :=
    dualFixedCentre_anti (Set.subset_insert i J)
  let f : dualFixedCentre P θ (insert i J) →* dualCentreQuotient P θ J R :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion hle)
  have hker : f.ker = (dualFixedCentre P θ R).subgroupOf (dualFixedCentre P θ (insert i J)) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    simp only [f, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
  have hrange : ∀ q, q ∈ f.range ↔ q ∈ rootKernelClasses P θ J R i := by
    intro q
    rw [MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul
        ((dualFixedCentre P θ R).subgroupOf (dualFixedCentre P θ J)) (Subgroup.inclusion hle x)
      have hh' : f x = QuotientGroup.mk (Subgroup.inclusion hle x) := rfl
      change ((Quotient.out (f x) : dualFixedCentre P θ J) : Multiplicative Y →* ℂˣ)
        (ofAdd (P.coroot i)) = 1
      rw [hh', hh]
      have hhR : ((h : dualFixedCentre P θ J) : Multiplicative Y →* ℂˣ) ∈ dualFixedCentre P θ R :=
        Subgroup.mem_subgroupOf.mp h.2
      rw [Subgroup.coe_mul, MonoidHom.mul_apply, Subgroup.coe_inclusion,
        x.2.1 i (Set.mem_insert i J), hhR.1 i hiR, mul_one]
    · intro hq
      refine ⟨⟨(Quotient.out q : dualFixedCentre P θ J), ⟨?_, (Quotient.out q).2.2⟩⟩, ?_⟩
      · intro j hj
        rcases hj with rfl | hj
        · exact hq
        · exact (Quotient.out q).2.1 j hj
      · exact QuotientGroup.out_eq' q
  rw [stableRootIndex, Subgroup.relIndex, ← hker, Subgroup.index_ker]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => (hrange q).symm)

/-- A finite sum of a constant over a finite set. -/
theorem finsum_ite_mem {α : Type*} (S : Set α) (hS : S.Finite) (c : ℂ) :
    ∑ᶠ q, (if q ∈ S then c else 0) = (Nat.card S : ℂ) * c := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) ?_]
  · rw [Finset.sum_congr rfl fun q hq => if_pos ((Set.Finite.mem_toFinset hS).mp hq),
      Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
  · intro q hq
    rw [Function.mem_support] at hq
    rw [Set.Finite.coe_toFinset]
    by_contra hqS
    exact hq (if_neg hqS)

/-- The sums over `R ∖ J` of the Casimir functions as sums over the finite type `ι`. -/
theorem finsum_mem_diff_eq_sum [Fintype ι] (R J : Set ι) (F : ι → ℂ) :
    ∑ᶠ (i : ι) (_ : i ∈ R) (_ : i ∉ J), F i = ∑ i, if i ∈ R ∧ i ∉ J then F i else 0 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ R <;> by_cases h2 : i ∈ J <;> simp [h1, h2]

/-- The summand of the identity (4) attached to a class `q ∈ Z_J / Z_R`. -/
def decompositionSummand (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (q : dualCentreQuotient P θ J R) : ℂ :=
  (endoscopicIndex P θ R (Quotient.out q : dualFixedCentre P θ J) : ℂ) *
    stableCasimirFunction P θ J (endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J))
      δ H

/-- The term `q = 1` of the identity (4) is `SC_R`. -/
theorem decompositionSummand_one {J R : Set ι} (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) :
    decompositionSummand P θ J R δ H 1 = stableCasimirFunction P θ J R δ H := by
  have h1 : ((Quotient.out (1 : dualCentreQuotient P θ J R) : dualFixedCentre P θ J) :
      Multiplicative Y →* ℂˣ) ∈ dualFixedCentre P θ R := by
    have h := QuotientGroup.out_eq' (1 : dualCentreQuotient P θ J R)
    rw [QuotientGroup.eq_one_iff] at h
    exact Subgroup.mem_subgroupOf.mp h
  have hR : endoscopicRootSet P R
      (Quotient.out (1 : dualCentreQuotient P θ J R) : dualFixedCentre P θ J) = R := by
    ext i
    exact ⟨fun h => h.1, fun h => ⟨h, h1.1 i h⟩⟩
  rw [decompositionSummand, endoscopicIndex, hR, Subgroup.relIndex_self]
  simp

/-- For `q ≠ 1` the root set `R(q)` is a proper subset of `R`. -/
theorem endoscopicRootSet_ssubset {J R : Set ι} {q : dualCentreQuotient P θ J R} (hq : q ≠ 1) :
    endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J) ⊂ R := by
  refine ⟨fun j hj => hj.1, fun hsub => hq ?_⟩
  rw [← QuotientGroup.out_eq' q, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨fun i hi => (hsub hi).2, (Quotient.out q).2.2⟩

/-- If `a_J ≠ a_R + 1`, every summand of the identity (4) vanishes. -/
theorem decompositionSummand_eq_zero [Module.Finite ℤ Y] {J R : Set ι}
    (hd : ¬ dualSplitRank P θ J = dualSplitRank P θ R + 1) (δ : Multiplicative X →* ℂˣ)
    (H : X →+ ℝ) (q : dualCentreQuotient P θ J R) : decompositionSummand P θ J R δ H q = 0 := by
  by_cases h0 : (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ
      (endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J))) = 0
  · rw [decompositionSummand, endoscopicIndex, h0]
    simp
  · have h := dualSplitRank_eq_of_relIndex_ne_zero (fun j hj => hj.1) h0
    rw [decompositionSummand, stableCasimirFunction, if_neg (by rw [h]; exact hd), mul_zero]

end Quotient

section Decomposition

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {θ : Y →+ Y}

/-- The contribution of the root `α_i` to the summand of the class `q` in the identity (4) when
`a_J = a_R + 1`: `-k_R(i)⁻¹ |H(α_i)| (1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹` if `i ∈ R ∖ J` and
`α_i^∨` is trivial on `q`, and `0` otherwise. -/
def decompositionTerm (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (q : dualCentreQuotient P θ J R) (i : ι) : ℂ :=
  if i ∈ R ∧ i ∉ J ∧ q ∈ rootKernelClasses P θ J R i then
    -(((stableRootIndex P θ J R i : ℂ))⁻¹ *
      (((|H (P.root i)| : ℝ) : ℂ) * rootCasimirFactor P δ i))
  else 0

theorem decompositionSummand_eq_sum [Fintype ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (q : dualCentreQuotient P θ J R) :
    decompositionSummand P θ J R δ H q = ∑ i, decompositionTerm P θ J R δ H q i := by
  set s : Multiplicative Y →* ℂˣ :=
    ((Quotient.out q : dualFixedCentre P θ J) : Multiplicative Y →* ℂˣ) with hs_def
  have hs : s ∈ dualFixedCentre P θ J := (Quotient.out q).2
  have hmem : ∀ i, (i ∈ endoscopicRootSet P R s ∧ i ∉ J) ↔
      (i ∈ R ∧ i ∉ J ∧ q ∈ rootKernelClasses P θ J R i) := by
    intro i
    change (i ∈ R ∧ s (ofAdd (P.coroot i)) = 1) ∧ i ∉ J ↔
      i ∈ R ∧ i ∉ J ∧ s (ofAdd (P.coroot i)) = 1
    tauto
  rw [decompositionSummand, stableCasimirFunction]
  by_cases hc : dualSplitRank P θ J = dualSplitRank P θ (endoscopicRootSet P R s) + 1
  · rw [if_pos hc, finsum_mem_diff_eq_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [decompositionTerm]
    by_cases hi : i ∈ R ∧ i ∉ J ∧ q ∈ rootKernelClasses P θ J R i
    · rw [if_pos ((hmem i).mpr hi), if_pos hi]
      have h := (endoscopic_term hJ hJR hd hs hi.1 hi.2.1 hi.2.2).2
      rw [← h]
      ring
    · rw [if_neg (fun h => hi ((hmem i).mp h)), if_neg hi, mul_zero, neg_zero]
  · rw [if_neg hc, mul_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [decompositionTerm, if_neg]
    intro hi
    exact hc (endoscopic_term hJ hJR hd hs hi.1 hi.2.1 hi.2.2).1

theorem rootKernelClasses_finite [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    {i : ι} (hiR : i ∈ R) (hiJ : i ∉ J) : (rootKernelClasses P θ J R i).Finite := by
  have hk := stableRootIndex_ne_zero hJ hJR hd hiR hiJ
  rw [← card_rootKernelClasses hiR] at hk
  exact Set.finite_coe_iff.mp (Nat.card_ne_zero.mp hk).2

theorem decompositionTerm_finite_support [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (i : ι) :
    (Function.support fun q => decompositionTerm P θ J R δ H q i).Finite := by
  by_cases hi : i ∈ R ∧ i ∉ J
  · refine (rootKernelClasses_finite hJ hJR hd hi.1 hi.2).subset ?_
    intro q hq
    rw [Function.mem_support] at hq
    by_contra hqi
    exact hq (by rw [decompositionTerm, if_neg (fun h => hqi h.2.2)])
  · convert Set.finite_empty
    ext q
    simp only [Function.mem_support, Set.mem_empty_iff_false, iff_false, not_not]
    rw [decompositionTerm, if_neg (fun h => hi ⟨h.1, h.2.1⟩)]

theorem finsum_decompositionTerm [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (hd : dualSplitRank P θ J = dualSplitRank P θ R + 1)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (i : ι) :
    ∑ᶠ q, decompositionTerm P θ J R δ H q i =
      if i ∈ R ∧ i ∉ J then -(((|H (P.root i)| : ℝ) : ℂ) * rootCasimirFactor P δ i) else 0 := by
  by_cases hi : i ∈ R ∧ i ∉ J
  · rw [if_pos hi]
    have e : ∀ q, decompositionTerm P θ J R δ H q i =
        if q ∈ rootKernelClasses P θ J R i then
          -(((stableRootIndex P θ J R i : ℂ))⁻¹ *
            (((|H (P.root i)| : ℝ) : ℂ) * rootCasimirFactor P δ i)) else 0 := by
      intro q
      rw [decompositionTerm]
      by_cases hq : q ∈ rootKernelClasses P θ J R i
      · rw [if_pos ⟨hi.1, hi.2, hq⟩, if_pos hq]
      · rw [if_neg (fun h => hq h.2.2), if_neg hq]
    rw [finsum_congr e, finsum_ite_mem _ (rootKernelClasses_finite hJ hJR hd hi.1 hi.2),
      card_rootKernelClasses hi.1]
    have hk : (stableRootIndex P θ J R i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (stableRootIndex_ne_zero hJ hJR hd hi.1 hi.2)
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  · rw [if_neg hi]
    have e : ∀ q, decompositionTerm P θ J R δ H q i = 0 := by
      intro q
      rw [decompositionTerm, if_neg (fun h => hi ⟨h.1, h.2.1⟩)]
    rw [finsum_congr e, finsum_zero]

/-- The identity (4) of MW IX.2.2 in terms of `decompositionSummand`. -/
theorem casimirDecomposition_eq [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) :
    innerCasimirFunction P θ J R δ H = ∑ᶠ q, decompositionSummand P θ J R δ H q := by
  by_cases hd : dualSplitRank P θ J = dualSplitRank P θ R + 1
  · haveI := Fintype.ofFinite ι
    rw [finsum_congr (decompositionSummand_eq_sum hJ hJR hd δ H),
      finsum_sum_comm _ _ (fun i _ => decompositionTerm_finite_support hJ hJR hd δ H i),
      innerCasimirFunction, if_pos hd, finsum_mem_diff_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finsum_decompositionTerm hJ hJR hd δ H i]
    split_ifs <;> simp
  · rw [innerCasimirFunction, if_neg hd, finsum_congr (decompositionSummand_eq_zero hd δ H),
      finsum_zero]

theorem decompositionSummand_finite_support [Finite ι] [Module.Finite ℤ Y] {J R : Set ι}
    (hJ : IsLeviRootSet P θ J) (hJR : J ⊆ R) (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) :
    (Function.support (decompositionSummand P θ J R δ H)).Finite := by
  by_cases hd : dualSplitRank P θ J = dualSplitRank P θ R + 1
  · haveI := Fintype.ofFinite ι
    refine (Set.finite_iUnion fun i => decompositionTerm_finite_support hJ hJR hd δ H i).subset ?_
    intro q hq
    rw [Function.mem_support, decompositionSummand_eq_sum hJ hJR hd δ H q] at hq
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · convert Set.finite_empty
    ext q
    simp [decompositionSummand_eq_zero hd δ H q]

end Decomposition

end StableCasimir

open StableCasimir

/-- Mœglin–Waldspurger IX.2.2 (4): `C_R = ∑_{q ∈ Z_J / Z_R} i(R, q) SC_{R(q)}` for every `R ⊇ J`. -/
theorem casimirDecomposition : CasimirDecompositionStatement.{u} := by
  intro ι X Y _ _ _ _ _ P θ J hJ R hJR δ H
  exact casimirDecomposition_eq hJ hJR δ H

/-- Mœglin–Waldspurger IX.2.2, Proposition, at the level of functions: the recursion IX.2.1 (1)
with `δ^{G_R}_M(δ, Ω) = C_R` is solved by `SC_R`. -/
theorem stableCasimir : StableCasimirStatement.{u} := by
  intro ι X Y _ _ _ _ _ P θ J hJ δ H 𝓡 Sδ h𝓡J h𝓡s hrec
  have main : ∀ n : ℕ, ∀ R ∈ 𝓡, R.ncard = n → Sδ R = stableCasimirFunction P θ J R δ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R hR hn
      subst hn
      have hsum : (∑ᶠ (q : dualCentreQuotient P θ J R) (_ : q ≠ 1),
          (endoscopicIndex P θ R (Quotient.out q : dualFixedCentre P θ J) : ℂ) *
            Sδ (endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J))) =
          ∑ᶠ (q : dualCentreQuotient P θ J R) (_ : q ≠ 1),
            decompositionSummand P θ J R δ H q := by
        refine finsum_congr fun q => finsum_congr fun hq => ?_
        rw [decompositionSummand, ih _ (Set.ncard_lt_ncard (endoscopicRootSet_ssubset hq)
          (Set.toFinite R)) _ (h𝓡s R hR _ (Quotient.out q).2) rfl]
      rw [hrec R hR, hsum, casimirDecomposition_eq hJ (h𝓡J R hR) δ H,
        ← add_finsum_cond_ne 1 (decompositionSummand_finite_support hJ (h𝓡J R hR) δ H),
        decompositionSummand_one]
      ring
  exact fun R hR => main _ R hR rfl

/-- Mœglin–Waldspurger IX.2.2: the decomposition (4) and the Proposition at the level of
functions. -/
theorem stableCasimirProposition : StableCasimirPropositionStatement.{u} :=
  ⟨casimirDecomposition, stableCasimir⟩

end Langlands.Stabilization.Local.Archimedean

import Langlands.Covering.KazhdanPatterson.KPComparisonWordFamily
import Langlands.Covering.KazhdanPatterson.KPComparisonCentering

/-! # The socle of the reordered comparison word at an integer ratio -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

/-- In a permutation of `Fin (m + 1)`, a point whose value is smaller than the value at every other
point has value `0`. -/
theorem perm_apply_eq_zero_of_forall_lt {m : ℕ} (f : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (h : ∀ j, j ≠ i → f i < f j) : f i = 0 := by
  by_contra hne
  have hj : f.symm 0 ≠ i := by
    intro hj
    apply hne
    rw [← hj, Equiv.apply_symm_apply]
  have h' := h _ hj
  rw [Equiv.apply_symm_apply] at h'
  exact Fin.not_lt_zero _ h'

/-- In a permutation of `Fin (m + 1)`, a point whose value is larger than the value at every other
point has the last value. -/
theorem perm_apply_eq_last_of_forall_lt {m : ℕ} (f : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (h : ∀ j, j ≠ i → f j < f i) : f i = Fin.last m := by
  by_contra hne
  have hj : f.symm (Fin.last m) ≠ i := by
    intro hj
    apply hne
    rw [← hj, Equiv.apply_symm_apply]
  have h' := h _ hj
  rw [Equiv.apply_symm_apply] at h'
  exact absurd (Fin.le_last (f i)) (not_le.2 h')

/-- **First and last blocks from four precedence constraints.** Let `0 < k` and let `e` be a
permutation of `Fin (k + 2)` (the block `e i` sits at position `i`). Suppose that the blocks
`0, 1, …, k - 1` occur in this order, that `k - 1` and `k` both occur before `k + 1`, and that `0`
occurs before `k`. Then `e` puts the block `0` first and the block `k + 1` last. -/
theorem first_last_of_profilePrecedes {k : ℕ} (hk : 0 < k) (e : Equiv.Perm (Fin (k + 2)))
    (hchain : ∀ (p : ℕ) (hp : p + 1 < k),
      ProfilePrecedes e ⟨p, by omega⟩ ⟨p + 1, by omega⟩)
    (hlow : ProfilePrecedes e ⟨k - 1, by omega⟩ (Fin.last (k + 1)))
    (hmid : ProfilePrecedes e ⟨k, by omega⟩ (Fin.last (k + 1)))
    (hasc : ProfilePrecedes e ⟨0, by omega⟩ ⟨k, by omega⟩) :
    e 0 = 0 ∧ e (Fin.last (k + 1)) = Fin.last (k + 1) := by
  unfold ProfilePrecedes at hchain hlow hmid hasc
  have hmono : ∀ i j : ℕ, ∀ hij : i ≤ j, ∀ hj : j < k,
      e.symm ⟨i, by omega⟩ ≤ e.symm ⟨j, by omega⟩ := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (hchain j hj).le
  have hfirst : ∀ j : Fin (k + 2), j ≠ ⟨0, by omega⟩ →
      e.symm ⟨0, by omega⟩ < e.symm j := by
    intro j hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rcases lt_trichotomy j.val k with hjk | hjk | hjk
    · have h1 := hchain 0 (by omega)
      have h2 := hmono 1 j.val (by omega) hjk
      exact lt_of_lt_of_le h1 (h2.trans (le_of_eq (congrArg e.symm (Fin.ext rfl))))
    · have hj' : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hj']
      exact hasc
    · have hj' : j = Fin.last (k + 1) := Fin.ext (by simp; omega)
      rw [hj']
      exact hasc.trans hmid
  have hlast : ∀ j : Fin (k + 2), j ≠ Fin.last (k + 1) →
      e.symm j < e.symm (Fin.last (k + 1)) := by
    intro j hj
    have hjl : j.val ≠ k + 1 := fun h => hj (Fin.ext (by simpa using h))
    rcases lt_trichotomy j.val k with hjk | hjk | hjk
    · have h2 := hmono j.val (k - 1) (by omega) (by omega)
      exact lt_of_le_of_lt ((le_of_eq (congrArg e.symm (Fin.ext rfl))).trans h2) hlow
    · have hj' : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hj']
      exact hmid
    · omega
  have h0 := perm_apply_eq_zero_of_forall_lt e.symm ⟨0, by omega⟩ hfirst
  have hl := perm_apply_eq_last_of_forall_lt e.symm (Fin.last (k + 1)) hlast
  refine ⟨?_, ?_⟩
  · have h0' : e.symm 0 = 0 := h0
    exact ((Equiv.symm_apply_eq e).1 h0').symm
  · exact ((Equiv.symm_apply_eq e).1 hl).symm

/-- At a position `p < k`, the comparison word read through `reducibilityComparisonReorder k` has
the label `k - p`. -/
theorem reducibilityComparisonWord_reorder_of_lt {k : ℕ} (a : ℝ) {p : ℕ} (hp : p < k) :
    reducibilityComparisonWord k a (reducibilityComparisonReorder k ⟨p, by omega⟩) =
      (k : ℝ) - p := by
  have hlt : (⟨p, by omega⟩ : Fin (k + 2)) < ⟨k, by omega⟩ := Fin.mk_lt_mk.2 hp
  have hval : ((reducibilityComparisonReorder k ⟨p, by omega⟩ : Fin (k + 2)) : ℕ) = p + 1 :=
    Fin.coe_cycleRange_of_lt hlt
  have hne : reducibilityComparisonReorder k ⟨p, by omega⟩ ≠ 0 := by
    intro h0
    rw [h0] at hval
    simp at hval
  rw [reducibilityComparisonWord_of_ne_zero a hne, hval]
  push_cast
  ring

end Combinatorics

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- Twisting by `ν ^ x` and then by `ν ^ s` is the twist by `ν ^ (x + s)`, up to isomorphism. -/
def kpLineTwistTwistIso {r : ℕ} (s x : ℝ) (ρ : KPFamilyRep (KK) H c ε D r) :
    kpLineTwist H hn hA c hc ψ ε D s (kpLineTwist H hn hA c hc ψ ε D x ρ) ≅
      kpLineTwist H hn hA c hc ψ ε D (x + s) ρ :=
  letI := (D r).topology
  kpRealPowerTwistAddIso (inl ((GG) r)) (projection ((GG) r)) (D r).continuous_projection
      (projection_inl ((GG) r)) ε s x ρ ≪≫
    eqToIso (by rw [add_comm]; rfl)

set_option maxHeartbeats 4000000 in
omit [NeZero n] in
/-- **Ascending pairs on a cuspidal line.** If some metaplectic tensor product of `(ρ, ρ ν ^ s)` on
the shape `(r, r)` has reducible normalized induction, then for every real `x` so does some
metaplectic tensor product of `(ρ ν ^ x, ρ ν ^ (x + s))`. -/
theorem hasReducibleTensorInduction_ascending {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (s x : ℝ)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ))) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h) Nat.zero_lt_two
      (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h
        (kpLineTwist H hn hA c hc ψ ε D x ρ) (kpLineTwist H hn hA c hc ψ ε D (x + s) ρ)) := by
  obtain ⟨m, ω, τ, hτ, ht⟩ := hasReducibleTensorInduction_shift H hn hA c hc ψ ε D h ρ s x hred
  let B := Shahidi.twoBlocks r r h h
  refine ⟨m, ω, τ, ?_, ht⟩
  apply IsGenuineMetaplecticTensorProduct.of_block_isos B n ((GG) (r + r)) hn (D (r + r)) ε
    (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two _ hτ
  intro i
  refine Fin.cases (n := 1) ?_ (fun j => ?_) i
  · exact Iso.refl _
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact kpLineTwistTwistIso H hn hA c hc ψ ε D s x ρ

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **First and last blocks of the socle from four reducible pairs.** Let `0 < k` and let
`lam 0, …, lam (k+1)` be irreducible quasicuspidal genuine representations of the
Kazhdan–Patterson cover of rank `d`, each with a central character, on which the `n`-th power
`coverScalarPower _ n a` of a lifted scalar acts by pairwise distinct scalars `zf i`. Let `τ` be a
metaplectic tensor product of them on the uniform covered Levi with `k + 2` blocks, and `A` its
pullback to the covered standard Levi. Suppose that some metaplectic tensor product, on the
uniform two-block Levi, has reducible normalized induction for each of the ordered pairs
`(lam p, lam (p+1))` with `p + 1 < k`, `(lam (k-1), lam (k+1))`, `(lam k, lam (k+1))` and
`(lam 0, lam k)`. Then `A` has a regular central character, its normalized induction to the whole
cover has finite length and an irreducible socle `V`, and every Jacquet profile `e` of `V` puts
the block `0` first and the block `k + 1` last. -/
theorem exists_socle_first_last_of_reducible_pairs {d : ℕ} (hd : 0 < d) {k : ℕ} (hk : 0 < k)
    (lam : Fin (k + 2) → KPFamilyRep (KK) H c ε D d)
    (hlam : ∀ i, letI := (D d).topology; (lam i).obj.IsIrreducible)
    (hlamω : ∀ i, ∃ ω : Subgroup.center ((GG) d).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((GG) d).Extension) (v : (lam i).obj),
        (lam i).obj.representation (z : ((GG) d).Extension) v = (ω z : ℂ) • v)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((GG) d) (D d) hn (lam i).obj.representation)
    (a : Fˣ) (zf : Fin (k + 2) → ℂ)
    (hzf : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((GG) d) n a) v = zf i • v)
    (hzinj : Function.Injective zf)
    (hchain : ∀ (p : ℕ) (hp : p + 1 < k),
      HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd) Nat.zero_lt_two
        (fun t => lam (![⟨p, by omega⟩, ⟨p + 1, by omega⟩] t)))
    (hlow : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd)
      Nat.zero_lt_two (fun t => lam (![⟨k - 1, by omega⟩, Fin.last (k + 1)] t)))
    (hmid : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd)
      Nat.zero_lt_two (fun t => lam (![⟨k, by omega⟩, Fin.last (k + 1)] t)))
    (hasc : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd)
      Nat.zero_lt_two (fun t => lam (![⟨0, by omega⟩, ⟨k, by omega⟩] t)))
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform (k + 2) d hd)
        (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c)
      ((GG) ((k + 2) * d)) (MonoidHom.id _) ((BlockShape.uniform (k + 2) d hd).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) ((k + 2) * d)).Extension →* ℂˣ)
    (τ : letI := (D ((k + 2) * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
        (BlockShape.uniform (k + 2) d hd) ((GG) ((k + 2) * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) d hd) n
      ((GG) ((k + 2) * d)) hn (D ((k + 2) * d)) ε
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) (by change 0 < k + 2; omega)
      lam ωτ τ) :
    letI : TopologicalSpace ((GG) ((k + 2) * d)).Extension := (D ((k + 2) * d)).topology
    let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * d)) (D ((k + 2) * d))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))) τ.obj
    ∃ (χ : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * d))
        (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))) →* ℂˣ)
      (V : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * d)) Finset.univ)),
      (∀ (t : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * d))
          (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))))
          (v : A), A.representation (t : kpStandardLevi _ _) v = (χ t : ℂ) • v) ∧
      IsKPUniformRegularCharacter hd ((GG) ((k + 2) * d)) χ ∧
      ((kpLeviInduction ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
        (Finset.subset_univ _)).obj A).HasFiniteLength ∧
      IsIrreducibleSocle ((kpLeviInduction ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
        (Finset.subset_univ _)).obj A).representation V.representation ∧
      ∀ e : Equiv.Perm (Fin (k + 2)),
        HasKPUniformProfile hd ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn A V e →
          e 0 = 0 ∧ e (Fin.last (k + 1)) = Fin.last (k + 1) := by
  let : TopologicalSpace ((GG) ((k + 2) * d)).Extension := (D ((k + 2) * d)).topology
  intro A
  have hB0 : 0 < (BlockShape.uniform (k + 2) d hd).length := by change 0 < k + 2; omega
  have hAirr : A.IsIrreducible :=
    (smoothPullback_isIrreducible_iff _ τ.obj).mpr hτ.1
  have hAc : IsKPStandardCuspidal ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) A :=
    isKPStandardCuspidal_pullback_of_tensor' (hn := hn) (H := H) (c := c) (ε := ε) (hA := hA)
      ((GG) ((k + 2) * d)) (D ((k + 2) * d))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))
      (BlockShape.uniform (k + 2) d hd)
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) hB0
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) mτ
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) lam (fun i => hlamq i) ωτ τ hτ
  obtain ⟨χ, -, hχ⟩ := exists_kpLeviCentralCharacter ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
    (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) A hAirr
  have hzτ : ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower (BlockShape.uniform (k + 2) d hd)
        ((GG) ((k + 2) * d)) (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ
          n i a) v = zf i • v := fun i =>
    hτ.blockScalarPower_action (BlockShape.uniform (k + 2) d hd) n ((GG) ((k + 2) * d)) hn
      (D ((k + 2) * d)) ε (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) hB0 i a (zf i) (hzf i)
  have hreg : IsKPUniformRegularCharacter hd ((GG) ((k + 2) * d)) χ :=
    isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible hd ((GG) ((k + 2) * d))
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ (D ((k + 2) * d))
      τ.obj hτ.1 a zf hzinj hzτ χ hχ
  obtain ⟨hfin, V, hV, -⟩ := kpUniformInduction_isIrreducibleSocle_of_regular hd
    ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn A hAirr hAc χ hχ hreg
  refine ⟨χ, V, hχ, hreg, hfin, hV, ?_⟩
  intro e he
  -- the block permutation carrying the positions `0, 1` to two given blocks
  let o : Fin (k + 2) := ⟨0, by omega⟩
  let l : Fin (k + 2) := ⟨1, by omega⟩
  have hol : o ≠ l := Fin.ne_of_val_ne Nat.zero_ne_one
  have step : ∀ i j : Fin (k + 2), i < j →
      HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd) Nat.zero_lt_two
        (fun t => lam (![i, j] t)) → ProfilePrecedes e i j := by
    intro i j hij hred
    let x := Equiv.swap o i j
    let g : Equiv.Perm (Fin (k + 2)) := Equiv.swap o i * Equiv.swap l x
    have hx : x ≠ o := by
      intro hxo
      have h' : j = Equiv.swap o i o := (Equiv.swap_apply_eq_iff).1 hxo
      rw [Equiv.swap_apply_left] at h'
      exact hij.ne h'.symm
    have hg0 : g ⟨0, by omega⟩ = i := by
      change Equiv.swap o i (Equiv.swap l x o) = i
      rw [Equiv.swap_apply_of_ne_of_ne hol hx.symm, Equiv.swap_apply_left]
    have hg1 : g ⟨0 + 1, by omega⟩ = j := by
      change Equiv.swap o i (Equiv.swap l x l) = j
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    have hfam : (fun t : Fin (BlockShape.uniform 2 d hd).length => lam (![i, j] t)) =
        fun t => lam (g ⟨0 + t.val, by have := t.isLt; change t.val < 2 at this; omega⟩) := by
      funext t
      have ht := t.isLt
      change t.val < 2 at ht
      rcases t with ⟨t, ht'⟩
      interval_cases t
      · change lam i = lam (g ⟨0 + 0, _⟩)
        rw [hg0]
      · change lam j = lam (g ⟨0 + 1, _⟩)
        rw [hg1]
    rw [hfam] at hred
    obtain ⟨mB, ω₂, τ₂, hτ₂, hred2⟩ := hred
    have hz : zf (g ⟨0, by omega⟩) ≠ zf (g ⟨0 + 1, by omega⟩) := by
      rw [hg0, hg1]
      exact hzinj.ne hij.ne
    have hnot := not_isIrreducible_kpLeviInduction_conjugate_adjacentMerge hζ H hH hn hA c hc ψ
      hψ ε D hd (p := 0) (by omega) lam hlam hlamω hlamq a zf hzf g hz mB ω₂ τ₂ hτ₂ hred2 mτ ωτ
      τ hτ
    have hg : g ⟨0, by omega⟩ < g ⟨0 + 1, by omega⟩ := by
      rw [hg0, hg1]
      exact hij
    have h := HasKPUniformProfile.conj_lt_of_not_isIrreducible hd ((GG) ((k + 2) * d))
      (D ((k + 2) * d)) hn (p := 0) (by omega) A hAirr hAc χ hχ hreg hfin V hV g hg hnot e he
    unfold ProfilePrecedes at h ⊢
    rwa [hg0, hg1] at h
  refine first_last_of_profilePrecedes hk e (fun p hp => ?_) ?_ ?_ ?_
  · exact step _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self p)) (hchain p hp)
  · exact step _ _ (Fin.lt_def.2 (show k - 1 < k + 1 by omega)) hlow
  · exact step _ _ (Fin.lt_def.2 (show k < k + 1 by omega)) hmid
  · exact step _ _ (Fin.mk_lt_mk.2 hk) hasc

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The socle of the reordered comparison word at an integer ratio.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r`, let `0 < s` and
`0 < k`, and suppose that some metaplectic tensor products of `(ρ, ρ ν ^ s)` and of
`(ρ, ρ ν ^ (s (k + 1)))` on the shape `(r, r)` have reducible normalized induction. Let `τ` be any
metaplectic tensor product, on the uniform covered Levi with `k + 2` blocks, of the comparison word
with `a = k + 1` read through `reducibilityComparisonReorder k`, that is of the twists of `ρ` by
`ν ^ (s x)` for the labels `x = k, k - 1, …, 1, k + 1, 0`, and let `A` be its pullback. Then `A`
has a regular central character, its normalized induction to the whole cover has finite length
and an irreducible socle `V`, and every Jacquet profile `e` of `V` puts the block `0` first and the
block `k + 1` last. -/
theorem integerComparisonWordFamily_exists_socle {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ)))
    (hred' : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D (s * ((k : ℝ) + 1)) ρ)))
    (b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform (k + 2) r h)
        (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c)
      ((GG) ((k + 2) * r)) (MonoidHom.id _) ((BlockShape.uniform (k + 2) r h).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
    (τ : letI := (D ((k + 2) * r)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
        (BlockShape.uniform (k + 2) r h) ((GG) ((k + 2) * r))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n
      ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
      (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
      (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k j)) ωτ τ) :
    letI : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
    let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))) τ.obj
    ∃ (χ : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * r))
        (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))) →* ℂˣ)
      (V : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * r)) Finset.univ)),
      (∀ (t : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * r))
          (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))))
          (v : A), A.representation (t : kpStandardLevi _ _) v = (χ t : ℂ) • v) ∧
      IsKPUniformRegularCharacter h ((GG) ((k + 2) * r)) χ ∧
      ((kpLeviInduction ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
        (Finset.subset_univ _)).obj A).HasFiniteLength ∧
      IsIrreducibleSocle ((kpLeviInduction ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
        (Finset.subset_univ _)).obj A).representation V.representation ∧
      ∀ e : Equiv.Perm (Fin (k + 2)),
        HasKPUniformProfile h ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn A V e →
          e 0 = 0 ∧ e (Fin.last (k + 1)) = Fin.last (k + 1) := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let lam : Fin (k + 2) → KPFamilyRep (KK) H c ε D r := fun j =>
    comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1) (reducibilityComparisonReorder k j)
  obtain ⟨z₀, hz₀0, hz₀⟩ := exists_coverScalarPower_scalar H hn hA c hc ψ ε D ρ hirr b
  let base := LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r))
  have hbase0 : 0 < base := by
    apply AbsoluteValue.pos
    exact pow_ne_zero _ b.ne_zero
  have hbase1 : base < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r)) < 1
    rw [AbsoluteValue.map_pow]
    have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hb hnr
  let zf : Fin (k + 2) → ℂ := fun j =>
    ((base ^ (s * reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k j)) : ℝ) : ℂ) * z₀
  have hzf : ∀ j, ∀ v : (lam j).obj, (lam j).obj.representation
      (coverScalarPower ((GG) r) n b) v = zf j • v := fun j =>
    comparisonWordFamily_coverScalarPower H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1) b z₀ hz₀
      (reducibilityComparisonReorder k j)
  have hzinj : Function.Injective zf :=
    (comparisonWordScalar_injective (show (k : ℝ) < (k : ℝ) + 1 by linarith) hs.ne' hbase0
      hbase1 hz₀0).comp (reducibilityComparisonReorder k).injective
  have hlam : ∀ j, (lam j).obj.IsIrreducible := fun j =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε _ ρ).mpr hirr
  have hlamq : ∀ j, IsKPQuasicuspidal ((GG) r) (D r) hn (lam j).obj.representation := fun j =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ.obj.representation).mpr hq
  have hlamω : ∀ j, ∃ ω : Subgroup.center ((GG) r).Extension →* ℂˣ,
      ∀ (z : Subgroup.center ((GG) r).Extension) (v : (lam j).obj),
        (lam j).obj.representation (z : ((GG) r).Extension) v = (ω z : ℂ) • v := fun j =>
    exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) (lam j).obj (hlam j)
  have hlast : reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k (Fin.last (k + 1))) = 0 := by
    have hl : (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, by omega⟩ := rfl
    rw [hl, reducibilityComparisonReorder_apply_last, reducibilityComparisonWord_last]
  have hself : reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k ⟨k, by omega⟩) = (k : ℝ) + 1 := by
    rw [reducibilityComparisonReorder_apply_self, reducibilityComparisonWord_zero]
  -- the consecutive descending pairs `(k - p, k - p - 1)`
  have hchain : ∀ (p : ℕ) (hp : p + 1 < k),
      HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h) Nat.zero_lt_two
        (fun t => lam (![⟨p, by omega⟩, ⟨p + 1, by omega⟩] t)) := by
    intro p hp
    have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
      s (s * ((k : ℝ) - p - 1)) hred
    refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_
      hdesc
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨p, by omega⟩)) ρ = _
      rw [reducibilityComparisonWord_reorder_of_lt _ (show p < k by omega)]
      congr 1
      ring
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨p + 1, by omega⟩)) ρ = _
      rw [reducibilityComparisonWord_reorder_of_lt _ (show p + 1 < k by omega)]
      congr 1
      push_cast
      ring
  -- the descending pair `(1, 0)`
  have hlow : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h)
      Nat.zero_lt_two (fun t => lam (![⟨k - 1, by omega⟩, Fin.last (k + 1)] t)) := by
    have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
      s 0 hred
    refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_
      hdesc
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨k - 1, by omega⟩)) ρ = _
      rw [reducibilityComparisonWord_reorder_of_lt _ (show k - 1 < k by omega),
        Nat.cast_sub (show 1 ≤ k by omega)]
      congr 1
      push_cast
      ring
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k (Fin.last (k + 1)))) ρ = _
      rw [hlast, mul_zero]
  -- the descending pair `(k + 1, 0)`
  have hmid : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h)
      Nat.zero_lt_two (fun t => lam (![⟨k, by omega⟩, Fin.last (k + 1)] t)) := by
    have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
      (s * ((k : ℝ) + 1)) 0 hred'
    refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_
      hdesc
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨k, by omega⟩)) ρ = _
      rw [hself, zero_add]
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k (Fin.last (k + 1)))) ρ = _
      rw [hlast, mul_zero]
  -- the ascending pair `(k, k + 1)`
  have hasc : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h)
      Nat.zero_lt_two (fun t => lam (![⟨0, by omega⟩, ⟨k, by omega⟩] t)) := by
    have hup := hasReducibleTensorInduction_ascending H hn hA c hc ψ ε D h ρ s (s * k) hred
    refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_
      hup
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨0, by omega⟩)) ρ = _
      rw [reducibilityComparisonWord_reorder_of_lt _ hk]
      congr 1
      push_cast
      ring
    · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k ⟨k, by omega⟩)) ρ = _
      rw [hself]
      congr 1
      ring
  exact exists_socle_first_last_of_reducible_pairs hζ H hH hn hA c hc ψ hψ ε D h hk lam hlam
    hlamω hlamq b zf hzf hzinj hchain hlow hmid hasc mτ ωτ τ hτ

end KPFamily

end Langlands.KazhdanPatterson

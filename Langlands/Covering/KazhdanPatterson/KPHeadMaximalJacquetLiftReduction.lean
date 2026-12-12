import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftStatement
import Langlands.Covering.KazhdanPatterson.KPJacquetTensorTransferStatement
import Langlands.Covering.KazhdanPatterson.KPHeadJacquetLinearData
import Langlands.Group.GL.RankReindex

/-! # Reduction of the maximal Jacquet formula for lifts of segment heads -/

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open HeadJacquet
open Langlands.Classification.SegmentSocleJacquetReduction (nontrivial_of_isIrreducible)

attribute [local instance] trivialCoefficientAction

/-- The linear classification of segment heads and Jacquet transfer for standard Levi
subgroups imply the maximal Jacquet formula and recovery of the ordered subsegments. -/
theorem kpHeadMaximalJacquetLift_of_transfer
    (hSQ : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (hJ : KPJacquetTensorTransferStatement) : KPHeadMaximalJacquetLiftStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T Δ A hrep ωρ hωρ π hp ω hω htriv r hΔ
  subst r
  intro Q L _ hL hLift
  rw [GeneralLinear.reindex_finCongr_rfl] at hLift
  have transfer := fun (B : BlockShape Δ.degree) (hB : 0 < B.length) =>
    hJ F n hζ hn hA H hH c hc ψ hψ D ε Δ.degree B hB π ω ((hSQ F).2.1 Δ π hp)
      hω htriv L hL hLift
  have hall := whole_power hSQ Δ A hrep ωρ hωρ π hp ω hω n (NeZero.pos n) htriv
  have factors := pair_factors hSQ Δ A hrep ωρ hωρ π hp
  constructor
  · intro l hl hlr
    let B := BlockShape.ofPair l (Δ.degree - l) hl (Nat.sub_pos_of_lt hlr)
      (Nat.add_sub_cancel' hlr.le)
    have ht := transfer B Nat.zero_lt_two
    by_cases hd : Δ.rank ∣ l
    · obtain ⟨Γ, hΓ, τ, χ, he, hχ, _, hv, hlen, hcut⟩ :=
        factors l _ hl (Nat.sub_pos_of_lt hlr) (Nat.add_sub_cancel' hlr.le) hd
      have criterion := (ht.2 τ χ he hχ).1
      constructor
      · intro hnon
        refine ⟨hd, fun ζ => ?_⟩
        exact (congrArg (fun k : ℕ => ωρ ζ ^ k) hlen.symm).trans
          ((hv 0 n (NeZero.pos n) ζ).symm.trans (criterion.mp hnon (0 : Fin 2) ζ))
      · rintro ⟨_, hpow⟩
        apply criterion.mpr
        intro i ζ
        change Fin 2 at i
        have h0 : ωρ ζ ^ (Γ 0).length = 1 := hlen.symm ▸ hpow ζ
        have h1 := hall ζ
        rw [← hcut.2.2, pow_add, h0, one_mul] at h1
        exact (hv i n (NeZero.pos n) ζ).trans (by fin_cases i <;> assumption)
    · have hzero := ht.1 (zero_of_not_dvd T Δ π hp B (0 : Fin 2) hd)
      exact ⟨fun hnon => (not_nontrivial_iff_subsingleton.mpr hzero hnon).elim,
        fun h => (hd h.1).elim⟩
  · intro Δ₁ Δ₂ π₁ π₂ ω₁ ω₂ hp₁ hω₁ hz₁ hp₂ hω₂ hz₂ r₁ r₂ hr₁ hr₂ h₁ h₂ h
    subst r₁
    subst r₂
    intro σ₁ σ₂ _ _ hl₁ hl₂ ωt m hm
    rw [GeneralLinear.reindex_finCongr_rfl] at hl₁ hl₂
    let B := BlockShape.ofPair Δ₁.degree Δ₂.degree hr₁ hr₂ h
    have ht := transfer B Nat.zero_lt_two
    have hd : Δ.rank ∣ Δ₁.degree := by
      by_contra hnd
      have hzero := ht.1 (zero_of_not_dvd T Δ π hp B (0 : Fin 2) hnd)
      exact not_nontrivial_iff_subsingleton.mpr hzero (nontrivial_of_isIrreducible _ hm.1)
    obtain ⟨Γ, hΓ, τ, χ, he, hχ, hhead, _, _, hcut⟩ :=
      factors _ _ hr₁ hr₂ h hd
    let σ := blockPairFamily (T := fun s => KPGenuineSmoothRep.{0,0} (G s) (D s).topology ε)
      hr₁ hr₂ h σ₁ σ₂
    let ρ := blockPairFamily (T := fun s => SmoothRep.{0,0,0} ℂ (GeneralLinear s F))
      hr₁ hr₂ h π₁ π₂
    let ξ := blockPairFamily (T := fun _ => Fˣ →* ℂˣ) hr₁ hr₂ h ω₁ ω₂
    have heq := (ht.2 τ χ he hχ).2 σ ρ ξ (by
      intro i
      change Fin 2 at i
      fin_cases i
      · exact ⟨(hSQ F).2.1 Δ₁ π₁ hp₁, hω₁, hz₁, hl₁⟩
      · exact ⟨(hSQ F).2.1 Δ₂ π₂ hp₂, hω₂, hz₂, hl₂⟩) ωt m hm
    have e₁ := segment_eq T (Γ 0) Δ₁ _ (hΓ 0) rfl (τ (0 : Fin 2)) π₁ (hhead 0) hp₁
      (heq (0 : Fin 2))
    have e₂ := segment_eq T (Γ 1) Δ₂ _ (hΓ 1) rfl (τ (1 : Fin 2)) π₂ (hhead 1) hp₂
      (heq (1 : Fin 2))
    rw [← e₁, ← e₂]
    exact hcut

end Langlands.KazhdanPatterson

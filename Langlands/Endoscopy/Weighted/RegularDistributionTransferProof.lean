import Langlands.Endoscopy.Weighted.RegularDistributionTransfer
import Langlands.Endoscopy.Weighted.PairedTransferProof
import Langlands.Endoscopy.Nonstandard.FixedOrbitIndex
import Langlands.Endoscopy.Nonstandard.DualCenterLatticeComparison

/-! # Transfer on the span of stable regular orbital distributions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard SimultaneousTransfer OrbitalGerm

universe u v w s

theorem exists_center_clearing {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) : Nonempty D.Clearing := by
  let n := ∏ i, (D.b i).den
  have hn : 0 < n := Finset.prod_pos fun i _ => (D.b i).den_pos
  have h (i : Ω) : ∃ k : ℕ, (k : ℚ) = n * D.b i := by
    obtain ⟨q, hq⟩ : (D.b i).den ∣ n :=
      Finset.dvd_prod_of_mem (fun j => (D.b j).den) (Finset.mem_univ i)
    refine ⟨q * (D.b i).num.toNat, ?_⟩
    have hi := Rat.num_nonneg.mpr (D.positive i).le
    rw [hq, Nat.cast_mul, Nat.cast_mul, mul_comm _ (q : ℚ), mul_assoc, Rat.den_mul_eq_num,
      ← Int.cast_natCast (R := ℚ) (D.b i).num.toNat, Int.toNat_of_nonneg hi]
  choose k hk using h
  exact ⟨⟨n, hn, k, hk⟩⟩

section

-- The universe parameters of `RegularDistributionTransferStatement`, in its order.
universe u_1 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_2 u_20 u_21 u_22 u_23 u_24
  u_25 u_26 u_27 u_28 u_29 u_3 u_30 u_31 u_32 u_33 u_34 u_35 u_36 u_37 u_38 u_39
  u_4 u_5 u_6 u_7 u_8 u_9

theorem regularDistributionTransfer {A : BasedDatum.{u_2,u_3,u_4}}
    {B : BasedDatum.{u_5,u_6,u_7}} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {Ω : Type u_1} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [CharZero L] {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation.{u,w,u_8,u_9,u_10,u_11,u_12,u_13,u_14,u_15,u_16,u_17,u_18,u_19,
      u_20,u_21,u_2,u_3,u_4,u_5,u_6,u_7} M π)
    (Y : PairedLieEvaluation.{s,w,u_22,u_23,u_24,u_25,u_26,u_27,u_28,u_29,u_30,u_31,u_32,u_33,
      u_34,u_35,u_2,u_3,u_4,u_5,u_6,u_7} M π')
    (D : Tests.{u_36,u_37}) (E : Tests.{u_38,u_39})
    (i : RegularParameter π' ρ.first M.first → D.Index)
    (j : RegularParameter π' ρ.second M.second → E.Index)
    (J : Dist D →ₗ[ℂ] Dist E) (S : Unramified.Form D) (T : Unramified.Form E) :
    RegularDistributionTransferStatement M m P Q X Y D E i j J S T := by
  refine ⟨exists_center_clearing _, ?_⟩
  intro N
  have hc := (DualCenterData.latticeComparison (matchedCenter m) N ρ M (fixedOrbitIndex m)).1
  refine ⟨hc, ?_⟩
  intro hlt ho hs hx hJ hS hT U
  have hr := ((pairedTransfer M P Q X Y hlt).2.2 ho).2.2.1 hs hx
  constructor
  · unfold regularSpan
    rw [Submodule.map_span]
    simp only [Set.image_image, hJ]
  · intro δ hδ
    refine LinearMap.eqOn_span (f := S) (g := (N.coefficient : ℂ) • T.comp J) ?_ hδ
    rintro _ ⟨_, ⟨b, _, rfl⟩, rfl⟩
    change S (D.eval (i b)) = (N.coefficient : ℂ) * T (J (D.eval (i b)))
    rw [hS, hJ, hT, hc]
    exact hr b

end

end Langlands.Endoscopy.Weighted

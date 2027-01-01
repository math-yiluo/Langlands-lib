import Langlands.Endoscopy.Rigid.Global.LocalCanonical
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.Endoscopy.TransferFactor.ADataChangeEvaluation
import Langlands.Endoscopy.TransferFactor.TorusLocalization

/-! # Archimedean sign representatives in the rigid Tate cup product -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.InfiniteCup

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality NumberField Galois GaloisCohomology ProfiniteCohomology ClassFieldTheory.Local
open ArchimedeanGalois Representation
open scoped _root_.CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] (v : InfinitePlace F)

local notation "L" => v.Completion
local notation "K" => AlgebraicClosure v.Completion
local notation "Γ" => Gal(AlgebraicClosure v.Completion/v.Completion)

theorem arch : Nonempty (L ≃+* ℝ) ∨ Nonempty (L ≃+* ℂ) := by
  rcases v.isReal_or_isComplex with hr | hc
  · exact Or.inl ⟨InfinitePlace.Completion.ringEquivRealOfIsReal hr⟩
  · exact Or.inr ⟨InfinitePlace.Completion.ringEquivComplexOfIsComplex hc⟩

variable [NumberField F]

abbrev level : Level L K := archimedeanLevel (arch v)

/-- The sign cocycle on the full Galois quotient, including the trivial quotient. -/
def sign (a b : (level v).Quot) : Kˣ := if a = 1 ∨ b = 1 then 1 else -1

theorem mk_injective : Function.Injective (QuotientGroup.mk : Γ → (level v).Quot) := by
  intro σ τ h
  rw [QuotientGroup.eq] at h
  exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp h)

theorem mk_one_iff (σ : Γ) : (QuotientGroup.mk σ : (level v).Quot) = 1 ↔ σ = 1 :=
  (mk_injective v).eq_iff

theorem fundamental : IsFundamentalCocycle (placeInvariant (.inl v)) (level v) (sign v) := by
  change IsFundamentalCocycle (realInvariant v) (level v) (sign v)
  have : DiscreteTopology Γ := discreteTopology_of_archimedean (arch v)
  have hbot : ((level v).subgroup : Subgroup Γ) = ⊥ := rfl
  refine ⟨fun σ hσ _ _ => ?_, ?_⟩
  · rw [hbot, Subgroup.mem_bot] at hσ
    subst σ
    exact Units.ext rfl
  rw [show ((level v).subgroup : Subgroup Γ).index = Nat.card Γ from Subgroup.index_bot]
  rcases arch v with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have hneg : conj («K» := K) e • (-1 : Kˣ) = -1 := by
      rw [conj_smul_units_of_pow_eq_one e two_pos (neg_one_sq), inv_neg_one]
    have hc : IsTwoCocycle (orderTwoCocycle (conj («K» := K) e) (-1 : Kˣ)) :=
      isTwoCocycle_orderTwoCocycle (eq_one_or_eq_conj e) (conj_ne_one e) (conj_mul_self e) hneg
    have he : (fun σ τ : Γ => sign v σ τ) = orderTwoCocycle (conj («K» := K) e) (-1 : Kˣ) := by
      funext σ τ
      rcases eq_one_or_eq_conj e σ with rfl | rfl <;>
        rcases eq_one_or_eq_conj e τ with rfl | rfl <;>
        simp only [sign, mk_one_iff, orderTwoCocycle, conj_ne_one, Ne.symm (conj_ne_one e),
          or_true, true_or, and_true, and_false, ite_true, ite_false, or_self]
    rw [he, card_eq_two_of_real e, Nat.cast_ofNat, hasInvariant_iff _ hc]
    have hn := not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hc
      (orderTwoValue_orderTwoCocycle (conj_ne_one e) _)
    exact ⟨hc, ite_eq_right (mt (isTwoCoboundary_iff _ hc).2 hn)⟩
  · have hu : Subsingleton Γ :=
      ⟨fun σ τ => (eq_one_of_complex e σ).trans (eq_one_of_complex e τ).symm⟩
    have he : (fun σ τ : Γ => sign v σ τ) = fun _ _ => 1 := by
      funext σ τ
      exact ite_eq_left (Or.inl ((mk_one_iff v σ).mpr (eq_one_of_complex e σ)))
    have h1 : rationalClass 1 = 0 :=
      (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mpr ⟨1, by simp⟩
    rw [he, Nat.card_eq_one_iff_unique.mpr ⟨hu, inferInstance⟩, Nat.cast_one, div_one, h1]
    exact ⟨⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩,
      hasInvariant_one (isLocalInvariant_placeInvariant (.inl v))⟩

/-- The cup cochain evaluates the cocharacter at minus one on complex conjugation. -/
theorem cup_apply (T : CommGroupScheme (Spec (CommRingCat.of L))) (x : Ylat L K T) (σ : Γ) :
    tateNakayamaCochain (level v) (sign v) x σ = ite (σ = 1) 1
      (WeilGm.cocharacterValue L K T (CommGroupScheme.groupHom x) K (-1)) := by
  unfold tateNakayamaCochain
  by_cases hσ : σ = 1
  · simp [sign, hσ, cocharacterEval_one]
  rw [ite_eq_right hσ]
  obtain ⟨e, he⟩ : ∃ e : L ≃+* ℝ, σ = conj e := by
    rcases arch v with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨e, (eq_one_or_eq_conj e σ).resolve_left hσ⟩
    · exact (hσ (eq_one_of_complex e σ)).elim
  let a : (level v).Quot := QuotientGroup.mk σ
  have hout : Quotient.out a = σ := mk_injective v (Quotient.out_eq a)
  rw [Finset.prod_eq_single a]
  · have hs : sign v σ a = -1 := ite_eq_right (not_or.mpr ⟨mt (mk_one_iff v σ).mp hσ,
      mt (mk_one_iff v σ).mp hσ⟩)
    rw [hout, hs, he, conj_mul_self, map_one, Module.End.one_apply,
      TransferFactor.ADataChange.eval_eq]
  · intro b _ hb
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective b
    have ht : τ = 1 := (eq_one_or_eq_conj e τ).resolve_right fun h =>
      hb (congrArg QuotientGroup.mk (h.trans he.symm))
    rw [ht, sign, ite_eq_left (Or.inr ((mk_one_iff v 1).mpr rfl)), cocharacterEval_one]
  · simp

end Langlands.Endoscopy.Rigid.Global.InfiniteCup

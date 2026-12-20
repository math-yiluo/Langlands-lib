import Langlands.Endoscopy.Real.ProductRealForms
import Langlands.Endoscopy.Real.ProductRowSum
import Langlands.Endoscopy.Real.ProductRealScale
import Langlands.Endoscopy.Parameter.ParityCharacterTwist

/-! # The real standard image at the prescribed weights -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM Blocks

universe u v w
variable {s : Shape} {m n : ℕ} {k : s.I → ℕ}

/-- First keep the full determinant on the right side, in either dimension. -/
theorem realSides (hs : DirectSumLStatement.{0}) (h : ∀ i, (s.kind i).Weight (k i))
    (r : Fin (2 * m) ≃ SIndex s) (q : Fin n ≃ OIndex s) :
    ∃ (α : LRep .archimedean RealWeil (2 * m)) (β : LRep .archimedean RealWeil n),
      ForOddSO m α.val ∧ HasParity (.untwisted _) β.val 1 ∧
      GeneralLinearGroup.det.comp β.val = realMark s.eta ∧ Presents s (realSum s k) α β 1 := by
  let ρ := fun i : s.I => rowRep (s.kind i) (k i)
  obtain ⟨α, ha⟩ := exists_assembled hs (fun i : Symplectic s => ρ i.1) r
  obtain ⟨β, hb⟩ := exists_assembled hs (fun i : OrthogonalSide s => ρ i.1) q
  have hp : Presents s (realSum s k) α β 1 := by
    have he : realRows s k = fun i => lClassOf (ρ i) :=
      funext fun i => (rowRep_class _ _).symm
    rw [realSum, he]
    exact presents_of_assembled ρ ha hb
  have hd : GeneralLinearGroup.det.comp α.val = 1 := by
    apply MonoidHom.ext
    intro t
    rw [MonoidHom.comp_apply, ha.det, MonoidHom.one_apply]
    apply Finset.prod_eq_one
    intro i _
    rw [← MonoidHom.comp_apply, show GeneralLinearGroup.det.comp (ρ i.1).val = _ from
      rowRep_det (h i.1), i.2, Kind.detSign, map_one, MonoidHom.one_apply]
  refine ⟨α, β, ⟨ha.parity (.inr rfl) ?_, hd⟩, hb.parity (.inl rfl) ?_, ?_, hp⟩
  · intro i
    have he := rowRep_parity (h i.1)
    rw [ite_eq_left i.2] at he
    exact he
  · intro i
    have he := rowRep_parity (h i.1)
    rw [ite_eq_right i.2] at he
    exact he
  · apply MonoidHom.ext
    intro t
    have he := hp.det t
    rw [sumDet_realSum s k h, ← MonoidHom.comp_apply GeneralLinearGroup.det α.val, hd,
      MonoidHom.one_apply, one_pow, one_mul, one_mul] at he
    exact he.symm

/-- Move the right determinant to the embedding by a quadratic twist in odd dimension. -/
theorem realOddTwist {α : LRep .archimedean RealWeil m}
    {β : LRep .archimedean RealWeil (2 * n + 1)} {S : RealSum}
    (hb : HasParity (.untwisted _) β.val 1) (hd : GeneralLinearGroup.det.comp β.val = realMark s.eta)
    (hp : Presents s S α β 1) :
    ForSp n (twistL (RealLine.sign s.eta) β).val ∧
      Presents s S α (twistL (RealLine.sign s.eta) β) (realMark s.eta) := by
  let χ := realMark s.eta
  have hχ : χ ^ 2 = 1 := realMark_sq _
  have hc (t : RealWeil) : χ t * χ t = 1 := by
    rw [sq] at hχ
    exact DFunLike.congr_fun hχ t
  have ht := parityCharacterTwist RealWeil (.untwisted _) _ β.val χ
    (fun t => eq_inv_of_mul_eq_one_left (hc t))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h₁ := (ht.2.2.1 1).mpr hb
    change HasParity _ _ (1 * (χ 1 : ℂ)) at h₁
    rw [map_one, Units.val_one, one_mul] at h₁
    exact h₁
  · change GeneralLinearGroup.det.comp (characterTwist β.val χ) = 1
    rw [ht.2.2.2, hd]
    change χ ^ (2 * n + 1) * χ = 1
    apply MonoidHom.ext
    intro t
    change χ t ^ (2 * n + 1) * χ t = 1
    rw [pow_succ, pow_mul, sq, hc, one_pow, one_mul, hc]
  · obtain ⟨ρ,e,hS,he⟩ := hp
    refine ⟨ρ,e,hS, fun t => ?_⟩
    rw [← he t]
    have eq : GeneralLinear.scalar (χ t) * (twistL (RealLine.sign s.eta) β).val t =
        GeneralLinear.scalar ((1 : LSource .archimedean RealWeil →* ℂˣ) t) * β.val t := by
      change GeneralLinear.scalar (χ t) * (GeneralLinear.scalar (χ t) * β.val t) =
        GeneralLinear.scalar 1 * β.val t
      rw [← mul_assoc, ← map_mul, hc]
    exact congrArg (fun z => (GeneralLinear.blockSum (α.val t, z)).val) eq

theorem standardImage_realSum (hs : DirectSumLStatement.{0})
    (h : ∀ i, (s.kind i).Weight (k i)) :
    StandardImage s (realMark s.eta) (realSum s k) := by
  rcases Nat.even_or_odd s.NO with he | ho
  · obtain ⟨α,β,ha,hb,hd,hp⟩ := realSides hs h (enumerateS s) (enumerateEven he)
    exact ⟨α, ha, .inl ⟨he, β, ⟨hb,hd⟩, hp⟩⟩
  · obtain ⟨α,β,ha,hb,hd,hp⟩ := realSides hs h (enumerateS s) (enumerateOdd ho)
    exact ⟨α, ha, .inr ⟨ho, _, realOddTwist hb hd hp⟩⟩

/-- Comparison with the marked real datum restricted to distinct rows with the
prescribed signs, weights and discrete series condition. -/
def RealData.AcceptsStandard (D : RealData.{w} s) : Prop :=
  ∀ (k : s.I → ℕ), s.DiscreteSeries → (∀ i, (s.kind i).Weight (k i)) →
    (realSum s k).Nodup → StandardImage s (realMark s.eta) (realSum s k) →
    D.inImage (realSum s k)

variable {D : RealData.{w} s} (P : Problem D)

theorem Problem.image_of_odd (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (hn : Odd n) : D.inImage (realSum s (P.scaled n)) := by
  obtain ⟨x,hx⟩ := P.base
  have hw : ∀ i, (s.kind i).Weight (P.scaled n i) := fun i => (hx.weights i).scale hn
  refine hc _ hx.series hw ?_ (standardImage_realSum hs hw)
  unfold Problem.scaled
  rw [Dilation.realSum_eq hn, ← (weightModel_iff _ _ _).mp hx.weightModel]
  exact hx.distinct.map (Dilation.block_injective hn)

theorem Problem.occurs_iff_centre (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (n : ℕ) : P.Occurs n ↔ Odd n ∧ D.centre (realSum s (P.scaled n)) = P.auxiliaryCharacter := by
  rw [P.occurs_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, P.image_of_odd hs hc h.1, h.2⟩⟩

theorem Problem.common_of_centre (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
    (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L)
    (B : ℕ) (h : ∀ n ≥ B, Odd n → D.centre (realSum s (P.scaled n)) = P.auxiliaryCharacter) :
    CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) :=
  P.common_of_odd T U u₀ t B fun n hb hn => ⟨P.image_of_odd hs hc hn, h n hb hn⟩

end Langlands.Endoscopy.Real.ProductGlobalization

import Langlands.Endoscopy.Weighted.RealizedTransfer
import Langlands.Endoscopy.Weighted.LocalRealizationProof
import Langlands.Endoscopy.Weighted.LocalPairedTransferProof

/-! # Simultaneous evaluation on two local diagrams -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard GeometricLie InducedLieDiagram
open scoped NNReal

private theorem rescaleReduction (a d : ℝ≥0) (ha : 0 < a) (z : ℂ) :
    (d : ℂ)⁻¹ * z = ((a / d : ℝ≥0) : ℂ) * ((a : ℂ)⁻¹ * z) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  rw [div_eq_mul_inv, mul_comm (a : ℂ), mul_assoc, ← mul_assoc (a : ℂ),
    mul_inv_cancel₀ ha', one_mul]

theorem realizedTransfer.{a,x,y,b,z,t,g,d,u,v,w} {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {D : InducedLieDiagram.{a,x,y} ρ.first M.first} {E : Frames.{w} D}
    {D' : InducedLieDiagram.{b,z,t} ρ.second M.second} {E' : Frames.{w} D'}
    (U : LocalData E π) (V : LocalData E' π) (U' : LocalData E π') (V' : LocalData E' π') :
    RealizedTransferStatement M P Q U V U' V' := by
  intro hlt
  obtain ⟨hp, hp', hu, hu', h⟩ := (pairedMatching M k π L P.frame.card Q.frame.card hlt).2 P Q
  obtain ⟨⟨j, hj, _⟩, ⟨j', hj', _⟩, hm⟩ := h hu.1 hu'.1
  obtain ⟨R, R', hR, hR', hA⟩ := localRealization U U' hu.2.1 hu'.2.1
  obtain ⟨W, W', hW, hW', hB⟩ := localRealization V V' hu.2.2 hu'.2.2
  have hn := regularLieNormalization M π hu.1 j R.atParameter W.atParameter hp hu.2.1 hj
  have hn' := regularLieNormalization M π' hu'.1 j' R'.atParameter W'.atParameter hp' hu'.2.1 hj'
  let X : PairedLieEvaluation M π := ⟨hu.1, j, hj, R.atParameter, W.atParameter,
    fun p => (R.atParameter p).reductionValue, fun p => (W.atParameter p).reductionValue,
    hn.2.2.1⟩
  let Y : PairedLieEvaluation M π' := ⟨hu'.1, j', hj', R'.atParameter, W'.atParameter,
    fun p => (R'.atParameter p).reductionValue, fun p => (W'.atParameter p).reductionValue,
    hn'.2.2.1⟩
  refine ⟨X, Y, ⟨⟨R, hR, rfl⟩, fun _ => rfl⟩, ⟨⟨W, hW, rfl⟩, fun _ => rfl⟩,
    ⟨⟨R', hR', rfl⟩, fun _ => rfl⟩, ⟨⟨W', hW', rfl⟩, fun _ => rfl⟩, hm j j' hj hj', ?_⟩
  intro HA HB hF hL hT hT'
  obtain ⟨⟨hi, hi', hmatch, hi₂, _⟩, hord, hX, hY, _, htransfer⟩ :=
    localPairedTransfer M P Q X Y hlt hA hB HA HB hF hL hT hT'
  have hg := (pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt).1
  obtain ⟨_, h₁, z₁, z₁'⟩ := regularLieComparison P Q X.first Y.first M.levi₁
    (hg.weyl_unit (le_max_left _ _) ρ.first)
  obtain ⟨_, h₂, z₂, z₂'⟩ := regularLieComparison P Q X.second Y.second M.levi₂
    (hg.weyl_unit (le_max_right _ _) ρ.second)
  have heq (p q) (hpq : RegularParameter.Matches P Q p q) :
      (X.first p).reductionValue = (Y.first q).reductionValue ∧
      (X.second (X.j p)).reductionValue = (Y.second (Y.j q)).reductionValue := by
    have hint := (hi p).trans ((hi₂ p q hpq).trans (hi' q).symm)
    by_cases hpi : p.Integral
    · have hqi := hint.mp hpi
      exact ⟨h₁ hord.1 p q hpq hpi hqi,
        h₂ hord.2 _ _ ((hmatch p q).mp hpq) ((hi p).mp hpi) ((hi' q).mp hqi)⟩
    · have hqi := mt hint.mpr hpi
      exact ⟨(z₁ p (hX.1 p) hpi).trans (z₁' q (hY.1 q) hqi).symm,
        (z₂ _ (hX.2 _) (mt (hi p).mpr hpi)).trans (z₂' _ (hY.2 _) (mt (hi' q).mpr hqi)).symm⟩
  refine ⟨heq, ?_, htransfer⟩
  intro p q hpq s t s' t' hst hst'
  obtain ⟨a, ha, hs, ht⟩ := (hn.2.2.2.1 p s t).mp hst
  obtain ⟨d, hd, hs', ht'⟩ := (hn'.2.2.2.1 q s' t').mp hst'
  obtain ⟨hfirst, hsecond⟩ := heq p q hpq
  refine ⟨a / d, div_pos ha hd, ?_, ?_⟩
  · rw [hs', hs, rescaleReduction a d ha, hfirst]
  · rw [ht', ht, rescaleReduction a d ha, hsecond]

end Langlands.Endoscopy.Weighted

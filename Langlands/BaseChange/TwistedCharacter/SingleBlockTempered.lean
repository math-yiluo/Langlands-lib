import Langlands.BaseChange.PseudoCoefficient
import Langlands.Group.GL.RankReindex
import Langlands.LocalField.Uniformizer
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Induction.SingleBlock
import Langlands.Representation.Twist.PullbackProof

/-! # Essential temperedness of one-block standard modules -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear PadicField.TopologicalData

universe v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)

private theorem determinantNorm_reindex_symm {a b : ℕ} (h : a = b)
    (g : GeneralLinear b E.Carrier) :
    T.determinantNorm a ((reindex (R := E.Carrier) (finCongr h)).symm g) =
      T.determinantNorm b g := by
  subst b
  rw [reindex_finCongr_rfl]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A one-block tempered standard module is essentially tempered. -/
theorem singleBlockStandard_isEssentiallyTempered {n : ℕ}
    (d : T.TemperedLanglandsDatum.{w} n) (hB : d.shape.length = 1) :
    letI := T.topology
    T.IsEssentiallyTempered d.standardModule.representation := by
  let := T.topology
  let B := d.shape
  let i := B.singleBlockIndex hB
  let heq := B.singleBlock_size hB i
  let r : GeneralLinear n E.Carrier ≃ₜ* GeneralLinear (B.size i) E.Carrier :=
    { toMulEquiv := (reindex (R := E.Carrier) (finCongr heq)).symm
      continuous_toFun := continuous_reindex_finCongr_symm heq
      continuous_invFun := continuous_reindex_finCongr heq }
  let R (j : Fin B.length) := (T.twistedBlocks B d.blocks d.exponent j).representation
  have hR (j : Fin B.length) : IsSmooth (R j) :=
    (T.twistedBlocks B d.blocks d.exponent j).isSmooth
  let e : d.standardModule.representation.Equiv ((R i).comp r.toMonoidHom) :=
    T.singleBlockNormalizedProductEquiv B hB R hR i
  let P := (d.blocks i).representation.comp r.toMonoidHom
  have hP : T.IsTempered P := by
    let := T.generalLinearTopologicalGroup n
    let := T.generalLinearTopologicalGroup (B.size i)
    let := T.centralQuotientMeasurableSpace n
    let := T.centralQuotientMeasurableSpace (B.size i)
    let := T.centralQuotientBorelSpace n
    let := T.centralQuotientBorelSpace (B.size i)
    intro μ _
    exact isTemperedModCenter_comp_continuousMulEquiv _ r μ (d.tempered i _)
  have htwist : (R i).comp r.toMonoidHom =
      realPowerTwist (T.determinantNorm n) (d.exponent i) P := by
    change (twist (T.determinantPowerCharacter (B.size i) (d.exponent i))
      (d.blocks i).representation).comp r.toMonoidHom =
        twist (T.determinantPowerCharacter n (d.exponent i)) P
    have hχ : (T.determinantPowerCharacter (B.size i) (d.exponent i)).comp r.toMonoidHom =
        T.determinantPowerCharacter n (d.exponent i) :=
      MonoidHom.ext fun g =>
        congrArg (positiveUnitsToComplex.comp (Units.map (NNReal.rpowMonoidHom (d.exponent i))))
          (determinantNorm_reindex_symm T heq g)
    rw [twist_comp, hχ]
  exact (T.isEssentiallyTempered_iff_of_equiv
    (e.trans (equivOfRepresentationEq htwist))).mpr
      (hP.isEssentiallyTempered.realPowerTwist (d.exponent i))

/-- A positive-rank essentially tempered representation with a unitary central
character and a nonzero vector is tempered. -/
theorem isTempered_of_essentiallyTempered_of_unitaryCentralCharacter
    {n : ℕ} (hn : 0 < n) {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n E.Carrier) V)
    (hV : ∃ x : V, x ≠ 0) (hρ : T.IsEssentiallyTempered ρ)
    (χ : Subgroup.center (GeneralLinear n E.Carrier) →* ℂˣ)
    (hχ : HasCentralCharacterRep ρ χ) (hunit : ∀ z, ‖(χ z : ℂ)‖ = 1) :
    T.IsTempered ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.centralQuotientMeasurableSpace n
  let := T.centralQuotientBorelSpace n
  obtain ⟨s, hs⟩ := hρ
  obtain ⟨μ, hμ⟩ := T.exists_isHaarMeasure_centralQuotient n
  let := hμ
  obtain ⟨c, _⟩ := (hs μ).2
  obtain ⟨x, hx⟩ := hV
  let π := LocalFactor.PadicAbelian.uniformizerUnit T
  let z : Subgroup.center (GeneralLinear n E.Carrier) := scalarToCenter π
  have ha := c.acts z x
  change (T.determinantPowerCharacter n (-s) z : ℂ) • ρ z x = (c.character z : ℂ) • x at ha
  rw [hχ z x, smul_smul] at ha
  have hnorm := congrArg norm (smul_left_injective ℂ hx ha)
  rw [norm_mul, hunit z, c.norm_eq_one z, mul_one] at hnorm
  change ‖(T.determinantPowerCharacter n (-s) (scalar π) : ℂ)‖ = 1 at hnorm
  rw [T.norm_determinantPowerCharacter_scalar, LocalFactor.PadicAbelian.uniformizerUnit_coe]
    at hnorm
  have hpos : 0 < T.normalizedAbs T.uniformizer :=
    T.normalizedAbs_pos (LocalFactor.PadicAbelian.uniformizerUnit T).ne_zero
  have hlt : T.normalizedAbs T.uniformizer < 1 := by
    rw [T.normalizedAbs_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)
  have hexp : (n : ℝ) * (-s) = 0 :=
    (Real.rpow_right_inj hpos hlt.ne).mp (by simpa only [Real.rpow_zero] using hnorm)
  have hs0 : s = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp hexp).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  simpa only [hs0, neg_zero, realPowerTwist_zero] using hs

end Langlands.BaseChange

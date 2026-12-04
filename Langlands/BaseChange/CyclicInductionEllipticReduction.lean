import Langlands.BaseChange.CyclicInductionConjugation
import Langlands.BaseChange.CyclicInductionEigenunit
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.CyclicInductionTwoBlock
import Langlands.BaseChange.UnramifiedInductionHeckeHom

/-! # Reduction of the cyclic induction fundamental lemma to the elliptic case -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.RankinSelberg Langlands.Unramified Langlands.ProductLeviChamber

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

private theorem charpoly_conj_units {n : ℕ} {K : Type*} [Field K] (x γ : GL (Fin n) K) :
    ((x⁻¹ * γ * x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly =
      (γ : Matrix (Fin n) (Fin n) K).charpoly := by
  have h1 : ((x⁻¹ * γ * x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((x⁻¹ * γ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K) :=
    Units.val_mul _ _
  rw [h1, Matrix.charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left]

/-- The hypotheses and conclusion of the cyclic induction fundamental lemma at a fixed
inducing rank `rH + 1`, in the given-rank coordinates of `KappaMatchAtRank`, for those
inducing elements `γ` that satisfy the predicate `P`. -/
def sphericalMatchingAtInducingRank (rH : ℕ)
    (P : ∀ d : ℕ, Module.Basis (Fin d) F.Carrier E.Carrier →
      GeneralLinear (rH + 1) E.Carrier → Prop) : Prop :=
  ∀ (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (d rG : ℕ) (hn : rG + 1 = (rH + 1) * d),
    IsCyclicAlgebra σ d →
    E.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex →
    rG + 1 < p →
    ∀ κ : F.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ bas : Module.Basis (Fin d) F.Carrier E.Carrier,
      (∀ x : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier x ≤ 1 ↔
        ∀ i, LocalField.residueNormalizedAbsoluteValue F.Carrier (bas.repr x i) ≤ 1) →
    ∀ e : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
      σ e = (-1) ^ ((rH + 1) * (d - 1)) * e →
    ∀ B : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH,
      IsUnramifiedInductionHeckeHom F E d rG rH B →
    ∀ (φ : SphericalHeckeAlgebra F rG) (γ : GeneralLinear (rH + 1) E.Carrier),
      P d bas γ →
      KappaMatchAtRank F E bas hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH) ⇑φ ⇑(B φ) γ

/-- The regular elliptic case of the cyclic induction fundamental lemma with
identical field, rank, compact volume and transfer-factor hypotheses. -/
def CyclicInductionRegularEllipticStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier] (rH : ℕ),
    sphericalMatchingAtInducingRank F E rH fun _ bas γ =>
      IsRegularElliptic (restrictionEmbedding bas (rH + 1) γ)

/-- Regular elliptic matching implies the full regular semisimple matching
of the cyclic induction fundamental lemma. -/
def CyclicInductionEllipticReductionStatement : Prop :=
  CyclicInductionRegularEllipticStatement.{u, v} → CyclicInductionFundamentalLemmaStatement.{u, v}

private theorem induction_twoBlock_eq_succBlockShape {r k : ℕ} (hk : 0 < k) (hkr : k < r + 1)
    (h : ∑ i : Fin 2, ((![k - 1, r - k] : Fin 2 → ℕ) i + 1) = r + 1) :
    twoBlock (r + 1) k hk hkr = succBlockShape ![k - 1, r - k] h := by
  unfold twoBlock succBlockShape
  congr
  funext i
  fin_cases i <;> simp <;> omega

set_option maxHeartbeats 4100000 in
/-- Induction on the inducing rank applies two-block descent at every nonelliptic
point. At elliptic points the given regular elliptic identity applies. -/
theorem cyclicInductionEllipticReduction : CyclicInductionEllipticReductionStatement.{u, v} := by
  intro hEll p _ F E _ _ _
  have hRank (rH : ℕ) : sphericalMatchingAtInducingRank F E rH (fun _ bas γ =>
      IsRegularSemisimple (restrictionEmbedding bas (rH + 1) γ)) := by
    induction rH using Nat.strong_induction_on with
    | h rH ih =>
      intro σ d rG hn hσ he hTame κ hκ bas hbas e heU heSig B hB φ γ hReg
      have hRegH : IsRegularSemisimple γ := by
        have hs := (separable_charpoly_entrywiseAut_of_regular_restriction bas hσ γ hReg).1
          (⟨0, hσ.pos⟩ : Fin d)
        simpa only [pow_zero, entrywiseAut_one_apply] using hs
      by_cases hEllH : IsRegularElliptic γ
      · have hEllG := isRegularElliptic_restrictionEmbedding bas (Nat.succ_pos rH) hσ.pos γ hReg hEllH
        exact hEll p F E rH σ d rG hn hσ he hTame κ hκ bas hbas e heU heSig B hB φ γ hEllG
      obtain ⟨k, hk, hkr, hTwo⟩ :=
        exists_twoBlock_of_regularSemisimple_of_not_regularElliptic (Nat.succ_pos rH) γ hRegH hEllH
      let mH : Fin 2 → ℕ := ![k - 1, rH - k]
      have hH : ∑ i, (mH i + 1) = rH + 1 := by
        rw [Fin.sum_univ_two]
        simp only [mH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
      have hSmall (i : Fin 2) : mH i < rH := by
        fin_cases i <;> simp [mH] <;> omega
      have hRep : ∃ (x : GeneralLinear (rH + 1) E.Carrier)
          (L : (twoBlock (rH + 1) k hk hkr).Levi E.Carrier),
          x⁻¹ * γ * x = (twoBlock (rH + 1) k hk hkr).leviEmbedding E.Carrier L := by
        obtain ⟨x, L, hx, _, _, _⟩ := hTwo
        exact ⟨x, L, hx⟩
      rw [induction_twoBlock_eq_succBlockShape hk hkr hH] at hRep
      obtain ⟨x, L, hx⟩ := hRep
      let mG (i : Fin 2) := (mH i + 1) * d - 1
      have hBlocks (i : Fin 2) : mG i + 1 = (mH i + 1) * d :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hσ.pos)
      have hG : ∑ i, (mG i + 1) = rG + 1 := by
        simp only [hBlocks, ← Finset.sum_mul, hH, ← hn]
      have hTameBlock (i : Fin 2) : mG i + 1 < p := by
        rw [hBlocks]
        exact (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ (hSmall i)) hσ.pos).trans_le
          (hn ▸ hTame.le)
      let BG := succBlockShape mG hG
      let BH := succBlockShape mH hH
      let LG := restrictionLeviComponents bas hG hH hBlocks L
      let γ' := BH.leviEmbedding E.Carrier L
      have hReg' : IsRegularSemisimple (restrictionEmbedding bas (rH + 1) γ') := by
        change IsRegularSemisimple (restrictionEmbedding bas (rH + 1)
          ((succBlockShape mH hH).leviEmbedding E.Carrier L))
        rw [← hx, map_mul, map_mul, map_inv]
        change (((restrictionEmbedding bas (rH + 1) x)⁻¹ *
          restrictionEmbedding bas (rH + 1) γ * restrictionEmbedding bas (rH + 1) x).val).charpoly.Separable
        rw [charpoly_conj_units]
        exact hReg
      have hρ : restrictionEmbeddingAtRank bas hn γ' = BG.leviEmbedding F.Carrier LG := by
        change (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
          (restrictionEmbedding bas (rH + 1) (BH.leviEmbedding E.Carrier L)) = _
        rw [restrictionEmbedding_leviEmbedding bas hG hH hn hBlocks, MulEquiv.symm_apply_apply]
      have hRegG : IsRegularSemisimple (BG.leviEmbedding F.Carrier LG) := hρ ▸
        (isRegularSemisimple_restrictionEmbeddingAtRank bas hn γ').mpr hReg'
      have hRegBlock (i : Fin 2) : IsRegularSemisimple (restrictionEmbedding bas (mH i + 1) (L i)) :=
        (isRegularSemisimple_restrictionEmbeddingAtRank bas (hBlocks i) (L i)).mp
          ((regularSemisimple_and_coprime_twoBlock_components hG LG hRegG).1 i)
      choose eBlock hBlkU hBlkSig using fun i : Fin 2 =>
        cyclicInductionEigenunit p F E he.symm d (mH i + 1) σ hσ
      choose BBlock hBBlock using fun i : Fin 2 =>
        (unramifiedInductionHeckeHom p F E d (mG i) (mH i) (hBlocks i)).exists
      have hBlock (i : Fin 2) (f : SphericalHeckeAlgebra F (mG i)) :=
        ih (mH i) (hSmall i) σ d (mG i) (hBlocks i) hσ he (hTameBlock i) κ hκ bas hbas
          (eBlock i) (hBlkU i) (hBlkSig i) (BBlock i) (hBBlock i) f (L i) (hRegBlock i)
      have hMatch := cyclicInductionTwoBlockAt F E bas hG hH hn hBlocks L
        he.symm σ hσ κ hκ e eBlock heU heSig hBlkU hBlkSig B BBlock hB hBBlock hReg' hBlock φ
      let ρ := GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr hn)
      let μG := Measure.map ρ (sphericalHaar F rG)
      let : μG.IsHaarMeasure := ρ.isHaarMeasure_map _
      let fG := ⇑φ ∘ ρ.symm
      have hMatch' : KappaMatchAt bas κ σ e μG (sphericalHaar E rH) fG ⇑(B φ) (x⁻¹ * γ * x) := by
        rw [hx]
        exact (kappaMatchAtRank_iff F E bas hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH)
          ⇑φ ⇑(B φ) γ').mp hMatch
      apply (kappaMatchAtRank_iff F E bas hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH)
        ⇑φ ⇑(B φ) γ).mpr
      exact cyclicInductionMatchingConjugation F E bas κ hκ σ e μG (sphericalHaar E rH)
        fG ⇑(B φ) x γ hReg hMatch'
  intro σ d rG rH hn hσ he hTame κ hκ bas hbas e heU heSig B hB φ γ hReg
  exact (kappaMatchAtRank_iff F E bas hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH)
    ⇑φ ⇑(B φ) γ).mp (hRank rH σ d rG hn hσ he hTame κ hκ bas hbas e heU heSig B hB φ γ hReg)

end Langlands.BaseChange

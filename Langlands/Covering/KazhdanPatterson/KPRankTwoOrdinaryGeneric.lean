import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.Representation.Unramified.PrincipalSeriesHecke
import Langlands.Representation.Unramified.SphericalHeckeSpectrumDeterminationProof
import Langlands.Representation.Unramified.SphericalSpectrumExistenceProof
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.Conductor.SphericalSeparation
import Langlands.Representation.Whittaker.Transport

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Correspondence Unramified Unramified.MinusculeCosets GeneralLinear
open Whittaker.UpperUnipotentCharacter (adjacentUnit)
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "T" => F.canonicalTopologicalData
local notation "q" => (F.canonicalTopologicalData.residueCardinality : ℝ)

private theorem det_spherical (u : ℂˣ) (g : GeneralLinear 2 F.Carrier)
    (hg : g ∈ sphericalSubgroup F 1) : (T).determinantUnramifiedCharacter 2 u g = 1 := by
  have hK := (Conductor.mem_integralSubgroup _ 1 _).mp hg
  have h := SphericalExistence.determinantNorm_eq_one_of_integral F (T) g hK.1 hK.2
  exact (T).ker_determinantNorm_le_ker_determinantUnramifiedCharacter 2 u h

private theorem det_labelled (u : ℂˣ) (i : Fin 3) (α : CosetIndex (T).ResidueField 2 i.val) :
    (T).determinantUnramifiedCharacter 2 u (labelledRep (T).uniformizerUnit (residueLift F) α) =
      u ^ i.val := by
  rw [PairedHecke.character_labelledRep F _ (det_spherical F u) i α]
  have hdet : determinant (standardDiagonal F 1 i) = (T).uniformizerUnit ^ i.val := by
    apply Units.ext
    rw [standardDiagonal_eq_subsetTorus]
    change (subsetTorus (T).uniformizerUnit (initialSegment 1 i) : Matrix (Fin 2) (Fin 2) F.Carrier).det = _
    rw [det_subsetTorus, card_initialSegment, Units.val_pow_eq_pow_val]
  change (T).unramifiedCharacter u (determinant (standardDiagonal F 1 i)) = _
  rw [hdet, map_pow, (T).unramifiedCharacter_uniformizer]

private theorem exceptional_subset (z : Fin 2 → ℂˣ) (u : ℂˣ)
    (h₀ : (z 0 : ℂ) = Real.sqrt q * (u : ℂ)) (h₁ : (z 1 : ℂ) = (u : ℂ) / Real.sqrt q)
    (S : Finset (Fin 2)) :
    (sqrtModulus F (subsetLevi F (T).uniformizerUnit S) : ℂ) *
      ((∏ j, character F (z j) ((T).uniformizerUnit ^ subsetExponent S j) : ℂˣ) : ℂ) =
        (u : ℂ) ^ S.card := by
  have hq : 0 < q := by exact_mod_cast Nat.zero_lt_of_lt (T).residueCardinality_gt_one
  have hn : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hc : S.card = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) := by
    rw [← Finset.filter_univ_mem S, Finset.card_filter, Fin.sum_univ_two]
    simp
  rw [hc, sqrtModulus_subsetLevi, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finset.prod_filter]
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;>
    simp [subsetExponent, a, b, (T).ord_uniformizer, (T).ord_one, Real.sqrt_inv, h₀, h₁] <;>
    field_simp

private theorem det_character_not_generic (u : ℂˣ) (ψ : NontrivialAdditiveCharacter F) :
    ¬ Whittaker.IsGeneric ψ 1 (characterRepresentation ((T).determinantUnramifiedCharacter 2 u)) := by
  rintro ⟨_, _, ℓ, hℓ⟩
  apply ψ.nontrivial
  apply AddChar.ext
  intro x
  apply Subtype.ext
  change ψ.complex x = 1
  let n := adjacentUnit (0 : Fin 1) x
  have hd : determinant n.val = 1 := by
    apply Units.ext
    exact Matrix.det_transvection_of_ne _ _ (ne_of_lt (Fin.castSucc_lt_succ (i := (0 : Fin 1)))) x
  obtain ⟨v, hv⟩ : ∃ v, ℓ.val v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  change ℓ.val v ≠ 0 at hv
  have h := ℓ.property n v
  change ℓ.val (((T).unramifiedCharacter u (determinant n.val) : ℂ) • v) = _ at h
  rw [hd, map_one, Units.val_one, one_smul, Conductor.standardCharacter_adjacentUnit_val] at h
  exact mul_right_cancel₀ hv (h.symm.trans (one_mul _).symm)

private theorem det_spectrum (z : Fin 2 → ℂˣ) (u : ℂˣ)
    (h₀ : (z 0 : ℂ) = Real.sqrt q * (u : ℂ)) (h₁ : (z 1 : ℂ) = (u : ℂ) / Real.sqrt q) :
    ∃ B : AutomorphicObject.{0,0} F (1 : ℕ).succPNat,
      HasSphericalHeckeSpectrum F B (Eigenvalues.ofTuple z) ∧
      ∀ ψ : NontrivialAdditiveCharacter F, ¬ Whittaker.IsGeneric ψ 1 B.obj.representation := by
  let η := (T).determinantUnramifiedCharacter 2 u
  let ρ := characterRepresentation η
  have hs : IsSmooth ρ := by
    intro v
    refine ⟨⟨η.ker, (T).isOpen_ker_determinantUnramifiedCharacter 2 u⟩, fun g => ?_⟩
    change (η g.val : ℂ) • v = v
    rw [show η g.val = 1 from g.property, Units.val_one, one_smul]
  let B : AutomorphicObject.{0,0} F (1 : ℕ).succPNat := ⟨SmoothRep.of ρ hs,
    ρ.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ), ⟨hs, fun _ => inferInstance⟩⟩
  refine ⟨B, ⟨?_, ?_⟩, det_character_not_generic F u⟩
  · change fixedVectors ρ (sphericalSubgroup F 1) ≠ ⊥
    refine (Submodule.ne_bot_iff _).mpr ⟨(1 : ℂ), fun k => ?_, one_ne_zero⟩
    change ((T).determinantUnramifiedCharacter 2 u k.val : ℂ) • (1 : ℂ) = 1
    rw [det_spherical F u k k.property, Units.val_one, one_smul]
  · intro i v
    apply Subtype.ext
    refine (standardHecke_cornerAction_eq_sum F ρ hs i v).trans ?_
    change _ = standardHeckeScalar F (Eigenvalues.ofTuple z) i • (v.val : ℂ)
    rw [← sum_labelledRep_scalar F z i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    change ((T).determinantUnramifiedCharacter 2 u
      (labelledRep (T).uniformizerUnit (residueLift F) α) : ℂ) • (v.val : ℂ) = _
    rw [det_labelled, Units.val_pow_eq_pow_val, exceptional_subset F z u h₀ h₁ α.1.1, α.1.2]

private theorem ne_q_mul (A : AutomorphicObject.{0,0} F (1 : ℕ).succPNat)
    (ψ : NontrivialAdditiveCharacter F) (hg : Whittaker.IsGeneric ψ 1 A.obj.representation)
    (z : Fin 2 → ℂˣ) (hs : HasSphericalHeckeSpectrum F A (Eigenvalues.ofTuple z)) :
    (z 0 : ℂ) ≠ q * (z 1 : ℂ) := by
  intro hz
  have hq : 0 < q := by exact_mod_cast Nat.zero_lt_of_lt (T).residueCardinality_gt_one
  have hn : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  let u := Units.mk0 ((Real.sqrt q : ℂ) * (z 1 : ℂ)) (mul_ne_zero hn (z 1).ne_zero)
  have h₀ : (z 0 : ℂ) = Real.sqrt q * (u : ℂ) := by
    change (z 0 : ℂ) = (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * (z 1 : ℂ))
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hq.le, hz]
  have h₁ : (z 1 : ℂ) = (u : ℂ) / Real.sqrt q := by
    exact (mul_div_cancel_left₀ (z 1 : ℂ) hn).symm
  obtain ⟨B, hB, hnB⟩ := det_spectrum F z u h₀ h₁
  obtain ⟨i⟩ := sphericalHeckeSpectrumDetermination p F 1 A B _ hs hB
  exact hnB ψ ((Whittaker.isGeneric_iff_of_equiv ψ 1 i).mp hg)

/-- A generic spherical component rules out both exceptional ratios. -/
def KPRankTwoGenericSpectrumStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : PadicField.{0} p)
    (A : AutomorphicObject.{0,0} E (1 : ℕ).succPNat) (ψ : NontrivialAdditiveCharacter E)
    (z : Fin 2 → ℂˣ), Whittaker.IsGeneric ψ 1 A.obj.representation →
    HasSphericalHeckeSpectrum E A (Eigenvalues.ofTuple z) →
    let Q := (E.canonicalTopologicalData.residueCardinality : ℂ)
    (z 0 : ℂ) ≠ Q * (z 1 : ℂ) ∧ (z 1 : ℂ) ≠ Q * (z 0 : ℂ)

theorem kpRankTwoGenericSpectrum : KPRankTwoGenericSpectrumStatement := by
  intro p _ E A ψ z hg hs
  have hs' : HasSphericalHeckeSpectrum E A (Eigenvalues.ofTuple ![z 1, z 0]) := by
    have he : Eigenvalues.ofTuple ![z 1, z 0] = Eigenvalues.ofTuple z := by
      apply Eigenvalues.eulerPolynomial_injective
      rw [Eigenvalues.eulerPolynomial_ofTuple, Eigenvalues.eulerPolynomial_ofTuple,
        Fin.prod_univ_two, Fin.prod_univ_two, mul_comm]
      rfl
    rwa [he]
  constructor
  · simpa only [Complex.ofReal_natCast] using ne_q_mul E A ψ hg z hs
  · have H := ne_q_mul E A ψ hg ![z 1, z 0] hs'
    rw [Complex.ofReal_natCast] at H
    exact H

end Langlands.KazhdanPatterson

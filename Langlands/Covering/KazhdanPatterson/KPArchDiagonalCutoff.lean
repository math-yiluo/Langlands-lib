import Langlands.Covering.KazhdanPatterson.KPArchOrbitCoordinates
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Normalizing a complex diagonal quotient in logarithmic coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Archimedean
open Langlands.Global.RankinSelbergGlobal.ComplexLocalIwasawa
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus logTorus_val)
open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator ENNReal

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ
local notation "D" => Fin k → ℂˣ

/-- The full diagonal subgroup, including complex phases. -/
def complexDiagonal (k : ℕ) : Subgroup (Langlands.GeneralLinear k ℂ) :=
  (diagonalUnits (F := ℂ) (m := k)).range

local notation "T" => complexDiagonal k

theorem logTorus_mem (s : A) : logTorus s ∈ T :=
  ⟨fun i => Units.mk0 _ (expDiagonal_ne_zero s i), rfl⟩

theorem complexDiagonal_comm (t u : T) : t * u = u * t := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  obtain ⟨a,ha⟩ := t.property
  obtain ⟨b,hb⟩ := u.property
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

theorem mem_complexDiagonal (g : G) : g ∈ T ↔ g.val = Matrix.diagonal g.val.diag := by
  constructor
  · rintro ⟨a,rfl⟩
    simp [diagonalUnits_val]
  · intro h
    have hu : IsUnit g.val.diag := Matrix.isUnit_diagonal.mp (h ▸ g.isUnit)
    refine ⟨fun i => (Pi.isUnit_iff.mp hu i).unit, Units.ext ?_⟩
    exact h.symm

theorem isClosed_complexDiagonal (k : ℕ) :
    IsClosed (complexDiagonal k : Set (Langlands.GeneralLinear k ℂ)) := by
  have he : (complexDiagonal k : Set (Langlands.GeneralLinear k ℂ)) =
      {g | g.val = Matrix.diagonal g.val.diag} := Set.ext mem_complexDiagonal
  rw [he]
  refine isClosed_eq Units.continuous_val ?_
  apply continuous_matrix
  intro i j
  simp only [Matrix.diagonal_apply, Matrix.diag_apply]
  split <;> fun_prop

theorem centralizer_diagonalUnits {a : D} (ha : Function.Injective a) :
    Subgroup.centralizer {diagonalUnits a} = T := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro he
    rw [mem_complexDiagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.diag_apply]
    split
    · subst j; rfl
    · rename_i h
      have hij := congrArg (fun u : G => u.val i j) he
      simp only [Units.val_mul, diagonalUnits_val, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      by_contra hn
      apply h
      apply ha
      apply Units.ext
      exact mul_right_cancel₀ hn (hij.symm.trans (mul_comm _ _))
  · rintro ⟨b,rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

private theorem diagonal_logTorus_comm (a : D) (s : A) :
    diagonalUnits a * logTorus s = logTorus s * diagonalUnits a :=
  congrArg Subtype.val (complexDiagonal_comm ⟨_,⟨a,rfl⟩⟩ ⟨_,logTorus_mem s⟩)

theorem alpha_diagonalUnits_mul (a : D) (g : G) :
    alpha (diagonalUnits a * g) = logModuli a + alpha g := by
  obtain ⟨u,hu⟩ := diagonalUnits_phase a
  have hd : diagonalUnits a = logTorus (logModuli a) * u.val := by
    apply mul_right_cancel (b := logTorus (logModuli a))
    rw [diagonal_logTorus_comm, hu, mul_assoc]
  have he : diagonalUnits a * g =
      (Langlands.RankinSelberg.diagonalConj a (npart g) : G) * logTorus (logModuli a + alpha g) *
        ((u * kpart g : K) : G) := by
    rw [Langlands.RankinSelberg.diagonalConj_val, add_comm, logTorus_add, Subgroup.coe_mul]
    calc
      _ = diagonalUnits a * ((npart g : G) * logTorus (alpha g) * (kpart g : G)) := by
        rw [npart_mul_logTorus_mul_kpart]
      _ = _ := by
        have h : logTorus (alpha g) * (logTorus (logModuli a) * u.val) =
            diagonalUnits a * logTorus (alpha g) := by rw [← hd, diagonal_logTorus_comm]
        rw [← mul_assoc (logTorus (alpha g)) _ _] at h
        rw [← mul_assoc _ u.val, mul_assoc _ _ u.val, h]
        group
  rw [he, alpha_iwasawa]

theorem alpha_logTorus (s : A) : alpha (logTorus s) = s := by
  simpa only [Subgroup.coe_one, one_mul, mul_one] using alpha_iwasawa (1 : upperUnipotent k ℂ) s 1

theorem alpha_mul_compact (g : G) (u : K) : alpha (g * u.val) = alpha g := by
  simpa only [Subgroup.coe_mul, ← mul_assoc, npart_mul_logTorus_mul_kpart] using
    alpha_iwasawa (npart g) (alpha g) (kpart g * u)

theorem isCompact_preimage_alpha_diagonal {s : Set (A)} (hs : IsCompact s) :
    IsCompact ((fun t : T => alpha t.val) ⁻¹' s) := by
  have hc : Continuous (fun x : K × (A) => x.1.val * logTorus x.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_logTorus.comp continuous_snd)
  have hp := (isClosed_complexDiagonal k).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_univ.prod hs).image hc)
  apply hp.of_isClosed_subset (hs.isClosed.preimage (continuous_alpha.comp continuous_subtype_val))
  · rintro ⟨_,⟨a,rfl⟩⟩ hg
    obtain ⟨u,hu⟩ := diagonalUnits_phase a
    have hz : logTorus (0 : Fin k → ℝ) = 1 := by
      apply Units.ext
      simp [logTorus_val, Matrix.diagonal_one]
    have he : alpha (diagonalUnits a) = logModuli a := by
      simpa only [mul_one, show alpha (1 : G) = 0 from hz ▸ alpha_logTorus (0 : Fin k → ℝ),
        add_zero] using alpha_diagonalUnits_mul a 1
    change alpha (diagonalUnits a) ∈ s at hg
    exact ⟨(u,logModuli a), ⟨Set.mem_univ _, he ▸ hg⟩, hu.symm⟩

/-- A function of the logarithmic diagonal alone can normalize every diagonal coset. -/
theorem exists_diagonal_normalizer [MeasurableSpace G] [BorelSpace G]
    (τ : Measure T) [IsHaarMeasure τ] :
    ∃ b : (A) → ℝ, Continuous b ∧ 0 ≤ b ∧
      IsNormalizingFunction T τ (fun g => ENNReal.ofReal (b (alpha g))) := by
  obtain ⟨f,hfc,hf,hf1⟩ := exists_continuous_nonneg_pos (alpha (1 : G))
  let h := fun t : T => f (alpha t.val)
  have hc : Continuous h := f.continuous.comp (continuous_alpha.comp continuous_subtype_val)
  have hs : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_preimage_alpha_diagonal hfc.isCompact) ?_
    intro t ht
    exact subset_tsupport f ht
  have hi := hc.integrable_of_hasCompactSupport (μ := τ) hs
  let I := ∫ t, h t ∂τ
  have hI : 0 < I := integral_pos_of_integrable_nonneg_nonzero (x := 1)
    hc hi (fun t => hf (alpha t.val)) hf1
  let b := fun s => f s / I
  have hb : Continuous b := f.continuous.div_const _
  have hb0 : 0 ≤ b := fun s => div_nonneg (hf s) hI.le
  refine ⟨b, hb, hb0, (hb.comp continuous_alpha).measurable.ennreal_ofReal, ?_⟩
  intro g
  let v : T := ⟨_, logTorus_mem (alpha g)⟩
  have he (t : T) : alpha (t.val * g) = alpha (v * t).val := by
    rw [complexDiagonal_comm, Subgroup.coe_mul]
    obtain ⟨a, ha⟩ := t.property
    rw [← ha, alpha_diagonalUnits_mul, alpha_diagonalUnits_mul]
    exact congrArg _ (alpha_logTorus _).symm
  simp_rw [he]
  rw [lintegral_mul_left_eq_self (fun t : T => ENNReal.ofReal (b (alpha t.val))) v]
  change (∫⁻ t, ENNReal.ofReal (h t / I) ∂τ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const I)
    (Filter.Eventually.of_forall fun t => hb0 (alpha t.val)), integral_div,
    div_self hI.ne', ENNReal.ofReal_one]

end Langlands.KazhdanPatterson.KPArchRadial

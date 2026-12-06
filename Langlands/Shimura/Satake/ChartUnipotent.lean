import Langlands.Shimura.Satake.ChartUnipotentStatement
import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof

/-! # The unipotent subgroup and the zero slice of the chart valuation -/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Global.AdelicFunctoriality

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
variable (c : UnramifiedChart σ p n)

/-- The chart's unipotent subgroup consists of upper unitriangular points with
multiplier one. -/
theorem mem_chartUnipotent (g : LocalPoints σ p) :
    g ∈ chartUnipotent c ↔
      g ∈ c.borel ∧ g.1.2 = 1 ∧ ∀ w i,
        (pointUnit c.charts g : MatrixProduct K p n) w i i = 1 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    change c.torusProjection b = 1 at hb
    refine ⟨b.2, congrArg (fun t : c.torus => t.1.1.2) hb, fun w i => ?_⟩
    have h := congrArg (fun t : c.torus => (pointUnit c.charts t.1 : MatrixProduct K p n)) hb
    change (pointUnit c.charts (c.torusPart b).1 : MatrixProduct K p n) = _ at h
    rw [c.pointUnit_torusPart] at h
    simpa [diagPart_apply] using congrFun (congrFun (congrFun h w) i) i
  · rintro ⟨hb, hm, hd⟩
    refine ⟨⟨g, hb⟩, ?_, rfl⟩
    change c.torusProjection ⟨g, hb⟩ = 1
    apply Subtype.ext
    apply points_ext c.charts
    · change (pointUnit c.charts (c.torusPart ⟨g, hb⟩).1 : MatrixProduct K p n) = _
      rw [c.pointUnit_torusPart]
      funext w i j
      simp [diagPart_apply, Matrix.one_apply, hd]
    · exact hm

private theorem chartUnipotent_isClosed : IsClosed (chartUnipotent c : Set (LocalPoints σ p)) := by
  let coord (g : LocalPoints σ p) := (pointUnit c.charts g : MatrixProduct K p n)
  have hentry (w : FinitePlacesAbove K p) (i j : Fin n) : Continuous fun g => coord g w i j :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply w).comp
      (Units.continuous_val.comp (continuous_pointUnit σ c.charts))))
  have hB : IsClosed (c.borel : Set (LocalPoints σ p)) := by
    change IsClosed {g | ∀ w (i j : Fin n), j < i → coord g w i j = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_singleton.preimage (hentry w i j)
  have hM : IsClosed {g : LocalPoints σ p | g.1.2 = 1} :=
    isClosed_singleton.preimage (AlgebraInvolution.Points.continuous_multiplier
      σ.rationalInvolution (p.adicCompletion ℚ))
  have hD : IsClosed {g | ∀ w i, coord g w i i = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun i =>
      isClosed_singleton.preimage (hentry w i i)
  convert hB.inter (hM.inter hD) using 1
  exact Set.ext (mem_chartUnipotent c)

private theorem chartUnipotent_zero_slice
    (hp : IsUnramifiedAt p K) (hn : 0 < n) (q : LocalPoints σ p ⧸ c.level) :
    (chartValuation c hp hn).coset q = 0 ↔
      ∃ u : chartUnipotent c, ((u : LocalPoints σ p) : LocalPoints σ p ⧸ c.level) = q := by
  let ν := chartValuation c hp hn
  have hB (b : c.borel) : ν (b : LocalPoints σ p) = torusValAux c hp (c.torusProjection b) :=
    chartVal_of_mem_borel c hp hn b.2
  induction q using QuotientGroup.induction_on with
  | H g =>
    constructor
    · intro hg
      obtain ⟨b, hb, k, hk, hbk⟩ := ν.exists_mul_eq g
      let B : c.borel := ⟨b, hb⟩
      let T : c.torus := c.torusProjection B
      let t : c.borel := ⟨T, c.torus_le_borel T.2⟩
      have hVT : torusValAux c hp T = 0 := by
        rw [← hB B]
        change ν b = 0
        rw [← ν.map_mul_mem b k hk, hbk]
        exact hg
      have hT : (T : LocalPoints σ p) ∈ c.level := by
        obtain ⟨a, ha, he⟩ := torusValAux_spec c hp T
        rw [hVT, ofAdd_zero, map_one, one_mul] at he
        rw [he]
        exact ha
      have ht : c.torusProjection t = T :=
        Subtype.ext (c.torusProjection_of_mem_torus t T.2)
      refine ⟨⟨(B * t⁻¹ : c.borel), ⟨B * t⁻¹, ?_, rfl⟩⟩, ?_⟩
      · change c.torusProjection (B * t⁻¹) = 1
        rw [map_mul, map_inv, ht, mul_inv_cancel]
      · apply QuotientGroup.eq.mpr
        change (b * (T : LocalPoints σ p)⁻¹)⁻¹ * g ∈ c.level
        rw [← hbk, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        exact mul_mem hT hk
    · rintro ⟨u, hu⟩
      rw [← hu, ν.coset_mk]
      obtain ⟨b, hb, hb'⟩ := u.2
      change (b : LocalPoints σ p) = u.1 at hb'
      rw [← hb', hB]
      change c.torusProjection b = 1 at hb
      rw [hb, torusValAux_one c hp hn]

/-- The unipotent level quotient identifies with the zero valuation slice. -/
theorem chartUnipotentStatement
    (hp : IsUnramifiedAt p K) (hn : 0 < n) : ChartUnipotentStatement c hp hn := by
  have hU := chartUnipotent_isClosed c
  obtain ⟨hO, hK⟩ := chartLevelCompactOpen σ n hn p c
  exact ⟨mem_chartUnipotent c, hU, hO.preimage continuous_subtype_val,
    hU.isClosedEmbedding_subtypeVal.isCompact_preimage hK, chartUnipotent_zero_slice c hp hn⟩

end Langlands.Shimura.KottwitzUnramified.Satake

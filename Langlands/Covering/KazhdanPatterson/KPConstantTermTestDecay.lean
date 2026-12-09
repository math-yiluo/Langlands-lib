import Langlands.Covering.GenuineBlockSiegelDecay
import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments
import Langlands.Covering.KazhdanPatterson.KPConstantTermTestCuspidal

/-! # Rapid decrease of the Kazhdan–Patterson constant-term majorant -/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false

open AlgebraicGeometry Langlands.GroupScheme Langlands.GeneralLinear Langlands.Global
  Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
  MeasureTheory NumberField Set Topology

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

/-- Every height moment of the constant-term test majorant is finite on one rational
fundamental domain. -/
theorem kpConstantTermTestDecay : KPConstantTermTestDecayStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε φ P b
  letI := D.adelicTopology
  let E := D.cocycle.Extension
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  letI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  intro hφ hfiner hbc hbs
  haveI : LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
    have := (isConnectedReductive_generalLinear K (Fin r)).smooth
    inferInstance
  let hCover := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  letI : T2Space E := hCover.t2Space
  letI : LocallyCompactSpace E := hCover.locallyCompactSpace
  let μ : Measure E := Measure.haar
  haveI : μ.IsHaarMeasure := by
    dsimp only [μ]
    infer_instance
  refine ⟨μ, inferInstance, ?_⟩
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let Φ := blockConstantTerm U P φ
  let χ := kpConstantTermTest D hOpen hπ hA σ hσ P φ b
  have hχ : IsKPCuspidalTest D hOpen hπ hA σ hσ P χ :=
    kpConstantTermTestCuspidal K n r A D hOpen hπ hA σ hσ ε φ P b hφ hfiner hbc
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hC : IsCompact (Set.univ : Set (AdelicGL K r)) := by
      rw [hr]
      haveI : Subsingleton (AdelicGL K 0) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
      exact (Set.toFinite _).isCompact
    exact exists_kp_fundamentalDomain_height_moments_of_compact D hOpen hπ σ hσ P χ hχ.1 hχ.2.1
      ⟨p ⁻¹' Set.univ, isCompact_preimage_kpNumberFieldAdelicProjection D hOpen hπ hC,
        fun _ _ => ⟨1, Subgroup.one_mem _, Set.mem_univ _⟩⟩ μ
  let χ₁ := kpConstantTermTest D hOpen hπ hA σ hσ P φ (fun _ => 1)
  have hχ₁ : IsKPCuspidalTest D hOpen hπ hA σ hσ P χ₁ :=
    kpConstantTermTestCuspidal K n r A D hOpen hπ hA σ hσ ε φ P (fun _ => 1)
      hφ hfiner continuous_const
  have hχ₁_apply (g : E) : χ₁ g = starRingEnd ℂ (Φ g) := by
    simp [χ₁, Φ, U, kpConstantTermTest]
  have hfix {a b' : ℕ} (h : a + b' = r) (Y : AdelicBlockUnipotent K a b')
      (hY : p (U.lift h Y) ∈ P.unipotentSubgroup (Adeles K)) (g : E) :
      Φ (U.lift h Y * g) = Φ g := by
    apply star_injective
    have hχeq : χ₁ (U.lift h Y * g) = χ₁ g := hχ₁.2.2.1 h Y hY g
    simpa only [hχ₁_apply, starRingEnd_apply] using hχeq
  have hzero {a b' : ℕ} (h : a + b' = r) (ha : 0 < a) (hb' : 0 < b')
      (hnot : ¬ ∀ Y : AdelicBlockUnipotent K a b', p (U.lift h Y) ∈
        P.unipotentSubgroup (Adeles K)) :
      blockUnipotentAverage (U.lift h) Φ = 0 := by
    funext g
    have hconj := blockUnipotentAverage_conj_mul (U.lift h) Φ (fun _ => 1) (fun _ _ => rfl) g
    have heq : (fun e => starRingEnd ℂ (Φ e) * 1) = χ₁ := by
      funext e
      rw [hχ₁_apply, mul_one]
    have hχzero : blockUnipotentAverage (U.lift h) χ₁ = 0 := hχ₁.2.2.2 h ha hb' hnot
    rw [heq, hχzero] at hconj
    apply star_injective
    simpa using hconj.symm
  have hgood : IsBorelGood σ φ := ⟨hφ.1, fun γ _ g => hφ.2.2.1 γ g⟩
  have hdecay : HasBlockSiegelExponentialDecay p P Φ :=
    exists_norm_blockConstantTerm_le_on_blockSiegel U
      (kpNumberFieldAdelicProjection_ker_commute D) (Nat.pos_of_neZero n)
      (kpNumberFieldAdelicProjection_ker_pow D hA) hr
      (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ)
      (kpNumberFieldAdelicProjection_surjective D)
      (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) P hgood
      hφ.2.2.2.1 hφ.2.2.2.2.1 hφ.2.2.2.2.2.2 hfix hzero
  obtain ⟨M, hM⟩ := hbc.bounded_above_of_compact_support hbs
  have hM₀ : 0 ≤ M := (norm_nonneg (b 0)).trans (hM 0)
  obtain ⟨B, hB, hBzero⟩ := hbs.exists_pos_le_norm
  refine exists_kp_fundamentalDomain_height_moments_of_blockSiegel D hOpen hπ σ hσ P χ B
    hχ.1 hχ.2.1 hB.le ?_ ?_ μ
  · intro g hg i
    have hheight : ‖blockLogHeight P (p g)‖ ≤ B := le_of_lt (by
      by_contra! h
      exact hg (by simp [χ, kpConstantTermTest, p, hBzero _ h]))
    exact (norm_le_pi_norm _ i).trans hheight
  · intro L R t B' c hL hR hLt ht hB' hc
    obtain ⟨C, hC, hbound⟩ := hdecay L R t B' c hL hR hLt ht hB' hc
    refine ⟨C * M, mul_nonneg hC hM₀, ?_⟩
    intro g l hl k hk x hx hsum hg
    change ‖starRingEnd ℂ (Φ g) * (b (blockLogHeight P (p g)) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    calc
      _ ≤ (C * Real.exp (-c * ‖x‖)) * M :=
        mul_le_mul (hbound g l hl k hk x hx hsum hg) (hM _) (norm_nonneg _)
          (mul_nonneg hC (Real.exp_nonneg _))
      _ = _ := by ring

end Langlands.KazhdanPatterson

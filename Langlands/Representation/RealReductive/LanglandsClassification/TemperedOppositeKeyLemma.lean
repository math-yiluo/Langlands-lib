import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCompactValues

/-!
# The scalar integrals against `M`-translates of `K ∩ M`-finite vectors

For a Harish-Chandra vector `x` of normalized induction from open-chamber Langlands data, the
compact values `f(k)` of `TemperedOppositeCompactValues` represent the scalar integrals
`w ↦ ∫ ⟪w, F_x(k n̄)⟫ dn̄` against `K ∩ M`-finite vectors `w`. This module extends the
representation to the vectors `y = σ(m) z` with `m ∈ M` and `z` a `K ∩ M`-finite vector,
which are in general not `K ∩ M`-finite.

The argument is the following. The defect `D_k(w) = ∫ ⟪w, F_x(k n̄)⟫ dn̄ - ⟪w, f(k)⟫` satisfies
`D_{k c}(y) = D_k(σ(c) y)` for `c ∈ K ∩ M`, and `φ(c) = D_{k c}(y)` is a continuous function on
`K ∩ M` whose left translates span a finite-dimensional space. The average
`u = ∫ φ(c) σ(c) y dc` is therefore `K ∩ M`-finite, so `D_k(u) = 0`. Interchanging the
integrals over `K ∩ M` and `N̄` gives `D_k(u) = ∫ |φ(c)|² dc`, so `φ` vanishes, and `φ(1) = D_k(y)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Compact

variable {P : ParabolicPair R}

theorem toCompact_mul (c c' : P.zeroLevi.maximalCompact) :
    toCompact (c * c') = toCompact c * toCompact c' :=
  rfl

theorem continuous_toCompact : Continuous (toCompact (P := P)) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_action_leviCompact (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    Continuous fun p : P.zeroLevi.maximalCompact × σ.Space =>
      (σ.action.comp P.zeroLevi.maximalCompact.subtype) p.1 p.2 :=
  σ.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The opposite radical `N̄` is closed in `G`. -/
theorem isClosed_coverNbar (P : ParabolicPair R) :
    IsClosed (P.coverNbar (MonoidHom.id G) : Set G) := by
  rw [← opposite_nilradicalSubgroup]
  convert P.opposite.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
  ext n
  exact P.opposite.toUnits_mem_contractUnits_iff.symm

/-- Haar measures on the opposite radical are σ-finite. -/
theorem sigmaFinite_coverNbar (P : ParabolicPair R)
    [MeasurableSpace (P.coverNbar (MonoidHom.id G))] [BorelSpace (P.coverNbar (MonoidHom.id G))]
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] : SigmaFinite μ := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  have : LocallyCompactSpace (P.coverNbar (MonoidHom.id G)) :=
    (isClosed_coverNbar P).locallyCompactSpace
  have : SecondCountableTopology (P.coverNbar (MonoidHom.id G)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

end Compact

section Defect

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))
  {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet}
  (r : orbitSpan x → σ.Space)

/-- The defect `D_k(w) = ∫ ⟪w, F_x(k n̄)⟫ dn̄ - ⟪w, f(k)⟫`. -/
def defect (k : R.maximalCompact) (w : σ.Space) : ℂ :=
  scalarIntegral represent μ x k w - ⟪w, compactValue r k⟫_ℂ

/-- The defects `δᵢ(w) = ∫ ⟪w, F_{b_i}(n̄)⟫ dn̄ - ⟪w, r(b_i)⟫` of the basis vectors. -/
def basisDefect (w : σ.Space) (i : Fin (Module.finrank ℂ (orbitSpan x))) : ℂ :=
  scalarIntegral represent μ (Module.finBasis ℂ (orbitSpan x) i) 1 w -
    ⟪w, r (Module.finBasis ℂ (orbitSpan x) i)⟫_ℂ

/-- The continuous function `c ↦ ∑ᵢ (c⁻¹ · a)ᵢ δᵢ(w)` on `K ∩ M`. -/
def defectFun (w : σ.Space) (a : orbitSpan x) : C(P.zeroLevi.maximalCompact, ℂ) where
  toFun c := ∑ i, (Module.finBasis ℂ (orbitSpan x)).repr (orbitAct x (toCompact c)⁻¹ a) i *
    basisDefect represent μ r w i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    ((continuous_coord_orbitAct x i a).comp continuous_toCompact.inv).mul continuous_const

theorem defectFun_apply (w : σ.Space) (a : orbitSpan x) (c : P.zeroLevi.maximalCompact) :
    defectFun represent μ r w a c =
      ∑ i, (Module.finBasis ℂ (orbitSpan x)).repr (orbitAct x (toCompact c)⁻¹ a) i *
        basisDefect represent μ r w i :=
  rfl

/-- `a ↦ defectFun w a` is linear. -/
def defectFunLinear (w : σ.Space) : orbitSpan x →ₗ[ℂ] C(P.zeroLevi.maximalCompact, ℂ) where
  toFun := defectFun represent μ r w
  map_add' a a' := by
    ext c
    simp only [defectFun_apply, ContinuousMap.add_apply, map_add, Finsupp.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' t a := by
    ext c
    simp only [defectFun_apply, ContinuousMap.smul_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem defectFun_translate (w : σ.Space) (a : orbitSpan x) (h : P.zeroLevi.maximalCompact) :
    (defectFun represent μ r w a).comp
        ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩ =
      defectFun represent μ r w (orbitAct x (toCompact h) a) := by
  ext c
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, defectFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toCompact_mul, toCompact_inv, mul_inv_rev, inv_inv, orbitAct_mul]

/-- The left translates of `defectFun w a` span a finite-dimensional space. -/
theorem isLeftFinite_defectFun (w : σ.Space) (a : orbitSpan x) :
    IsLeftFinite (defectFun represent μ r w a) := by
  have hle : Submodule.span ℂ (Set.range fun h : P.zeroLevi.maximalCompact =>
      (defectFun represent μ r w a).comp
        ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩) ≤
      LinearMap.range (defectFunLinear represent μ r w) := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨orbitAct x (toCompact h) a, (defectFun_translate represent μ r w a h).symm⟩
  exact Submodule.finiteDimensional_of_le hle

/-- The defect at `k c` is the value at `c` of `defectFun w (k⁻¹ · x)`. -/
theorem defect_mul_eq_defectFun
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {w : σ.Space}
    (hint : ∀ a ∈ orbitSpan x,
      Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (1 * (n : G))⟫_ℂ)
        μ)
    (k : R.maximalCompact) (c : P.zeroLevi.maximalCompact) :
    defect represent μ r (k * toCompact c) w = defectFun represent μ r w (orbitVec x k) c := by
  rw [defect, defect_eq_sum represent μ r hK hint, defectFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basisDefect, orbitCoeff, orbitVec, orbitVec, mul_inv_rev, orbitAct_mul]

end Defect

section Levi

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- The `L¹` norm of `n̄ ↦ ⟪σ(m) z, F(g n̄)⟫` is that of `n̄ ↦ ⟪z, F(g m n̄)⟫`. -/
theorem integral_norm_inner_action_zeroLevi [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hA : OppositeRadicalConjugationStatement R)
    (hσ : σ.IsUnitary) {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] (m : P.zeroLeviSubgroup)
    (g : G) (z : σ.Space) :
    ∫ n, ‖⟪σ.action m z, F (g * (n : G))⟫_ℂ‖ ∂μ = ∫ n, ‖⟪z, F (g * m * (n : G))⟫_ℂ‖ ∂μ := by
  obtain ⟨c, hc, hmp⟩ := exists_measurePreserving_conj hA μ m
  have h : ∀ n, ‖⟪z, F (g * m * (c n : G))⟫_ℂ‖ = ‖⟪σ.action m z, F (g * (n : G))⟫_ℂ‖ := by
    intro n
    rw [hc, show g * (m : G) * ((m : G)⁻¹ * n * m) = g * n * m by group,
      inner_apply_mul_zeroLevi hσ hF]
  rw [← funext h]
  exact hmp.integral_comp c.measurableEmbedding (fun n => ‖⟪z, F (g * m * (n : G))⟫_ℂ‖)

end Levi

section KeyLemma

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))
  {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet}
  (r : orbitSpan x → σ.Space)
  [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

/-- **Covariance of the defect** under `K ∩ M`: `D_{k c}(w) = D_k(σ(c) w)`. -/
theorem defect_mul (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (hr' : ∀ a, r a ∈ leviHC P σ)
    (hr : ∀ a (w : σ.Space), w ∈ leviHC P σ → ⟪w, r a⟫_ℂ = scalarIntegral represent μ a 1 w)
    (k : R.maximalCompact) (c : P.zeroLevi.maximalCompact) (w : σ.Space) :
    defect represent μ r (k * toCompact c) w =
      defect represent μ r k (σ.action (c : P.zeroLeviSubgroup) w) := by
  have hσu := isUnitary_of_tempered hσ
  rw [defect, defect, compactValue_mul represent μ r hA hR hσ hB hν hK hr' hr,
    inner_action_inv hσu, scalarIntegral, scalarIntegral,
    ← integral_inner_mul_zeroLevi hA hσu (represent x).2 μ]
  simp only [Subgroup.coe_mul, coe_toCompact]

/-- Integrability against `M`-translates of `K ∩ M`-finite vectors. -/
theorem integrable_inner_action (hA : OppositeRadicalConjugationStatement R)
    (hR : R.IsInnerType) (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (ha : a ∈ orbitSpan x)
    (m : P.zeroLeviSubgroup) {z : σ.Space} (hz : z ∈ leviFinite P σ) (g : G) :
    Integrable (fun n : P.coverNbar (MonoidHom.id G) =>
      ⟪σ.action m z, (represent a).1 (g * (n : G))⟫_ℂ) μ :=
  integrable_inner_action_zeroLevi hA (isUnitary_of_tempered hσ) (represent a).2 μ m g z
    (integrable_inner_apply_mul represent hR hσ hB hν hK ha hz μ (g * m))

omit [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  [BorelSpace (P.coverNbar (MonoidHom.id G))] in
theorem integrable_of_continuous_leviCompact {E : Type*} [NormedAddCommGroup E]
    {f : P.zeroLevi.maximalCompact → E} (hf : Continuous f) :
    Integrable f P.zeroLevi.maximalCompactHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **The key lemma.** For `m ∈ M` and a `K ∩ M`-finite vector `z`, the compact value `f(k)`
represents the scalar integral against `σ(m) z`. -/
theorem scalarIntegral_action_eq (hA : OppositeRadicalConjugationStatement R)
    (hR : R.IsInnerType) (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (hr' : ∀ a, r a ∈ leviHC P σ)
    (hr : ∀ a (w : σ.Space), w ∈ leviHC P σ → ⟪w, r a⟫_ℂ = scalarIntegral represent μ a 1 w)
    (k : R.maximalCompact) (m : P.zeroLeviSubgroup) {z : σ.Space} (hz : z ∈ leviFinite P σ) :
    scalarIntegral represent μ x k (σ.action m z) = ⟪σ.action m z, compactValue r k⟫_ℂ := by
  have hσu := isUnitary_of_tempered hσ
  have := sigmaFinite_coverNbar P μ
  have := t2Space_group R
  set σK := σ.action.comp P.zeroLevi.maximalCompact.subtype with hσK
  have hσc : Continuous fun p : P.zeroLevi.maximalCompact × σ.Space => σK p.1 p.2 :=
    continuous_action_leviCompact σ
  set y := σ.action m z with hy
  set μK := P.zeroLevi.maximalCompactHaar with hμK
  set Φ := defectFun represent μ r y (orbitVec x k) with hΦdef
  have hσKy : ∀ c : P.zeroLevi.maximalCompact,
      σK c y = σ.action ((c : P.zeroLeviSubgroup) * m) z := by
    intro c
    rw [hσK, hy, map_mul]
    rfl
  have hΦ : ∀ c, Φ c = defect represent μ r k (σK c y) := by
    intro c
    rw [hΦdef, ← defect_mul_eq_defectFun represent μ r hK
      (fun a ha => integrable_inner_action represent μ hA hR hσ hB hν hK ha m hz 1) k c,
      defect_mul represent μ r hA hR hσ hB hν hK hr' hr]
    rfl
  -- the average `u = ∫ φ(c) σ(c) y dc`
  set u := compactAverage μK σK Φ y with hu
  have hwi := hasWeakIntegral_compactAverage (μ := μK) hσc Φ y
  have hinner : ∀ v, ⟪u, v⟫_ℂ = ∫ c, conj (Φ c) * ⟪σK c y, v⟫_ℂ ∂μK := by
    intro v
    have h := (hwi (innerSL ℂ v)).2
    simp only [innerSL_apply_apply, inner_smul_right] at h
    rw [← inner_conj_symm, h, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    simp only [map_mul, inner_conj_symm]
  have huHC : u ∈ leviHC P σ := by
    have h := isOrbitFinite_compactAverage (μ := μK) hσc
      (isLeftFinite_defectFun represent μ r y (orbitVec x k)) y
    rw [leviHC, harishChandraSpace_eq_kFiniteVectors P.zeroLevi σ.toFrechet
      (isAdmissibleLC_of_tempered hR hσ)]
    exact h
  have h0 := inner_compactValue represent μ r hR hσ hB hν hK hr k huHC
  -- interchange of the integrals over `K ∩ M` and `N̄`
  have hFc : Continuous (represent x).1 :=
    ParabolicPair.continuous_of_mem_normalizedInductionSmooth (represent x).2
  have hgc : Continuous fun p : P.zeroLevi.maximalCompact × P.coverNbar (MonoidHom.id G) =>
      conj (Φ p.1) * ⟪σK p.1 y, (represent x).1 ((k : G) * (p.2 : G))⟫_ℂ :=
    (Complex.continuous_conj.comp (Φ.continuous.comp continuous_fst)).mul
      (((continuous_orbit hσc y).comp continuous_fst).inner
        (hFc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  have hCc : Continuous fun c : P.zeroLevi.maximalCompact =>
      (k : G) * (((c : P.zeroLeviSubgroup) * m : P.zeroLeviSubgroup) : G) :=
    continuous_const.mul (continuous_subtype_val.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.mul continuous_const))
  obtain ⟨h, hhi, hle⟩ := exists_integrable_bound represent hR hσ hB hν hK
    (mem_orbitSpan_self x) hz μ (isCompact_range hCc)
  have hgi : Integrable (Function.uncurry fun (c : P.zeroLevi.maximalCompact)
      (n : P.coverNbar (MonoidHom.id G)) =>
        conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ) (μK.prod μ) := by
    refine (integrable_prod_iff hgc.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun c => ?_, ?_⟩
    · show Integrable (fun n : P.coverNbar (MonoidHom.id G) =>
        conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ) μ
      rw [hσKy c]
      exact (integrable_inner_action represent μ hA hR hσ hB hν hK (mem_orbitSpan_self x)
        _ hz k).const_mul _
    · refine Integrable.mono' (integrable_const (‖Φ‖ * ∫ n, h n ∂μ))
        hgc.aestronglyMeasurable.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun c => ?_)
      have e1 : ∫ n, ‖conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ‖ ∂μ =
          ‖Φ c‖ * ∫ n, ‖⟪z, (represent x).1
            ((k : G) * (((c : P.zeroLeviSubgroup) * m : P.zeroLeviSubgroup) : G) * (n : G))⟫_ℂ‖
              ∂μ := by
        simp only [norm_mul, Complex.norm_conj, hσKy c]
        rw [integral_const_mul, integral_norm_inner_action_zeroLevi hA hσu (represent x).2 μ]
      show ‖∫ n, ‖conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ‖ ∂μ‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e1]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm Φ c)
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hhi
          (Filter.Eventually.of_forall fun n => hle _ ⟨c, rfl⟩ n))
        (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  have hFub : scalarIntegral represent μ x k u =
      ∫ c, conj (Φ c) * scalarIntegral represent μ x k (σK c y) ∂μK := by
    calc scalarIntegral represent μ x k u
        = ∫ n, ∫ c, conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ ∂μK ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun n => hinner _)
      _ = ∫ c, ∫ n, conj (Φ c) * ⟪σK c y, (represent x).1 ((k : G) * (n : G))⟫_ℂ ∂μ ∂μK :=
          (integral_integral_swap hgi).symm
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
          beta_reduce
          rw [integral_const_mul]
          rfl
  -- `∫ |φ|² = 0`
  have hcΦ : Continuous fun c => conj (Φ c) * Φ c :=
    (Complex.continuous_conj.comp Φ.continuous).mul Φ.continuous
  have hcf : Continuous fun c => conj (Φ c) * ⟪σK c y, compactValue r k⟫_ℂ :=
    (Complex.continuous_conj.comp Φ.continuous).mul
      ((continuous_orbit hσc y).inner continuous_const)
  have hsplit : ∀ c, conj (Φ c) * scalarIntegral represent μ x k (σK c y) =
      conj (Φ c) * Φ c + conj (Φ c) * ⟪σK c y, compactValue r k⟫_ℂ := by
    intro c
    rw [hΦ c, defect]
    ring
  have hzero : ∫ c, conj (Φ c) * Φ c ∂μK = 0 := by
    rw [hinner, hFub] at h0
    simp_rw [hsplit] at h0
    rw [integral_add (integrable_of_continuous_leviCompact hcΦ)
      (integrable_of_continuous_leviCompact hcf)] at h0
    linear_combination -h0
  have hsq : ∀ c, conj (Φ c) * Φ c = ((‖Φ c‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [RCLike.conj_mul]
    push_cast
    rfl
  simp_rw [hsq] at hzero
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hzero
  have hcn : Continuous fun c => ‖Φ c‖ ^ 2 := (continuous_norm.comp Φ.continuous).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun c => sq_nonneg ‖Φ c‖)
    (integrable_of_continuous_leviCompact hcn)).1 hzero
  have hfun := (Continuous.ae_eq_iff_eq μK hcn continuous_const).1 hae
  have h1 : Φ 1 = 0 := by
    have h2 : ‖Φ 1‖ ^ 2 = 0 := congrFun hfun 1
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  rw [hΦ 1, defect, map_one] at h1
  exact sub_eq_zero.1 h1

end KeyLemma

end Langlands.RealReductive.TemperedOpposite

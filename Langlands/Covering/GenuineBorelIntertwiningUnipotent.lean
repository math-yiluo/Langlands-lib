import Langlands.Covering.GenuineBorelIntertwiningComposition
import Langlands.Covering.BorelWeylFactorization

/-! # Left invariance of the Borel intertwining integrals under the unipotent radical -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField

universe u v

variable {r : ℕ}

section Translate

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (w : Equiv.Perm (Fin r))

/-- The plus factor `β` in the factorization `a x = β a'` of an element `a` of the minus pattern
group of `w` times an upper unitriangular `x`, with `β` in the plus and `a'` in the minus pattern
group of `w`. -/
def weylMinusRightMulCocycle (x : FullUpper R r) (a : WeylMinus R w) : WeylPlus R w :=
  ((borelWeylFactorizationHomeomorph w).symm (weylMinusInclusion w a * x)).1

/-- The right action of the upper unitriangular group on the minus pattern group of `w`, viewed as
the coset space `N'_w \ N` of the plus pattern group: the minus factor `a'` of `a x = β a'`. -/
def weylMinusRightMul (x : FullUpper R r) (a : WeylMinus R w) : WeylMinus R w :=
  ((borelWeylFactorizationHomeomorph w).symm (weylMinusInclusion w a * x)).2

theorem weylPlusInclusion_cocycle_mul (x : FullUpper R r) (a : WeylMinus R w) :
    weylPlusInclusion w (weylMinusRightMulCocycle w x a) *
        weylMinusInclusion w (weylMinusRightMul w x a) =
      weylMinusInclusion w a * x := by
  have h := (borelWeylFactorizationHomeomorph (R := R) w).apply_symm_apply
    (weylMinusInclusion w a * x)
  rwa [borelWeylFactorizationHomeomorph_apply] at h

/-- The factorization of a product: `(b, a) ↦ b a x` read in plus–minus coordinates is
`(b β(a), a')`. -/
theorem borelWeylFactorizationHomeomorph_symm_mul (x : FullUpper R r) (b : WeylPlus R w)
    (a : WeylMinus R w) :
    (borelWeylFactorizationHomeomorph w).symm (borelWeylFactorizationHomeomorph w (b, a) * x) =
      (b * weylMinusRightMulCocycle w x a, weylMinusRightMul w x a) := by
  rw [Homeomorph.symm_apply_eq, borelWeylFactorizationHomeomorph_apply,
    borelWeylFactorizationHomeomorph_apply]
  dsimp only
  simp only [map_mul, mul_assoc, weylPlusInclusion_cocycle_mul]

theorem weylMinusRightMul_inv_apply (x : FullUpper R r) (a : WeylMinus R w) :
    weylMinusRightMul w x⁻¹ (weylMinusRightMul w x a) = a := by
  have h := weylPlusInclusion_cocycle_mul w x a
  have h2 : borelWeylFactorizationHomeomorph w ((weylMinusRightMulCocycle w x a)⁻¹, a) =
      weylMinusInclusion w (weylMinusRightMul w x a) * x⁻¹ := by
    rw [borelWeylFactorizationHomeomorph_apply, map_inv, eq_inv_mul_of_mul_eq h]
    group
  change ((borelWeylFactorizationHomeomorph w).symm
    (weylMinusInclusion w (weylMinusRightMul w x a) * x⁻¹)).2 = a
  rw [(Homeomorph.symm_apply_eq _).2 h2.symm]

theorem continuous_weylMinusRightMul (x : FullUpper R r) :
    Continuous (weylMinusRightMul w x) :=
  continuous_snd.comp ((borelWeylFactorizationHomeomorph w).symm.continuous.comp
    ((Continuous.subtype_mk continuous_subtype_val _).mul continuous_const))

/-- The right action `a ↦ a'` of `x` on the minus pattern group, a homeomorphism with inverse the
action of `x⁻¹`. -/
def weylMinusRightMulHomeomorph (x : FullUpper R r) : WeylMinus R w ≃ₜ WeylMinus R w where
  toFun := weylMinusRightMul w x
  invFun := weylMinusRightMul w x⁻¹
  left_inv a := weylMinusRightMul_inv_apply w x a
  right_inv a := by simpa only [inv_inv] using weylMinusRightMul_inv_apply w x⁻¹ a
  continuous_toFun := continuous_weylMinusRightMul w x
  continuous_invFun := continuous_weylMinusRightMul w x⁻¹

end Translate

section Adeles

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

/-- **The right action of `N(𝔸_K)` on `N'_w \ N(𝔸_K) ≅ N_w(𝔸_K)` preserves the entry measure.**
For an additive Haar measure `μ` on `𝔸_K`, the map `a ↦ a'` defined by `a x = β a'` (plus factor
`β`, minus factor `a'`) preserves the product of copies of `μ` on the entries of the minus pattern
of `w`. -/
theorem measurePreserving_weylMinusRightMul (w : Equiv.Perm (Fin r)) (μ : Measure (Adeles K))
    [SigmaFinite μ]
    [μ.IsAddHaarMeasure] (x : FullUpper (Adeles K) r) :
    MeasurePreserving (weylMinusRightMul w x)
      (patternAdeleMeasure K (weylMinusPattern w) (weylMinusTransitive w) μ)
      (patternAdeleMeasure K (weylMinusPattern w) (weylMinusTransitive w) μ) := by
  classical
  let _ := adeles_locallyCompactSpace K
  set νP := patternAdeleMeasure K (weylPlusPattern w) (weylPlusTransitive w) μ with hνP
  set νQ := patternAdeleMeasure K (weylMinusPattern w) (weylMinusTransitive w) μ with hνQ
  set νT := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ with hνT
  have := patternAdeleMeasure_isMulRightInvariant K (weylPlusPattern w) (weylPlusTransitive w) μ
  have := patternAdeleMeasure_isMulRightInvariant K (fullUpperPattern (r := r))
    fullUpperTransitive μ
  let Φ := borelWeylFactorizationHomeomorph (R := Adeles K) w
  have : SFinite νP := by rw [hνP]; unfold patternAdeleMeasure; infer_instance
  have : SFinite νQ := by rw [hνQ]; unfold patternAdeleMeasure; infer_instance
  have hΦ : MeasurePreserving Φ (νP.prod νQ) νT :=
    measurePreserving_borelWeylFactorization (v := w) (K := K) μ
  have hΦs : MeasurePreserving Φ.symm νT (νP.prod νQ) := hΦ.symm Φ.toMeasurableEquiv
  have hR : MeasurePreserving (· * x) νT νT := measurePreserving_mul_right νT x
  have hΨ : MeasurePreserving (fun z => Φ.symm (Φ z * x)) (νP.prod νQ) (νP.prod νQ) :=
    hΦs.comp (hR.comp hΦ)
  have hφ : Measurable (weylMinusRightMul w x) := (continuous_weylMinusRightMul w x).measurable
  -- a set of finite positive measure in the plus group
  obtain ⟨D₀, hDc, hD0⟩ := exists_compact_mem_nhds (0 : Adeles K)
  let D := toMeasurable μ D₀
  have hDm : MeasurableSet D := measurableSet_toMeasurable μ D₀
  have hDpos : μ D ≠ 0 := by
    rw [measure_toMeasurable]
    exact (Measure.measure_pos_of_mem_nhds μ hD0).ne'
  have hDtop : μ D ≠ ⊤ := by
    rw [measure_toMeasurable]
    exact hDc.measure_lt_top.ne
  let eP := unitriangularPatternHomeomorph (R := Adeles K) (weylPlusPattern w)
    (weylPlusTransitive w)
  let C : Set (WeylPlus (Adeles K) w) := eP ⁻¹' Set.univ.pi fun _ => D
  have hC : MeasurableSet C :=
    eP.continuous.measurable (MeasurableSet.univ_pi fun _ => hDm)
  have hνC : νP C = ∏ _ : UnitriangularPatternEntry (weylPlusPattern w), μ D := by
    rw [hνP, patternAdeleMeasure, Measure.map_apply eP.symm.continuous.measurable hC]
    have : eP.symm ⁻¹' C = Set.univ.pi fun _ => D := by
      ext X
      simp [C]
    rw [this, Measure.pi_pi]
  have hC0 : νP C ≠ 0 := by
    rw [hνC]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hDpos
  have hCtop : νP C ≠ ⊤ := by
    rw [hνC]
    exact ENNReal.prod_ne_top fun _ _ => hDtop
  refine ⟨hφ, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hφ hB]
  have hS : MeasurableSet ((fun z => Φ.symm (Φ z * x)) ⁻¹' (C ×ˢ B)) :=
    hΨ.measurable (hC.prod hB)
  have h1 := hΨ.measure_preimage (hC.prod hB).nullMeasurableSet
  rw [Measure.prod_prod, Measure.prod_apply_symm hS] at h1
  have hslice (a : WeylMinus (Adeles K) w) :
      νP ((fun b => (b, a)) ⁻¹' ((fun z => Φ.symm (Φ z * x)) ⁻¹' (C ×ˢ B))) =
        (weylMinusRightMul w x ⁻¹' B).indicator (fun _ => νP C) a := by
    have hpre : (fun b => (b, a)) ⁻¹' ((fun z => Φ.symm (Φ z * x)) ⁻¹' (C ×ˢ B)) =
        if weylMinusRightMul w x a ∈ B then (· * weylMinusRightMulCocycle w x a) ⁻¹' C
        else ∅ := by
      ext b
      simp only [Set.mem_preimage, Φ, borelWeylFactorizationHomeomorph_symm_mul, Set.mem_prod]
      split_ifs with h <;> simp [h]
    rw [hpre]
    split_ifs with h
    · rw [Set.indicator_of_mem (by exact h), measure_preimage_mul_right]
    · rw [Set.indicator_of_notMem (by exact h), measure_empty]
  simp_rw [hslice] at h1
  rw [lintegral_indicator_const (hφ hB)] at h1
  exact (ENNReal.mul_right_inj hC0 hCtop).1 h1

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- A function left invariant under the block lifts of `U` is left invariant under every
homomorphic lift of the upper unitriangular group compatible with them: such a lift is a product
of block lifts, one for each column (`borelColumn_product`). -/
theorem lift_mul_eq_of_isCompatibleBorelLift {l : upperUnipotent r (Adeles K) →* E}
    (hl : IsCompatibleBorelLift U l) {f : E → ℂ}
    (hf : ∀ {a b : ℕ} (h : a + b = r) (y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h y * e) = f e)
    (x : upperUnipotent r (Adeles K)) (e : E) : f (l x * e) = f e := by
  let X := x.val.val
  have hX : borelMatrixUpperUnipotent X = x := unitriangularEntryEquiv.symm_apply_apply x
  have hcol (j : Fin r) (e : E) : f (l (borelColumnUpperUnipotent X j) * e) = f e := by
    have h : l (borelColumnUpperUnipotent X j) =
        U.lift _ (Multiplicative.ofAdd (borelColumnBlock X j)) :=
      hl _ (Multiplicative.ofAdd (borelColumnBlock X j))
    rw [h]
    exact hf _ _ e
  have hlist : ∀ L : List (upperUnipotent r (Adeles K)),
      (∀ y ∈ L, ∀ e, f (l y * e) = f e) → ∀ e, f (l L.prod * e) = f e := by
    intro L hL
    induction L with
    | nil => intro e; simp
    | cons y L ih =>
      intro e
      rw [List.prod_cons, map_mul, mul_assoc, hL y List.mem_cons_self,
        ih (fun z hz => hL z (List.mem_cons_of_mem y hz))]
  rw [← hX, ← borelColumn_product]
  apply hlist
  intro y hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact hcol _

/-- **Left invariance of the Borel intertwining integral under `N(𝔸_K)`.** Let the projection `p`
have central kernel killed by a positive integer `n`, let `l` be a homomorphic lift of the adelic
upper unitriangular group compatible with the block lifts of `U`, and let `μ` be an additive Haar
measure on `𝔸_K`. If `f` is left invariant under `l(N(𝔸_K))`, then so is the Borel intertwining
integral: `I_w f (l(x) g) = I_w f (g)` for every `x` and `g`. No integrability is assumed: the
integrands at `l(x) g` and at `g` differ by the measure-preserving homeomorphism
`weylMinusRightMul`, so both sides are Bochner integrals of the same function up to this change of
variables. -/
theorem borelIntertwiningIntegral_lift_mul {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (hf : ∀ x e, f (l x * e) = f e)
    (x : upperUnipotent r (Adeles K)) (g : E) :
    borelIntertwiningIntegral U μ w f (l x * g) = borelIntertwiningIntegral U μ w f g := by
  let eQ := unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern w⁻¹)
    (weylMinusTransitive w⁻¹)
  let x' : FullUpper (Adeles K) r := fullUpperEquiv.symm x
  let σ := s (GroupScheme.GeneralLinear.permGL K w)
  have hconv (G : WeylMinus (Adeles K) w⁻¹ → ℂ) :
      ∫ X, G (eQ.symm X) ∂(Measure.pi fun _ => μ) =
        ∫ a, G a ∂(patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ) :=
    (eQ.symm.measurableEmbedding.integral_map G).symm
  rw [borelIntertwiningIntegral_eq_pattern U l hl μ, borelIntertwiningIntegral_eq_pattern U l hl μ]
  change ∫ X, (fun a : WeylMinus (Adeles K) w⁻¹ => f (σ⁻¹ * l a.val * (l x * g))) (eQ.symm X)
      ∂(Measure.pi fun _ => μ) =
    ∫ X, (fun a : WeylMinus (Adeles K) w⁻¹ => f (σ⁻¹ * l a.val * g)) (eQ.symm X)
      ∂(Measure.pi fun _ => μ)
  refine (hconv fun a => f (σ⁻¹ * l a.val * (l x * g))).trans
    (Eq.trans ?_ (hconv fun a => f (σ⁻¹ * l a.val * g)).symm)
  refine Eq.trans ?_ ((measurePreserving_weylMinusRightMul w⁻¹ μ x').integral_comp
      (weylMinusRightMulHomeomorph w⁻¹ x').measurableEmbedding
      (fun a => f (σ⁻¹ * l a.val * g)))
  congr 1
  funext a
  have hfac := congrArg Subtype.val (weylPlusInclusion_cocycle_mul w⁻¹ x' a)
  have hmul : l a.val * l x = l (weylMinusRightMulCocycle w⁻¹ x' a).val *
      l (weylMinusRightMul w⁻¹ x' a).val := by
    rw [← map_mul, ← map_mul]
    exact congrArg l hfac.symm
  have hc := borelLift_weylPlus_conjugate U hn hcent hpow l (hl.proj_apply U) w⁻¹
    (weylMinusRightMulCocycle w⁻¹ x' a)
  have hσ : σ⁻¹ = s (permutation r K w⁻¹) := by
    simp only [σ, permGL_eq_permutation, map_inv]
  calc f (σ⁻¹ * l a.val * (l x * g)) = f (σ⁻¹ * (l a.val * l x) * g) := by
        simp only [mul_assoc]
    _ = f (σ⁻¹ * l (weylMinusRightMulCocycle w⁻¹ x' a).val * σ *
        (σ⁻¹ * l (weylMinusRightMul w⁻¹ x' a).val * g)) := by
        rw [hmul]
        congr 1
        group
    _ = f (l (weylPlusConjugate w⁻¹ (weylMinusRightMulCocycle w⁻¹ x' a)) *
        (σ⁻¹ * l (weylMinusRightMul w⁻¹ x' a).val * g)) := by
        rw [← hc, ← hσ, inv_inv]
    _ = _ := hf _ _

/-- **The intertwining integral keeps the unipotent part of the induced law.** If `f` is left
invariant under the block lifts of `U`, then so is `I_w f`, under the hypotheses of
`borelIntertwiningIntegral_lift_mul`. This is the second condition of `IsBorelInducedLaw` for
`I_w f`. -/
theorem borelIntertwiningIntegral_unipotentLift_mul {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ)
    (hf : ∀ {a b : ℕ} (h : a + b = r) (y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h y * e) = f e)
    {a b : ℕ} (h : a + b = r) (y : AdelicBlockUnipotent K a b) (g : E) :
    borelIntertwiningIntegral U μ w f (U.lift h y * g) = borelIntertwiningIntegral U μ w f g := by
  rw [← hl h y]
  exact borelIntertwiningIntegral_lift_mul U hn hcent hpow l hl μ w f
    (lift_mul_eq_of_isCompatibleBorelLift U hl hf) _ g

/-- The same invariance when `p` is surjective, with the canonical splitting of
`isCompatibleBorelLift_splitting` as the compatible lift. -/
theorem borelIntertwiningIntegral_unipotentLift_mul_of_surjective {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hsurj : Function.Surjective p)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ)
    (hf : ∀ {a b : ℕ} (h : a + b = r) (y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h y * e) = f e)
    {a b : ℕ} (h : a + b = r) (y : AdelicBlockUnipotent K a b) (g : E) :
    borelIntertwiningIntegral U μ w f (U.lift h y * g) = borelIntertwiningIntegral U μ w f g :=
  borelIntertwiningIntegral_unipotentLift_mul U hn hcent hpow _
    (isCompatibleBorelLift_splitting U hn hcent hpow hsurj) μ w f hf h y g

end Adeles

end Langlands.Covering.GenuineAutomorphic

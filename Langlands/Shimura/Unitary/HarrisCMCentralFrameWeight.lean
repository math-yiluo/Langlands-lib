import Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison
import Langlands.Shimura.Unitary.HarrisScalarLocalNorm

/-! # The common central weight of the Harris CM right-frame polynomial -/

noncomputable section

open NumberField _root_.Algebra Finset

namespace Langlands.Shimura.KottwitzDual

open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzUnramified

variable {S : Type*} {n : ℕ}

/-- In the Harris CM orientation the weight common to the right-frame factors
comes from the inverse of the selected CM scalar cocharacter. -/
def harrisCMCentralWeight (S : Type*) (n : ℕ) : ℤ × (S → Fin n → ℤ) :=
  (-1, fun _ _ => -1)

theorem twoRhoPairing_harrisCMCentralWeight [Fintype S] :
    twoRhoPairing (harrisCMCentralWeight S n) = 0 := by
  unfold twoRhoPairing
  refine Finset.sum_eq_zero fun τ _ => ?_
  change (∑ k : Fin n, ((n : ℤ) - 1 - 2 * ((k : ℕ) : ℤ)) * (-1)) = 0
  rw [← Finset.sum_mul, sum_rho_coeff, zero_mul]

theorem twoRhoPairing_norm_harrisCMCentralWeight [Fintype S] (G : CMPerm S) (f : ℕ) :
    twoRhoPairing (normCochar n G f (harrisCMCentralWeight S n)) = 0 := by
  rw [twoRhoPairing_normCochar, twoRhoPairing_harrisCMCentralWeight, mul_zero]

theorem normCochar_harrisCMCentralWeight_fst (G : CMPerm S) (f : ℕ) :
    (normCochar n G f (harrisCMCentralWeight S n)).1 = -(f : ℤ) := by
  let fst : (ℤ × (S → Fin n → ℤ)) →+ ℤ := AddMonoidHom.fst _ _
  change fst (normCochar n G f (harrisCMCentralWeight S n)) = _
  rw [normCochar, map_sum]
  simp [fst, cocharPullback_apply, harrisCMCentralWeight, nsmul_eq_mul]

theorem normCochar_harrisCMCentralWeight_snd (G : CMPerm S) (f : ℕ) (τ : S) (j : Fin n) :
    (normCochar n G f (harrisCMCentralWeight S n)).2 τ j =
      ∑ a ∈ Finset.range f, if CMPerm.crosses (G ^ a) τ then (0 : ℤ) else -1 := by
  let eval : (ℤ × (S → Fin n → ℤ)) →+ ℤ :=
    { toFun := fun a => a.2 τ j
      map_zero' := rfl
      map_add' _ _ := rfl }
  change eval (normCochar n G f (harrisCMCentralWeight S n)) = _
  rw [normCochar, map_sum]
  simp [eval, cocharPullback_apply, harrisCMCentralWeight]

private theorem cocharPullback_normCochar_eq (G : CMPerm S) (f : ℕ)
    (a : ℤ × (S → Fin n → ℤ)) (ha : cocharPullback n (G ^ f) a = a) :
    cocharPullback n G (normCochar n G f a) = normCochar n G f a := by
  let c : ℕ → ℤ × (S → Fin n → ℤ) := fun j => cocharPullback n (G ^ j) a
  have h : (∑ j ∈ Finset.range f, c (j + 1)) + a = (∑ j ∈ Finset.range f, c j) + a := by
    calc
      (∑ j ∈ Finset.range f, c (j + 1)) + a =
          ∑ j ∈ Finset.range (f + 1), c j := by
        rw [Finset.sum_range_succ']
        simp [c, cocharPullback_one, add_comm]
      _ = (∑ j ∈ Finset.range f, c j) + a := by
        rw [Finset.sum_range_succ]
        exact congrArg ((∑ j ∈ Finset.range f, c j) + ·) ha
  unfold normCochar
  rw [map_sum]
  simp_rw [← cocharPullback_mul, ← pow_succ]
  exact add_right_cancel h

section HarrisCM

variable {E F A L : Type}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Field L] [NumberField L] [IsCMField L] [IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  {σ : SecondKindInvolution E F A}
  (C : HarrisSignatureCharts σ n (harrisCMSection E (algebraMap L F) τ₀))

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

open Classical in
/-- The Harris base weight is independent of the distinguished factor. -/
theorem harrisBaseWeight_eq_harrisCMCentralWeight :
    harrisBaseWeight (n := n) (cmHodge hΦ C.hodgeFunction) C.distinguished =
      harrisCMCentralWeight (E →+* ℝ) n := by
  refine Prod.ext rfl (funext fun τ => funext fun _ => ?_)
  by_cases hτ : τ = C.distinguished
  · simp [harrisBaseWeight, harrisCMCentralWeight, hτ]
  · have hz : cmHodge hΦ C.hodgeFunction (τ, false) = 0 := by
      simpa only [cmHodge, cmFactorEmbeddingEquiv_apply, cmFactorEmbedding,
        Bool.false_eq_true, ite_false, ite_eq_right hτ] using
        harrisCharts_hodgeFunction_conjugate_section hΦ C τ
    simp [harrisBaseWeight, harrisCMCentralWeight, hτ, hz]

variable {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

private theorem frobeniusPerm_comp_scalar (φ : F →+* ℂ) :
    (frobeniusPerm F p θ φ).comp (algebraMap L F) =
      frobeniusPerm L p θ (φ.comp (algebraMap L F)) := by
  ext x
  apply θ.injective
  simpa only [RingHom.comp_apply, theta_frobeniusPerm_apply]

private theorem frobeniusPerm_pow_comp_scalar (a : ℕ) (φ : F →+* ℂ) :
    ((frobeniusPerm F p θ ^ a) φ).comp (algebraMap L F) =
      (frobeniusPerm L p θ ^ a) (φ.comp (algebraMap L F)) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, frobeniusPerm_comp_scalar θ, ih]

/-- Frobenius crosses the selected CM type at any real factor exactly when its
restriction to the imaginary quadratic subfield moves the selected embedding. -/
theorem harrisCM_frobeniusCrosses_eq_false (a : ℕ) (τ : E →+* ℝ) :
    CMPerm.crosses (frobeniusCMPerm hΦ θ ^ a) τ = false ↔
      (frobeniusPerm L p θ ^ a) τ₀ = τ₀ := by
  let y := ((frobeniusCMPerm hΦ θ ^ a : CMPerm (E →+* ℝ)) : Equiv.Perm _) (τ, true)
  have hy : (frobeniusPerm F p θ ^ a) (Φ τ) = cmFactorEmbedding Φ y := by
    simpa only [cmFactorEmbedding, ite_true] using
      (frobeniusCMPerm_pow_apply_eq_iff hΦ θ a (τ, true) y).mp rfl
  have hs : (cmFactorEmbedding Φ y).comp (algebraMap L F) =
      (frobeniusPerm L p θ ^ a) τ₀ := by
    rw [← hy, frobeniusPerm_pow_comp_scalar θ, harrisCMSection_comp]
  rw [← hs, ← eq_harrisCMSection_realPlaceBelow_iff (E := E) (ι := algebraMap L F) (τ₀ := τ₀),
    realPlaceBelow_cmFactorEmbedding Φ hΦ]
  have hsel : cmFactorEmbedding Φ y = Φ y.1 ↔ y.2 = true := by
    constructor
    · intro he
      have he' : (cmFactorEmbeddingEquiv Φ hΦ) y =
          (cmFactorEmbeddingEquiv Φ hΦ) (y.1, true) := by
        rw [cmFactorEmbeddingEquiv_apply, cmFactorEmbeddingEquiv_apply, he] <;> rfl
      exact congrArg Prod.snd ((cmFactorEmbeddingEquiv Φ hΦ).injective he')
    · intro he
      simp [cmFactorEmbedding, he]
  change (!y.2) = false ↔ cmFactorEmbedding Φ y = Φ y.1
  rw [hsel]
  cases y.2 <;> decide

/-- The period of the selected quadratic embedding divides the Harris Hodge
period, by restricting the fixed distinguished embedding. -/
theorem frobeniusPerm_pow_fixes_harrisCMScalar (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    (frobeniusPerm L p θ ^ localDegree p θ C.hodgeFunction) τ₀ = τ₀ := by
  have hf := (frobeniusPerm_pow_fixes_harrisCM_iff C θ hrank _).mpr
    (hodgeOrbitDegree_preserves _ _)
  have he := congrArg (fun φ : F →+* ℂ => φ.comp (algebraMap L F)) hf
  simpa only [frobeniusPerm_pow_comp_scalar θ, harrisCMSection_comp] using he

/-- In the selected CM factors the matrix exponent of the norm is the
negative ratio of the two periods. At an unramified quadratic place the
denominator is its residue degree. -/
theorem norm_harrisCMCentralWeight_eq_of_unramified_scalar
    (hunr : IsUnramifiedAt (rationalPrimePlace p) L)
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    let f := localDegree p θ C.hodgeFunction
    let d := inertiaDegree (harrisPlace p θ τ₀)
    normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n) =
      (-(f : ℤ), fun _ _ => -((f / d : ℕ) : ℤ)) := by
  classical
  dsimp only
  apply Prod.ext (normCochar_harrisCMCentralWeight_fst _ _)
  funext τ j
  rw [normCochar_harrisCMCentralWeight_snd]
  have he (a : ℕ) :
      (if CMPerm.crosses (frobeniusCMPerm hΦ θ ^ a) τ then (0 : ℤ) else -1) =
        -(if (frobeniusPerm L p θ ^ a) τ₀ = τ₀ then (1 : ℤ) else 0) := by
    cases hb : CMPerm.crosses (frobeniusCMPerm hΦ θ ^ a) τ with
    | false =>
        simp [hb, (harrisCM_frobeniusCrosses_eq_false θ a τ).mp hb]
    | true =>
        have hf : (frobeniusPerm L p θ ^ a) τ₀ ≠ τ₀ := fun h =>
          (by decide : true ≠ false) (hb.symm.trans ((harrisCM_frobeniusCrosses_eq_false θ a τ).mpr h))
        simp [hb, hf]
  simp_rw [he]
  rw [Finset.sum_neg_distrib]
  obtain ⟨hper, horb⟩ := frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hunr τ₀
  rw [sum_range_frobeniusPerm_pow_eq θ (frobeniusPerm_pow_fixes_harrisCMScalar C θ hrank)
    hper horb (hodgeOrbitDegree_pos _ _) τ₀, if_pos rfl]

open Classical in
/-- The matrix exponents of the norm at a CM place are supported above the
selected quadratic place. The common exponent there is the negative degree of the
distinguished completion of the full CM field over the selected quadratic completion. -/
theorem exponents_eq_harrisCMScalar_norm
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n))
    (φ : F →+* ℂ) (j : Fin n) :
    m.1.1 (harrisPlace p θ φ) j =
      if harrisPlace p θ (φ.comp (algebraMap L F)) = harrisPlace p θ τ₀ then
        -((localDegree p θ C.hodgeFunction / inertiaDegree (harrisPlace p θ τ₀) : ℕ) : ℤ)
      else 0 := by
  classical
  let f := localDegree p θ C.hodgeFunction
  let d := inertiaDegree (harrisPlace p θ τ₀)
  have hL : IsUnramifiedAt (rationalPrimePlace p) L := isUnramifiedAt_subfield hunr
  have hbase := hm.trans (norm_harrisCMCentralWeight_eq_of_unramified_scalar C θ hL hrank)
  have hmul : m.1.2 = -(f : ℤ) := congrArg Prod.fst hbase
  have hsel (τ : E →+* ℝ) (i : Fin n) :
      m.1.1 (harrisPlace p θ (Φ τ)) i = -((f / d : ℕ) : ℤ) :=
    congrArg (fun x => x.2 τ i) hbase
  obtain ⟨⟨τ, b⟩, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective φ
  cases b
  · have hcomp : (ComplexEmbedding.conjugate (Φ τ)).comp (algebraMap L F) =
        ComplexEmbedding.conjugate τ₀ := by
      change ComplexEmbedding.conjugate ((Φ τ).comp (algebraMap L F)) = _
      rw [harrisCMSection_comp]
    simp only [cmFactorEmbeddingEquiv_apply, cmFactorEmbedding, Bool.false_eq_true, ite_false,
      hcomp, harrisPlace_conjugate E p θ (Φ τ)]
    have h := m.2 (harrisPlace p θ (Φ τ)) j.rev
    change m.1.1 (harrisPlace p θ (Φ τ)) j.rev +
      m.1.1 (placeConj (E := E) (rationalPrimePlace p) (harrisPlace p θ (Φ τ))) j.rev.rev =
        m.1.2 at h
    rw [Fin.rev_rev, hsel, hmul] at h
    have hd := inertiaDegree_harrisPlace_quadratic θ τ₀ hL
    change _ = if harrisPlace p θ (ComplexEmbedding.conjugate τ₀) = harrisPlace p θ τ₀ then
      -((f / d : ℕ) : ℤ) else 0
    change d = _ at hd
    split_ifs with hq
    · rw [if_pos hq] at hd
      have hper := (frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hL τ₀).1
      have hdvd : d ∣ f := by
        change inertiaDegree (harrisPlace p θ τ₀) ∣ f
        rw [← hper, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
          Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
        exact frobeniusPerm_pow_fixes_harrisCMScalar C θ hrank
      have hdeg := Nat.div_mul_cancel hdvd
      rw [hd] at h hdeg ⊢
      omega
    · rw [if_neg hq] at hd
      rw [hd, Nat.div_one] at h
      omega
  · simpa only [cmFactorEmbeddingEquiv_apply, cmFactorEmbedding, ite_true,
      harrisCMSection_comp, if_pos rfl] using hsel τ j

/-- The norm of the common weight is rational whenever the Frobenius power
fixes the selected quadratic embedding and the CM field is unramified. -/
theorem exists_embeddingCochar_eq_norm_harrisCMCentralWeight
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F) (f : ℕ)
    (hfix : (frobeniusPerm L p θ ^ f) τ₀ = τ₀) :
    ∃ m : localCocharacters E F (rationalPrimePlace p) n,
      embeddingCochar θ Φ m =
        normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n) := by
  apply frobeniusInvariantsRational_of_isUnramifiedAt p θ hΦ n hunr
  apply cocharPullback_normCochar_eq
  rw [cocharPullback_apply]
  refine Prod.ext ?_ ?_
  · rfl
  · funext τ j
    have hc := (harrisCM_frobeniusCrosses_eq_false (F := F) θ f τ).mpr hfix
    simp [harrisCMCentralWeight, hc]

/-- The local matrix exponents of the norm of the common weight are constant
within each factor, including at the conjugate places. -/
theorem exponents_eq_of_embeddingCochar_eq_norm_harrisCMCentralWeight (f : ℕ)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n))
    (w : FinitePlacesAbove F (rationalPrimePlace p)) (i j : Fin n) :
    m.1.1 w i = m.1.1 w j := by
  have h (τ : E →+* ℝ) (i j : Fin n) :
      m.1.1 (harrisPlace p θ (Φ τ)) i = m.1.1 (harrisPlace p θ (Φ τ)) j := by
    change (embeddingCochar θ Φ m).2 τ i = (embeddingCochar θ Φ m).2 τ j
    rw [hm, normCochar_harrisCMCentralWeight_snd, normCochar_harrisCMCentralWeight_snd]
  obtain ⟨φ, rfl⟩ := harrisPlace_surjective p θ w
  obtain ⟨⟨τ, b⟩, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective φ
  cases b
  · have hb : cmFactorEmbeddingEquiv Φ hΦ (τ, false) = ComplexEmbedding.conjugate (Φ τ) := by
      simp [cmFactorEmbedding]
    rw [hb, harrisPlace_conjugate E]
    have hi := m.2 (harrisPlace p θ (Φ τ)) i.rev
    have hj := m.2 (harrisPlace p θ (Φ τ)) j.rev
    rw [Fin.rev_rev, h τ i.rev j.rev] at hi
    rw [Fin.rev_rev] at hj
    omega
  · have hb : cmFactorEmbeddingEquiv Φ hΦ (τ, true) = Φ τ := by simp [cmFactorEmbedding]
    rw [hb]
    exact h τ i j

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] (c : UnramifiedChart σ (rationalPrimePlace p) n)

/-- The torus point of the norm of the common weight is central in the local group. -/
theorem norm_harrisCMCentralWeight_cocharPoint_commute (hn : 0 < n) (f : ℕ)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n))
    (g : LocalPoints σ (rationalPrimePlace p)) :
    Commute (c.cocharPoint m : LocalPoints σ (rationalPrimePlace p)) g := by
  let k₀ : Fin n := ⟨0, hn⟩
  change (c.cocharPoint m : LocalPoints σ (rationalPrimePlace p)) * g =
    g * (c.cocharPoint m : LocalPoints σ (rationalPrimePlace p))
  apply points_ext c.charts
  · simp only [map_mul, c.pointUnit_cocharPoint, Units.val_mul]
    funext w
    simp only [Pi.mul_apply, cocharMatrixUnit_val]
    have h : (fun k : Fin n => ((primeUnit (rationalPrimePlace p) w ^ m.1.1 w k :
      (w.1.adicCompletion F)ˣ) : w.1.adicCompletion F)) =
        fun _ => ((primeUnit (rationalPrimePlace p) w ^ m.1.1 w k₀ :
          (w.1.adicCompletion F)ˣ) : w.1.adicCompletion F) := by
      funext k
      rw [exponents_eq_of_embeddingCochar_eq_norm_harrisCMCentralWeight θ f m hm w k k₀]
    rw [h]
    exact (Matrix.scalar_commute _ (fun a => by
      change _ * a = a * _
      exact mul_comm _ _) _).eq
  · exact mul_comm _ _

/-- In the normalized lift the common factor is just the character of the
corresponding rational cocharacter point, since its pairing with `2ρ` vanishes. -/
theorem cocharPairing_norm_harrisCMCentralWeight_eq
    {Ω : Type*} [Field Ω] (s : SqrtPrime (rationalPrimePlace p) Ω)
    (ξ : c.torus →* Ωˣ) (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ))
    (ht : IsNormalizedLift c θ («Φ» := Φ) s ξ t) (f : ℕ)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n)) :
    cocharPairing t (normCochar n (frobeniusCMPerm hΦ θ) f (harrisCMCentralWeight (E →+* ℝ) n)) =
      ξ (c.cocharHom (Multiplicative.ofAdd m)) := by
  rw [← hm, ht m, hm, twoRhoPairing_norm_harrisCMCentralWeight, zpow_zero, mul_one]

end HarrisCM

end Langlands.Shimura.KottwitzDual

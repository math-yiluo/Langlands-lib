import Langlands.Endoscopy.SU21.GammaInduction
import Langlands.Endoscopy.SU21.NormFourier
import Langlands.Endoscopy.TateStripProof

/-! # The quadratic gamma induction on the unitary strip, up to a constant -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21.NormInduction

universe u v

section Characters

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q} (T : K.TopologicalData)

theorem characterExtension_of_ne_zero (χ : @Quasicharacter K.Carrier _ T.topology)
    {x : K.Carrier} (hx : x ≠ 0) :
    LocalFactor.PadicAbelian.characterExtension T χ x = (χ (Units.mk0 x hx) : ℂ) := by
  unfold LocalFactor.PadicAbelian.characterExtension
  simp only [hx, ↓reduceDIte]

theorem characterExtension_zero' (χ : @Quasicharacter K.Carrier _ T.topology) :
    LocalFactor.PadicAbelian.characterExtension T χ 0 = 0 := by
  unfold LocalFactor.PadicAbelian.characterExtension
  simp only [↓reduceDIte]

theorem characterExtension_inv_char (χ : @Quasicharacter K.Carrier _ T.topology)
    (x : K.Carrier) :
    LocalFactor.PadicAbelian.characterExtension T χ⁻¹ x =
      (LocalFactor.PadicAbelian.characterExtension T χ x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, characterExtension_zero', characterExtension_zero', inv_zero]
  · rw [characterExtension_of_ne_zero T _ hx, characterExtension_of_ne_zero T _ hx]
    rw [show χ⁻¹ (Units.mk0 x hx) = (χ (Units.mk0 x hx))⁻¹ from rfl, Units.val_inv_eq_inv_val]

theorem characterExtension_mul_char (χ κ : @Quasicharacter K.Carrier _ T.topology)
    (x : K.Carrier) :
    LocalFactor.PadicAbelian.characterExtension T (χ * κ) x =
      LocalFactor.PadicAbelian.characterExtension T χ x *
        LocalFactor.PadicAbelian.characterExtension T κ x := by
  by_cases hx : x = 0
  · rw [hx, characterExtension_zero', characterExtension_zero', zero_mul]
  · rw [characterExtension_of_ne_zero T _ hx, characterExtension_of_ne_zero T _ hx,
      characterExtension_of_ne_zero T _ hx]
    rw [show (χ * κ) (Units.mk0 x hx) = χ (Units.mk0 x hx) * κ (Units.mk0 x hx) from rfl,
      Units.val_mul]

theorem characterExtension_inv_arg (χ : @Quasicharacter K.Carrier _ T.topology)
    (x : K.Carrier) :
    LocalFactor.PadicAbelian.characterExtension T χ x⁻¹ =
      (LocalFactor.PadicAbelian.characterExtension T χ x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, characterExtension_zero', inv_zero]
  · rw [characterExtension_of_ne_zero T _ hx, characterExtension_of_ne_zero T _ (inv_ne_zero hx)]
    have : Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := Units.ext (by simp)
    rw [this, map_inv, Units.val_inv_eq_inv_val]

theorem characterExtension_ne_zero (χ : @Quasicharacter K.Carrier _ T.topology)
    {x : K.Carrier} (hx : x ≠ 0) :
    LocalFactor.PadicAbelian.characterExtension T χ x ≠ 0 := by
  rw [characterExtension_of_ne_zero T _ hx]
  exact Units.ne_zero _

theorem characterExtension_sign_mul_self (η : @Quasicharacter K.Carrier _ T.topology)
    (h2 : ∀ a, η a ^ 2 = 1) {x : K.Carrier} (hx : x ≠ 0) :
    LocalFactor.PadicAbelian.characterExtension T η x *
      LocalFactor.PadicAbelian.characterExtension T η x = 1 := by
  rw [characterExtension_of_ne_zero T _ hx, ← Units.val_mul, ← sq, h2, Units.val_one]

/-- A sign character is its own inverse. -/
theorem sign_inv_eq (η : @Quasicharacter K.Carrier _ T.topology) (h2 : ∀ a, η a ^ 2 = 1) :
    η⁻¹ = η := by
  let := T.topology
  ext a
  have h := h2 a
  rw [sq] at h
  rw [show η⁻¹ a = (η a)⁻¹ from rfl, inv_eq_of_mul_eq_one_right h]

end Characters

section BallMeasure

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}

/-- The volume of a small ball about `t` is `|t|²` times the volume of the corresponding
ball about `t⁻¹`. -/
theorem measureReal_normBall_inv (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (k : ℕ), 1 ≤ k → ∀ t : K.Carrier, t ≠ 0 →
      μ.measure.real
          (normBall T t (T.normalizedAbs t * (T.residueCardinality : ℝ) ^ (-(k : ℤ)))) =
        T.normalizedAbs t ^ 2 * μ.measure.real
          (normBall T t⁻¹ (T.normalizedAbs t⁻¹ * (T.residueCardinality : ℝ) ^ (-(k : ℤ)))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro μ k hk t ht
  set Q : ℝ := (T.residueCardinality : ℝ) ^ (-(k : ℤ))
  set Bf := normBall T t (T.normalizedAbs t * Q) with hBf
  set Bh := normBall T t⁻¹ (T.normalizedAbs t⁻¹ * Q) with hBh
  have hmeas : ∀ (c : K.Carrier) (δ : ℝ), MeasurableSet (normBall T c δ) := fun c δ =>
    (isClosed_le (T.continuous_normalizedAbs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have h := integral_comp_inv T μ (Bh.indicator fun _ => (1 : ℂ))
  have hl : (fun x => Bh.indicator (fun _ => (1 : ℂ)) x⁻¹) = Bf.indicator fun _ => (1 : ℂ) := by
    funext x
    by_cases hx : x ∈ Bf
    · have hx' : x⁻¹ ∈ Bh := (inv_mem_normBall_iff T hk ht x⁻¹).1 (by rwa [inv_inv])
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · have hx' : x⁻¹ ∉ Bh := fun h' => hx (by
        have := (inv_mem_normBall_iff T hk ht x⁻¹).2 h'
        rwa [inv_inv] at this)
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hr : (fun y => ((T.normalizedAbs y : ℂ)⁻¹) ^ 2 * Bh.indicator (fun _ => (1 : ℂ)) y) =
      fun y => (T.normalizedAbs t : ℂ) ^ 2 * Bh.indicator (fun _ => (1 : ℂ)) y := by
    funext y
    by_cases hy : y ∈ Bh
    · obtain ⟨-, habs, -⟩ := mem_normBall_unit T hk (inv_ne_zero ht) hy
      rw [normalizedAbs_inv] at habs
      rw [habs]
      push_cast
      rw [inv_inv]
    · simp [Set.indicator_of_notMem hy]
  rw [hl, hr, integral_const_mul, integral_indicator_const _ (hmeas _ _),
    integral_indicator_const _ (hmeas _ _), Complex.real_smul, Complex.real_smul, mul_one,
    mul_one] at h
  exact_mod_cast h

end BallMeasure

section Zeta

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}

theorem zeta_const_mul (T : K.TopologicalData) :
    letI := T.topology
    letI := borel K.Carrier
    ∀ (μ : Measure K.Carrier) (C : ℂ) (G : K.Carrier → ℂ) (χ : Quasicharacter K.Carrier) (s : ℂ),
      LocalFactor.PadicAbelian.zeta T μ (fun x => C * G x) χ s =
        C * LocalFactor.PadicAbelian.zeta T μ G χ s := by
  let := T.topology
  let := borel K.Carrier
  intro μ C G χ s
  unfold LocalFactor.PadicAbelian.zeta
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold LocalFactor.PadicAbelian.zetaIntegrand
  split_ifs <;> ring

end Zeta

/-- The algebra closing the comparison of the two functional equations. -/
theorem strip_algebra {γE u v c ηt ε e X T mh P r Z₁ Z₂ : ℂ}
    (hK : r / 2 * T ^ 2 * mh * X⁻¹ * P ≠ 0) (hεε : ε * ε = 1) (he : ηt * ε = e)
    (hA₁ : u * Z₁ = T ^ 2 * mh * X⁻¹ * P) (hA₂ : v * Z₂ = T ^ 2 * mh * X⁻¹ * ε * P)
    (hE : c * ηt * T * (r / 2 * (u * (mh * (X⁻¹ * (T * P))) +
      v * (mh * (X⁻¹ * ε * (T * P))))) = γE * (r / 2 * (Z₁ + Z₂))) :
    γE * (v + ε * u) = c * e * u * v * (v + ε * u) := by
  apply mul_left_cancel₀ hK
  linear_combination (-(γE * (r / 2) * v)) * hA₁ + (-(γE * (r / 2) * u)) * hA₂ +
    (-(u * v)) * hE + (-(r / 2 * T ^ 2 * mh * X⁻¹ * P * c * u * v * ηt * u)) * hεε +
    (r / 2 * T ^ 2 * mh * X⁻¹ * P * c * u * v * (v + ε * u)) * he

section Extension

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

/-- Comparison of the functional equations on `E` and on `F` for the test function
`f̂ ∘ N`, where `f` is the indicator of a small ball about `t`. -/
theorem strip_relation (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    letI : BorelSpace E.Carrier := ⟨rfl⟩
    ∀ [IsModuleTopology F.Carrier E.Carrier] (ψ : UnitaryAdditiveCharacter F.Carrier)
      (dx : AdditiveHaarMeasure F.Carrier) (dz : AdditiveHaarMeasure E.Carrier)
      (η : Quasicharacter F.Carrier),
      IsSelfDual ψ dx → IsSelfDual (TF.traceCharacter TE ψ) dz → IsNormSign E.Carrier η →
      ∃ c : ℂ, ∀ ξ : Quasicharacter F.Carrier, (∀ a, ‖(ξ a : ℂ)‖ = 1) →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → ∀ t : F.Carrier, t ≠ 0 →
          TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz s *
              (TateRecovery.tateGamma TF (ξ * η) ψ dx s +
                LocalFactor.PadicAbelian.characterExtension TF η (-t) *
                  TateRecovery.tateGamma TF ξ ψ dx s) =
            c * LocalFactor.PadicAbelian.characterExtension TF η (-1) *
              TateRecovery.tateGamma TF ξ ψ dx s * TateRecovery.tateGamma TF (ξ * η) ψ dx s *
              (TateRecovery.tateGamma TF (ξ * η) ψ dx s +
                LocalFactor.PadicAbelian.characterExtension TF η (-t) *
                  TateRecovery.tateGamma TF ξ ψ dx s) := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F.Carrier
  have := LocalFieldTopology.t2Space E.Carrier
  intro _ ψ dx dz η hselfF hselfE hη
  obtain ⟨c, hc⟩ := fourier_comp_norm TF TE η ψ dx dz hη hselfF
  obtain ⟨r, hr, hint⟩ := integral_comp_norm TF TE η dx dz hη
  refine ⟨c, fun ξ hξ s hs0 hs1 t ht => ?_⟩
  classical
  have h2 := hη.2.1
  have hηu : ∀ a, ‖(η a : ℂ)‖ = 1 := fun a => by
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (h2 a)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hξη : ∀ a, ‖((ξ * η) a : ℂ)‖ = 1 := fun a => by
    rw [show (ξ * η) a = ξ a * η a from rfl, Units.val_mul, norm_mul, hξ, hηu, one_mul]
  have hξN : ∀ a, ‖((ξ.comp (localNorm TF TE)) a : ℂ)‖ = 1 := fun a => hξ _
  obtain ⟨-, -, -, hFξ⟩ := TateRecovery.tateStrip F TF ξ ψ dx s hξ hselfF hs0 hs1
  obtain ⟨-, -, -, hFξη⟩ := TateRecovery.tateStrip F TF (ξ * η) ψ dx s hξη hselfF hs0 hs1
  obtain ⟨-, -, -, hFE⟩ := TateRecovery.tateStrip E TE (ξ.comp (localNorm TF TE))
    (TF.traceCharacter TE ψ) dz s hξN hselfE hs0 hs1
  set k : ℕ := max 1 (max (TF.multiplicativeConductor η) (max (TF.multiplicativeConductor ξ)
    (max (TF.multiplicativeConductor (ξ * η)) (max (TF.multiplicativeConductor ξ⁻¹)
      (TF.multiplicativeConductor (ξ * η)⁻¹))))) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkη : TF.multiplicativeConductor η ≤ k :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hkξ : TF.multiplicativeConductor ξ ≤ k :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hkξη : TF.multiplicativeConductor (ξ * η) ≤ k :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hkξi : TF.multiplicativeConductor ξ⁻¹ ≤ k :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hkξηi : TF.multiplicativeConductor (ξ * η)⁻¹ ≤ k :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  set Q : ℝ := (TF.residueCardinality : ℝ) ^ (-(k : ℤ)) with hQ
  have hq : (1 : ℝ) < TF.residueCardinality := by exact_mod_cast TF.residueCardinality_gt_one
  have hQpos : 0 < Q := zpow_pos (by linarith) _
  have htpos := TF.normalizedAbs_pos ht
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
  have htipos := TF.normalizedAbs_pos hti
  -- the test functions
  let fSB : SchwartzBruhat F.Carrier :=
    ⟨(normBall TF t (TF.normalizedAbs t * Q)).indicator 1,
      normBall_indicator_mem TF t (mul_pos htpos hQpos)⟩
  let hSB : SchwartzBruhat F.Carrier :=
    ⟨(normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q)).indicator 1,
      normBall_indicator_mem TF (-t⁻¹) (mul_pos htipos hQpos)⟩
  obtain ⟨gSB, hg⟩ := (scalarFourierClosure F.Carrier ψ dx hselfF).2 fSB
  let ΦSB : SchwartzBruhat E.Carrier :=
    ⟨fun z => gSB (Algebra.norm F.Carrier z), comp_norm_mem TF TE gSB gSB.2⟩
  -- abbreviations
  set u := TateRecovery.tateGamma TF ξ ψ dx s with hu
  set v := TateRecovery.tateGamma TF (ξ * η) ψ dx s with hv
  set γE := TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz s
    with hγE
  set X := LocalFactor.PadicAbelian.characterExtension TF ξ (-t) with hX
  set ε := LocalFactor.PadicAbelian.characterExtension TF η (-t) with hε
  set ηt := LocalFactor.PadicAbelian.characterExtension TF η t with hηt
  set e := LocalFactor.PadicAbelian.characterExtension TF η (-1) with he
  set mh := dx.measure.real (normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q)) with hmh
  set Tt : ℂ := (TF.normalizedAbs t : ℂ) with hTt
  set P := Complex.exp ((1 - s - 1) * (Real.log (TF.normalizedAbs t) : ℂ)) with hP
  have hεε : ε * ε = 1 := characterExtension_sign_mul_self TF η h2 (neg_ne_zero.2 ht)
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right hεε
  have hhe : ηt * ε = e := by
    rw [hε, show -t = -1 * t by ring, characterExtension_mul TF η (-1) t, ← mul_assoc,
      mul_comm ηt, mul_assoc, characterExtension_sign_mul_self TF η h2 ht, mul_one]
  have hX0 : X ≠ 0 := characterExtension_ne_zero TF ξ (neg_ne_zero.2 ht)
  have hPT : Complex.exp ((s - 1) * (Real.log (TF.normalizedAbs t⁻¹) : ℂ)) = Tt * P := by
    rw [normalizedAbs_inv, Real.log_inv, Complex.ofReal_neg]
    have : Tt = Complex.exp (Real.log (TF.normalizedAbs t)) := by
      rw [← Complex.ofReal_exp, Real.exp_log htpos]
    rw [this, hP, ← Complex.exp_add]
    congr 1
    ring
  -- the values of the zeta integrals of `h`
  have hinvt : -t⁻¹ = (-t)⁻¹ := (inv_neg).symm
  have hXi : LocalFactor.PadicAbelian.characterExtension TF ξ (-t⁻¹) = X⁻¹ := by
    rw [hinvt, characterExtension_inv_arg]
  have hXηi : LocalFactor.PadicAbelian.characterExtension TF (ξ * η) (-t⁻¹) = X⁻¹ * ε := by
    rw [hinvt, characterExtension_inv_arg, characterExtension_mul_char, mul_inv, hεinv]
  have hZh1 : LocalFactor.PadicAbelian.zeta TF dx.measure hSB ξ s = mh * (X⁻¹ * (Tt * P)) := by
    have h := zeta_normBall TF dx ξ k hk1 hkξ (-t⁻¹) (neg_ne_zero.2 hti) s
    rw [normalizedAbs_neg] at h
    rw [show (hSB : F.Carrier → ℂ) =
      (normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q)).indicator 1 from rfl, h, hPT, hXi]
  have hZh2 : LocalFactor.PadicAbelian.zeta TF dx.measure hSB (ξ * η) s =
      mh * (X⁻¹ * ε * (Tt * P)) := by
    have h := zeta_normBall TF dx (ξ * η) k hk1 hkξη (-t⁻¹) (neg_ne_zero.2 hti) s
    rw [normalizedAbs_neg] at h
    rw [show (hSB : F.Carrier → ℂ) =
      (normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q)).indicator 1 from rfl, h, hPT, hXηi]
  -- the Fourier transform of `g = f̂` is `f (-·)`, the indicator of the ball about `-t`
  have hgg : (fourierTransform ψ dx gSB : F.Carrier → ℂ) =
      (normBall TF (-t) (TF.normalizedAbs (-t) * Q)).indicator 1 := by
    funext x
    have hgfun : (gSB : F.Carrier → ℂ) = fourierTransform ψ dx fSB := funext hg
    show fourierIntegral ψ dx gSB x = _
    rw [hgfun, (hselfF fSB).2 x]
    show (normBall TF t (TF.normalizedAbs t * Q)).indicator 1 (-x) = _
    rw [normalizedAbs_neg]
    by_cases hx : x ∈ normBall TF (-t) (TF.normalizedAbs t * Q)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((neg_mem_normBall_iff TF _ _ _).2 hx)]
      rfl
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h => hx ((neg_mem_normBall_iff TF _ _ _).1 h))]
  have hmeasB : dx.measure.real (normBall TF (-t) (TF.normalizedAbs (-t) * Q)) =
      TF.normalizedAbs t ^ 2 * mh := by
    rw [measureReal_normBall_inv TF dx k hk1 (-t) (neg_ne_zero.2 ht), ← hinvt, normalizedAbs_neg,
      normalizedAbs_neg]
  have hZf1 : LocalFactor.PadicAbelian.zeta TF dx.measure (fourierTransform ψ dx gSB) ξ⁻¹ (1 - s) =
      Tt ^ 2 * mh * X⁻¹ * P := by
    rw [hgg, zeta_normBall TF dx ξ⁻¹ k hk1 hkξi (-t) (neg_ne_zero.2 ht) (1 - s), hmeasB,
      characterExtension_inv_char, normalizedAbs_neg]
    push_cast
    ring
  have hZf2 : LocalFactor.PadicAbelian.zeta TF dx.measure (fourierTransform ψ dx gSB) (ξ * η)⁻¹
      (1 - s) = Tt ^ 2 * mh * X⁻¹ * ε * P := by
    rw [hgg, zeta_normBall TF dx (ξ * η)⁻¹ k hk1 hkξηi (-t) (neg_ne_zero.2 ht) (1 - s), hmeasB,
      characterExtension_inv_char, characterExtension_mul_char, normalizedAbs_neg, mul_inv,
      ← hε, hεinv]
    push_cast
    ring
  have hA₁ : u * LocalFactor.PadicAbelian.zeta TF dx.measure gSB ξ s = Tt ^ 2 * mh * X⁻¹ * P :=
    (hFξ gSB).2.2.symm.trans hZf1
  have hA₂ : v * LocalFactor.PadicAbelian.zeta TF dx.measure gSB (ξ * η) s =
      Tt ^ 2 * mh * X⁻¹ * ε * P :=
    (hFξη gSB).2.2.symm.trans hZf2
  -- the functional equation on `E` for `Φ = g ∘ N`
  have hFΦ : (fourierTransform (TF.traceCharacter TE ψ) dz ΦSB : E.Carrier → ℂ) =
      fun w => (c * ηt * Tt) * fourierTransform ψ dx hSB (Algebra.norm F.Carrier w) := by
    funext w
    have hfun : (ΦSB : E.Carrier → ℂ) = fun z => fourierIntegral ψ dx
        ((normBall TF t (TF.normalizedAbs t * Q)).indicator 1) (Algebra.norm F.Carrier z) :=
      funext fun z => hg _
    show fourierIntegral (TF.traceCharacter TE ψ) dz ΦSB w = _
    rw [hfun]
    exact hc k hk1 hkη t ht w
  have hinvN : (ξ.comp (localNorm TF TE))⁻¹ = ξ⁻¹.comp (localNorm TF TE) := rfl
  have hinv : ξ⁻¹ * η = (ξ * η)⁻¹ := by
    ext a
    have hηa : (η a)⁻¹ = η a := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h2 a)
    rw [show (ξ⁻¹ * η) a = (ξ a)⁻¹ * η a from rfl, show (ξ * η)⁻¹ a = (ξ a * η a)⁻¹ from rfl,
      mul_inv, hηa]
  obtain ⟨-, -, hfe⟩ := hFE ΦSB
  rw [hFΦ, zeta_const_mul TE dz.measure (c * ηt * Tt)
      (fun w => fourierTransform ψ dx hSB (Algebra.norm F.Carrier w)) _ (1 - s), hinvN,
    zeta_comp_norm TF TE η dx dz r hint (fourierTransform ψ dx hSB) ξ⁻¹ (1 - s) (hFξ hSB).2.1,
    hinv, (hFξ hSB).2.2, (hFξη hSB).2.2, hZh1, hZh2,
    show (ΦSB : E.Carrier → ℂ) = fun z => gSB (Algebra.norm F.Carrier z) from rfl,
    zeta_comp_norm TF TE η dx dz r hint gSB ξ s (hFξ gSB).1] at hfe
  -- nonvanishing of the common factor
  have hmhpos : 0 < mh := by
    have hopen := IsClopen.isOpen (isClopen_normBall TF (-t⁻¹) (mul_pos htipos hQpos))
    have hne : (normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q)).Nonempty := ⟨-t⁻¹, by
      show TF.normalizedAbs (-t⁻¹ - -t⁻¹) ≤ _
      rw [sub_self, TF.normalizedAbs_zero]
      exact (mul_pos htipos hQpos).le⟩
    exact ENNReal.toReal_pos (hopen.measure_pos dx.measure hne).ne'
      (isCompact_normBall TF _ _).measure_lt_top.ne
  have hK : (r : ℂ) / 2 * Tt ^ 2 * (mh : ℂ) * X⁻¹ * P ≠ 0 := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hT0 : Tt ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
    have hm0 : (mh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hmhpos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hr0 two_ne_zero)
      (pow_ne_zero 2 hT0)) hm0) (inv_ne_zero hX0)) (Complex.exp_ne_zero _)
  exact strip_algebra hK hεε hhe hA₁ hA₂ hfe

end Extension

end Langlands.Endoscopy.SU21.NormInduction

import Langlands.Covering.KazhdanPatterson.KPAdelicRealAngleChart
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPRealFlatNormalization
import Langlands.Covering.KazhdanPatterson.KPRealSimpleBorelCovariance
import Langlands.Global.RankinSelberg.RealIwasawa

/-! # Normalization of the real simple-reflection integral at any argument -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear.PositiveSpherical
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealBlockRotation Langlands.Global.HeckeFunctionalEquation
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open RankinSelbergGlobal.RealIwasawa
open scoped Classical

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {i j : Fin (m + 1)} {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)

local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)

private def expDiagonal (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝˣ :=
  Units.mk0 (Real.exp (y i)) (Real.exp_pos _).ne'

private theorem torus_eq_diagonalUnits (y : Fin (m + 1) → ℝ) :
    torus y = Iwasawa.diagonalUnits (expDiagonal y) := Units.ext rfl

/-- The positive quarter turn is the adjacent permutation with a sign at its second column. -/
theorem blockRotation_quarterTurn (hij : j.val = i.val + 1) :
    blockRotation (m + 1) i (Real.pi / 2) =
      permutation (m + 1) ℝ (Equiv.swap i j) *
        Iwasawa.diagonalUnits (fun a => if a = j then -1 else 1) := by
  have hij' : i ≠ j := by omega
  apply Units.ext
  ext a b
  rw [blockRotation_apply (show i.val + 1 < (m + 1) from hij ▸ j.isLt),
    Real.sin_pi_div_two, Real.cos_pi_div_two, permutation_mul_entry]
  change _ = (Matrix.diagonal (fun a => ((if a = j then -1 else 1 : ℝˣ) : ℝ)))
    ((Equiv.swap i j)⁻¹ a) b
  simp only [← hij, ← Fin.ext_iff,
    show (Equiv.swap i j)⁻¹ = Equiv.swap i j from Equiv.symm_swap i j]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b j with rfl | hbj
    · simp [Equiv.swap_apply_left, hij']
    · simp [Equiv.swap_apply_left, hij', hbj, Ne.symm hbj, eq_comm]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [Equiv.swap_apply_right, hij']
      · by_cases hab : a = b <;> simp [Equiv.swap_apply_right, hai, hbi, Ne.symm hbi, hab]
    · by_cases hab : a = b
      · subst b
        simp [Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj, hab]

/-- The negative quarter turn is the adjacent permutation with a sign at its first column. -/
theorem blockRotation_neg_quarterTurn (hij : j.val = i.val + 1) :
    blockRotation (m + 1) i (-(Real.pi / 2)) =
      permutation (m + 1) ℝ (Equiv.swap i j) *
        Iwasawa.diagonalUnits (fun a => if a = i then -1 else 1) := by
  let s := Equiv.swap i j
  let d : Fin (m + 1) → ℝˣ := fun a => if a = j then -1 else 1
  have hsinv : s⁻¹ = s := Equiv.symm_swap i j
  have hd : d⁻¹ = d := by
    funext a
    by_cases h : a = j <;> simp [d, h]
  have hs : (fun a => if s⁻¹ a = i then (-1 : ℝˣ) else 1) = d := by
    funext a
    have hsj : s j = i := Equiv.swap_apply_right i j
    rw [hsinv]
    simp only [d, ← hsj, s.injective.eq_iff]
  rw [blockRotation_neg, blockRotation_quarterTurn hij]
  change (permutation (m + 1) ℝ s * Iwasawa.diagonalUnits d)⁻¹ =
    permutation (m + 1) ℝ s * Iwasawa.diagonalUnits (fun a => if a = i then -1 else 1)
  rw [mul_inv_rev, ← map_inv, hd, permutation_inv, hsinv, permutation_mul_diagonalUnits, hs]

private theorem monomial_conj_torus (s : Equiv.Perm (Fin (m + 1))) (d : Fin (m + 1) → ℝˣ)
    (y : Fin (m + 1) → ℝ) :
    (permutation (m + 1) ℝ s * Iwasawa.diagonalUnits d) * torus y *
        (permutation (m + 1) ℝ s * Iwasawa.diagonalUnits d)⁻¹ = torus (y ∘ s.symm) := by
  let w := permutation (m + 1) ℝ s
  let a := Iwasawa.diagonalUnits d
  have hcomm : Commute a (torus y) := by
    rw [torus_eq_diagonalUnits]
    exact (Commute.all d (expDiagonal y)).map Iwasawa.diagonalUnits
  calc
    _ = w * (a * torus y * a⁻¹) * w⁻¹ := by change (w * a) * _ * (w * a)⁻¹ = _; group
    _ = w * torus y * w⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
    _ = _ := by
      simp only [w, torus_eq_diagonalUnits]
      rw [permutation_mul_diagonalUnits, mul_assoc, mul_inv_cancel, mul_one]
      rfl

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem realPlace_torus_mem_powerCenter (P : ArchimedeanPlaceModel K ℝ) (y : Fin (m + 1) → ℝ)
    {b : E} (hb : p b = P.inclusion (m + 1) (torus y)) : b ∈ M := by
  let z : Fin (m + 1) → ℝ := fun i => y i / n
  have hpow (i : Fin (m + 1)) : expDiagonal z i ^ n = expDiagonal y i := by
    apply Units.ext
    change (Real.exp (z i)) ^ n = Real.exp (y i)
    rw [← Real.exp_nat_mul, show (n : ℝ) * z i = y i from
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  change p b ∈ kpPowerCenterImage K (m + 1) n c
  rw [hb, torus_eq_diagonalUnits, P.inclusion_diagonalUnits]
  have hcoord : (fun i => P.unitIdele.toMonoidHom (expDiagonal y i)) =
      (fun i => P.unitIdele.toMonoidHom (expDiagonal z i)) ^ n := by
    funext i
    change _ = (P.unitIdele.toMonoidHom (expDiagonal z i)) ^ n
    rw [← map_pow, hpow]
  rw [hcoord]
  exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _

/-- The lift of the real simple upper transvection by insertion and the canonical
adelic upper unitriangular splitting. -/
def kpRealPlaceSimpleRootLift (hA : ∀ a : A, a ^ n = 1) (hij : i.val + 1 = j.val) (t : ℝ) : E :=
  (borelUnipotentSplitting (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA) (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_surjective D)).val
      ((Pᵥ).upperUnipotentInclusion (kpRealSimpleRoot hij t))

/-- The real-place simple-reflection integral of an adelic flat family admits a
holomorphic local normalization at every evaluation point. -/
def KPRealPlaceSimpleNormalizationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  ∀ (hij : j.val = i.val + 1), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
    ∀ (d : Fin (m + 1) → ℝˣ) (w g : E),
      p w = (Pᵥ).inclusion (m + 1) (permutation (m + 1) ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits d) →
      let u : V → ℂ := fun ν => (dᵥ).exponent / (n : ℂ) + (ν i - ν j)
      ∃ N : V → ℂ,
        DifferentiableOn ℂ N {ν | -1 < (n : ℝ) * (u ν).re} ∧
        ∀ ν : V, 0 < (u ν).re →
          (dᵥ).lFactor.denominator (1 + n * (ν i - ν j)) * N ν =
            (dᵥ).lFactor.denominator (n * (ν i - ν j)) *
              ∫ t : ℝ, flatBorelFamily p f ν (w * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g)

set_option maxHeartbeats 1500000 in
theorem kpRealPlaceSimpleNormalization :
    KPRealPlaceSimpleNormalizationStatement D c hv χ U ω (i := i) (j := j) := by
  intro hζ hp hA hij hχ f hf hind d w g hw
  let P := (Pᵥ)
  let S := Equiv.swap i j
  let W := P.coveredFactor p
  let q := P.coveredFactorProjection p
  let ι := W.subtype
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let hn := Nat.pos_of_neZero n
  let hq := P.coveredFactorProjection_surjective p hsurj
  let hcW := P.coveredFactorProjection_ker_le_center p hc
  let hkW := P.coveredFactorProjection_ker_pow p hk
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L := borelUnipotentSplitting hc hk hn hsurj
  let l := (glUpperUnipotentSplitting n hnR q hq hcW hkW).default
  let X := kpRealSimpleRoot hij.symm
  let F := flatBorelFamily p f
  have hl := kpArchimedeanPlaceUpperLift P p n hn hsurj hc hk
  change ι.comp l.val = L.val.comp P.upperUnipotentInclusion at hl
  have hl_apply (a : upperUnipotent (m + 1) ℝ) : ι (l.val a) = L.val (P.upperUnipotentInclusion a) :=
    DFunLike.congr_fun hl a
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hc hk hsurj
  obtain ⟨k, x, a, hkcont, hk₀, hkadd, hkproj, _, _, hxproj, hx, _, ha₀, haadd, haproj, hchart⟩ :=
    kpAdelicRealAngleChart P U hp hij
  have hx_eq (t : ℝ) : x t = ι (l.val (X t)) := by
    rw [hl_apply]
    obtain ⟨b, e, h, z, hz⟩ := hx t
    rw [hz, ← hL h z]
    congr 1
    apply Subtype.ext
    change blockUnipotent h (Multiplicative.toAdd z) = P.inclusion (m + 1) (X t).val
    rw [← U.isUnipotentLift h]
    change p (U.lift h z) = P.inclusion (m + 1) (X t).val
    rw [← hz, hxproj]
    exact congrArg (P.inclusion (m + 1)) (Units.ext rfl)
  let d₀ : Fin (m + 1) → ℝˣ := fun a => if a = j then -1 else 1
  let w₀ : W := ⟨k (Real.pi / 2), ⟨_, (hkproj (Real.pi / 2)).symm⟩⟩
  have hw₀ : q w₀ = permutation (m + 1) ℝ S * Iwasawa.diagonalUnits d₀ := by
    change P.component (p (k (Real.pi / 2))) = _
    rw [hkproj, P.component_inclusion, blockRotation_quarterTurn hij]
  have hW (z : W) : p (ι z) = P.inclusion (m + 1) (q z) :=
    (P.inclusion_coveredFactorProjection p z).symm
  have hroot (t : ℝ) : ι (l.val (X t)) = kpRealPlaceSimpleRootLift D hv hA hij.symm t :=
    hl_apply _
  have hcompactArgument (g' : E) :
      ∃ H : V → ℂ,
        DifferentiableOn ℂ H {ν | -1 < (n : ℝ) * ((dᵥ).exponent / n + (ν i - ν j)).re} ∧
        ∀ ν : V, 0 < ((dᵥ).exponent / n + (ν i - ν j)).re →
          (dᵥ).lFactor.denominator (1 + n * (ν i - ν j)) * H ν =
            (dᵥ).lFactor.denominator (n * (ν i - ν j)) *
              ∫ t : ℝ, F ν (ι w₀ * ι (l.val (X t)) * g') := by
    let gReal := P.component (p g')
    let y := alpha gReal
    let bdiag := Iwasawa.diagonalUnits (expDiagonal y)
    let z := npart gReal
    let u : upperUnipotent (m + 1) ℝ := ⟨bdiag⁻¹ * z.val * bdiag, by
      simpa only [map_inv, inv_inv, bdiag] using
        diagonalUnits_conj_mem_upperUnipotent (expDiagonal y)⁻¹ z.property⟩
    obtain ⟨b, hb⟩ := hq bdiag
    let g₀ := (ι (b * l.val u))⁻¹ * g'
    have hg₀ : P.component (p g₀) ∈ unitaryCompact ℝ (m + 1) := by
      have hIwa : bdiag * u.val * (kpart gReal).val = gReal := by
        calc
          _ = z.val * torus y * (kpart gReal).val := by
            rw [torus_eq_diagonalUnits]
            change bdiag * (bdiag⁻¹ * z.val * bdiag) * (kpart gReal).val =
              z.val * bdiag * (kpart gReal).val
            group
          _ = _ := npart_mul_torus_mul_kpart gReal
      change (P.component.comp p) ((ι (b * l.val u))⁻¹ * g') ∈ _
      rw [map_mul, map_inv, show (P.component.comp p) (ι (b * l.val u)) =
        q (b * l.val u) from rfl, map_mul, hb, l.property]
      change (bdiag * u.val)⁻¹ * gReal ∈ _
      rw [← hIwa, inv_mul_cancel_left]
      exact (kpart gReal).property
    have hb' : ι (w₀ * b * w₀⁻¹) ∈ M := by
      apply realPlace_torus_mem_powerCenter D c P (y ∘ S.symm)
      rw [hW]
      apply congrArg (P.inclusion (m + 1))
      simp only [map_mul, map_inv, hw₀, show q b = bdiag from hb]
      rw [show bdiag = torus y from (torus_eq_diagonalUnits y).symm, monomial_conj_torus]
    let b' : M := ⟨ι (w₀ * b * w₀⁻¹), hb'⟩
    let B (ν : V) := (kpEisensteinTwist D c ν ω b' : ℂ) *
      (borelHalfModulus p ⟨b', kpPowerCenterPreimage_le_borelPreimage D c b'.property⟩ : ℂ)
    let J : ℂ := ((|(expDiagonal y i : ℝ)⁻¹ * (expDiagonal y j : ℝ)|⁻¹ : ℝ) : ℂ)
    have hB : Differentiable ℂ B := by
      simp only [B, kpEisensteinTwist_apply]
      exact ((differentiable_borelHeightCharacter _).const_mul _).mul_const _
    have hcov (ν : V) :
        (∫ t : ℝ, F ν (ι w₀ * ι (l.val (X t)) * g')) =
          B ν * J * ∫ t : ℝ, F ν (ι w₀ * ι (l.val (X t)) * g₀) := by
      have hU (a : upperUnipotent (m + 1) ℝ) (g'' : E) : F ν (ι (l.val a) * g'') = F ν g'' := by
        rw [hl_apply]
        exact invariant_borelLift_of_block U L.val hL (F ν) (hind ν).2 _ _
      have hh := kpRealSimpleBorelCovariance hnR hq hcW hkW hij.symm ι
        d₀ (expDiagonal y) w₀ b hw₀ hb (F ν) hU (B ν) (fun g'' => (hind ν).1 b' g'') u g₀
      change (∫ t : ℝ, F ν (ι (w₀ * l.val (X t)) * (ι (b * l.val u) * g₀))) =
        B ν * J * ∫ t : ℝ, F ν (ι (w₀ * l.val (X t)) * g₀) at hh
      rw [show ι (b * l.val u) * g₀ = g' by dsimp only [g₀]; group] at hh
      simpa only [map_mul] using hh
    obtain ⟨N, hN, hNval⟩ := kpRealFlatNormalization D c hv χ U i j ω
      hζ hA hij hχ k x a hkcont hk₀ hkadd hkproj ha₀ haadd haproj hchart hx f hf hind g₀ hg₀
    refine ⟨fun ν => (B ν * J) * N ν, (hB.mul_const J).differentiableOn.mul hN, ?_⟩
    intro ν hν
    calc
      _ = (B ν * J) * ((dᵥ).lFactor.denominator (1 + n * (ν i - ν j)) * N ν) := by ring
      _ = _ := by
        rw [hNval ν hν, hcov ν]
        simp only [hx_eq, F, show k (Real.pi / 2) = ι w₀ from rfl]
        ring
  let w' : W := ⟨w, ⟨_, hw.symm⟩⟩
  let b := w₀⁻¹ * w'
  let e := d₀⁻¹ * d
  have hb : q b = Iwasawa.diagonalUnits e := by
    have hw' : q w' = permutation (m + 1) ℝ S * Iwasawa.diagonalUnits d := by
      change P.component (p w) = _
      rw [hw, P.component_inclusion]
    rw [show b = w₀⁻¹ * w' from rfl, map_mul, map_inv, hw₀, hw', mul_inv_rev,
      ← mul_assoc, mul_assoc (Iwasawa.diagonalUnits d₀)⁻¹, inv_mul_cancel, mul_one]
    rw [show e = d₀⁻¹ * d from rfl, map_mul, map_inv]
  let β := ((e i : ℝ)⁻¹)⁻¹ * (e j : ℝ)⁻¹
  have hscale (t : ℝ) : b * l.val (X t) * b⁻¹ = l.val (X (β * t)) := by
    have hmat : q b * (X t).val * (q b)⁻¹ = (X (β * t)).val := by
      calc
        _ = (Iwasawa.diagonalUnits e⁻¹)⁻¹ * (X t).val * Iwasawa.diagonalUnits e⁻¹ := by
          rw [hb, map_inv, inv_inv]
        _ = _ := by
          change (Iwasawa.diagonalUnits e⁻¹)⁻¹ *
              PositiveSpherical.transvectionUnit i j (ne_of_succ hij.symm) t *
              Iwasawa.diagonalUnits e⁻¹ =
            PositiveSpherical.transvectionUnit i j (ne_of_succ hij.symm) (β * t)
          rw [mul_assoc, transvectionUnit_mul_diagonalUnits, inv_mul_cancel_left]
          simp [β]
    have hmem : q b * (X t).val * (q b)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
      rw [hmat]
      exact (X (β * t)).property
    have h := conj_glUpperUnipotentSplitting hnR hq hcW hkW b (X t) hmem
    change b * l.val (X t) * b⁻¹ = l.val ⟨_, hmem⟩ at h
    rw [show (⟨_, hmem⟩ : upperUnipotent (m + 1) ℝ) = X (β * t) from Subtype.ext hmat] at h
    exact h
  let g' := ι b * g
  have hpoint (t : ℝ) : w * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g =
      ι w₀ * ι (l.val (X (β * t))) * g' := by
    rw [← hroot, ← hscale, map_mul, map_mul, map_inv]
    have heq : w = ι w₀ * ι b := by
      change ι w' = _
      rw [← map_mul, show w₀ * b = w' by dsimp only [b]; group]
    rw [heq]
    dsimp only [g']
    group
  let C : ℂ := (|β⁻¹| : ℝ)
  have hI (ν : V) :
      (∫ t : ℝ, F ν (w * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g)) =
        C * ∫ t : ℝ, F ν (ι w₀ * ι (l.val (X t)) * g') := by
    calc
      _ = ∫ t : ℝ, F ν (ι w₀ * ι (l.val (X (β * t))) * g') :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => congrArg (F ν) (hpoint t))
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun t => F ν (ι w₀ * ι (l.val (X t)) * g')) β,
          Complex.real_smul]
  obtain ⟨H, hH, hHval⟩ := hcompactArgument g'
  refine ⟨fun ν => C * H ν, hH.const_mul C, ?_⟩
  intro ν hν
  calc
    _ = C * ((dᵥ).lFactor.denominator (1 + n * (ν i - ν j)) * H ν) := by ring
    _ = _ := by rw [hHval ν hν, hI ν]; ring

end Langlands.KazhdanPatterson

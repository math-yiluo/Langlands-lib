import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSections
import Langlands.Covering.KazhdanPatterson.KPUnramifiedEulerFactors

/-! # Laurent continuation of the pole-cleared standard genuine intertwiner -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurent_eq_zero_of_eval_on_open)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
  (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "Pz" => (fun z => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z)

/-- The actual twisted root characters in the diagonal unramified coordinates. -/
abbrev kpUnramifiedRootCharacters (z : Fin (s + 1) → ℂˣ) :
    Fin (s + 1) → Fin (s + 1) → Fˣ →* ℂˣ :=
  kpRootPowerCharacter σ H c n hA hσ (Pz z).centralCharacter

/-- The convergence chamber for the `w` integral, using the inequalities
    for the positive roots inverted by `w`. -/
def kpUnramifiedConvergenceChamber (w : Equiv.Perm (Fin (s + 1))) : Set (Fin (s + 1) → ℂˣ) :=
  {z | ∀ ij ∈ permutationInversions (s + 1) w,
    ‖(kpUnramifiedRootCharacters hϖ P H c hA hσ z ij.1 ij.2 ϖ : ℂ)‖ < 1}

private theorem kpUnramifiedRootCharacters_uniformizer (z : Fin (s + 1) → ℂˣ) (i j : Fin (s + 1)) :
    kpUnramifiedRootCharacters hϖ P H c hA hσ z i j ϖ =
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j ϖ * (z i ^ n / z j ^ n) := by
  unfold kpUnramifiedRootCharacters
  rw [kpRootPowerCharacter_unramifiedTwist, MonoidHom.mul_apply,
    Conductor.UnramifiedPrincipalSeries.character_uniformizer]

/-- The convergence chamber is open in the diagonal parameter torus. -/
theorem isOpen_kpUnramifiedConvergenceChamber (w : Equiv.Perm (Fin (s + 1))) :
    IsOpen (kpUnramifiedConvergenceChamber hϖ P H c hA hσ w) := by
  have he : kpUnramifiedConvergenceChamber hϖ P H c hA hσ w =
      ⋂ ij ∈ permutationInversions (s + 1) w,
        {z | ‖(kpUnramifiedRootCharacters hϖ P H c hA hσ z ij.1 ij.2 ϖ : ℂ)‖ < 1} := by
    ext z
    simp [kpUnramifiedConvergenceChamber]
  rw [he]
  refine isOpen_biInter_finset fun ij _ => isOpen_lt ?_ continuous_const
  simp only [kpUnramifiedRootCharacters_uniformizer, Units.val_mul]
  have hz : Continuous (fun z : Fin (s + 1) → ℂˣ => z ij.1 ^ n / z ij.2 ^ n) :=
    ((continuous_apply ij.1).pow n).div' ((continuous_apply ij.2).pow n)
  exact (continuous_const.mul (Units.continuous_val.comp hz)).norm

private theorem exists_small_root_ratios {r n : ℕ} (hn₀ : n ≠ 0)
    (S : Finset (Fin r × Fin r)) (hS : ∀ ij ∈ S, ij.1 < ij.2)
    (v : Fin r → Fin r → ℂˣ) :
    ∃ z : Fin r → ℂˣ, ∀ ij ∈ S,
      ‖((v ij.1 ij.2 * (z ij.1 ^ n / z ij.2 ^ n) : ℂˣ) : ℂ)‖ < 1 := by
  let b := 1 + ∑ ij ∈ S, ‖(v ij.1 ij.2 : ℂ)‖
  have hb : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let t : ℝ := (2 * b)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) hb₀)
  have ht₁ : t ≤ 1 := (inv_le_one₀ (mul_pos (by norm_num) hb₀)).mpr (by linarith)
  let a : ℂˣ := Units.mk0 (t : ℂ) (by exact_mod_cast ht.ne')
  let z (i : Fin r) := a ^ (-(i.val : ℤ))
  refine ⟨z, ?_⟩
  intro ij hij
  have hlt : ij.1 < ij.2 := hS ij hij
  let e : ℤ := ((ij.2.val : ℤ) - ij.1.val) * n
  have he : 1 ≤ e := by
    change 1 ≤ ((ij.2.val : ℤ) - ij.1.val) * (n : ℤ)
    have he₁ : (1 : ℤ) ≤ ij.2.val - (ij.1.val : ℤ) := by omega
    have he₂ : (1 : ℤ) ≤ n := by omega
    simpa only [one_mul] using mul_le_mul he₁ he₂ (by decide : (0 : ℤ) ≤ 1) (by omega)
  have hmonomial : z ij.1 ^ n / z ij.2 ^ n = a ^ e := by
    dsimp [z, e]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, div_eq_mul_inv, ← zpow_sub]
    congr 1
    ring
  have ha : ‖(a : ℂ)‖ = t := by simp [a, abs_of_pos ht]
  have hsmall : ‖((a ^ e : ℂˣ) : ℂ)‖ ≤ t := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ha]
    simpa only [zpow_one] using zpow_le_zpow_right_of_le_one₀ ht ht₁ he
  have hχ : ‖(v ij.1 ij.2 : ℂ)‖ ≤ b :=
    (Finset.single_le_sum (f := fun ij => ‖(v ij.1 ij.2 : ℂ)‖)
      (fun _ _ => norm_nonneg _) hij).trans (by dsimp [b]; linarith)
  rw [hmonomial, Units.val_mul, norm_mul]
  calc
    ‖(v ij.1 ij.2 : ℂ)‖ * ‖((a ^ e : ℂˣ) : ℂ)‖ ≤ b * t :=
      mul_le_mul hχ hsmall (norm_nonneg _) hb₀.le
    _ = 1 / 2 := by
      dsimp [t]
      field_simp [hb₀.ne']
    _ < 1 := by norm_num

/-- One can simultaneously enter all the positive-root convergence half-spaces. -/
theorem kpUnramifiedConvergenceChamber_nonempty (w : Equiv.Perm (Fin (s + 1))) (hn₀ : n ≠ 0) :
    (kpUnramifiedConvergenceChamber hϖ P H c hA hσ w).Nonempty := by
  let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter
  obtain ⟨z, hz⟩ := exists_small_root_ratios hn₀ (permutationInversions (s + 1) w)
    (fun ij hij => ((GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij).1)
    (fun i j => χ i j ϖ)
  refine ⟨z, ?_⟩
  intro ij hij
  rw [kpUnramifiedRootCharacters_uniformizer]
  exact hz ij hij

/-- Operators between the actual unramified twists and their Weyl pullbacks. -/
abbrev KPUnramifiedIntertwinerFamily :=
  ∀ z : Fin (s + 1) → ℂˣ, KPPrincipalSeriesIntertwiner hn (Pz z) ((Pz z).weylTwist hg)

/-- A global regularized family agrees in the convergence chamber with the
    standard integral multiplied by its reciprocal Euler factors. Its scalar values
    on the actual unramified sections are finite Laurent combinations. -/
def IsKPRegularizedIntegralFamily
    (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g))
    (R : KPUnramifiedIntertwinerFamily hϖ hn P hg) : Prop :=
  letI := D.topology
  (∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
    ∃ p : AddMonoidAlgebra ℂ (Fin (s + 1) → ℤ), ∀ z,
      ((Pz z).weylTwist hg).scalarValue hn (R z (P.unramifiedSectionEquiv hϖ hn z f)) x =
        finiteLaurentEvaluation z p) ∧
  ∀ z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w,
    ∃ I : KPPrincipalSeriesIntertwiner hn (Pz z) ((Pz z).weylTwist hg),
      HasKPIntertwiningIntegral hn (Pz z) hg μ I ∧
      R z = kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) • I

/-- Two Laurent continuations agreeing with the same integral are equal if the
    convergence chamber is nonempty and open. -/
theorem IsKPRegularizedIntegralFamily.unique
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {R R' : KPUnramifiedIntertwinerFamily hϖ hn P hg}
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R)
    (hR' : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R')
    (ho : IsOpen (kpUnramifiedConvergenceChamber hϖ P H c hA hσ w))
    (hne : (kpUnramifiedConvergenceChamber hϖ P H c hA hσ w).Nonempty) : R = R' := by
  let : TopologicalSpace σ.Extension := D.topology
  have hch (z : Fin (s + 1) → ℂˣ) (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w) :
      R z = R' z := by
    obtain ⟨I, hI, he⟩ := hR.2 z hz
    obtain ⟨I', hI', he'⟩ := hR'.2 z hz
    rw [he, he', HasKPIntertwiningIntegral.unique hn hI hI']
  funext z
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := (P.unramifiedSectionEquiv hϖ hn z).surjective v
  apply ((Pz z).weylTwist hg).scalarValue_injective hn
  funext x
  obtain ⟨p, hp⟩ := hR.1 f x
  obtain ⟨p', hp'⟩ := hR'.1 f x
  have he := finiteLaurent_eq_zero_of_eval_on_open (p - p') ho hne (by
    intro z' hz'
    rw [map_sub]
    apply sub_eq_zero.mpr
    calc
      _ = ((Pz z').weylTwist hg).scalarValue hn (R z' (P.unramifiedSectionEquiv hϖ hn z' f)) x :=
        (hp z').symm
      _ = ((Pz z').weylTwist hg).scalarValue hn (R' z' (P.unramifiedSectionEquiv hϖ hn z' f)) x :=
        congrArg (fun I : KPPrincipalSeriesIntertwiner hn (Pz z') ((Pz z').weylTwist hg) =>
          ((Pz z').weylTwist hg).scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn z' f)) x)
          (hch z' hz')
      _ = _ := hp' z')
  exact (hp z).trans ((congrArg (finiteLaurentEvaluation z) (sub_eq_zero.mp he)).trans (hp' z).symm)

/-- At fixed cover, cocycle and torus formula, every pole-cleared standard
    integral has an operator-valued continuation on the unramified parameter torus. -/
def KPIntertwiningRationalityAtCover : Prop :=
  ∀ (P : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin (s + 1))) (g : σ.Extension)
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w),
    ∀ (ϖ : Fˣ) (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ),
      letI := D.topology
      let U := kpIntertwiningSubgroup σ D hn g
      letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
      ∀ (μ : Measure U), μ.IsHaarMeasure →
        ∃ R : KPUnramifiedIntertwinerFamily hϖ hn P hg,
          IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R

/-- Kazhdan–Patterson, Proposition I.2.3(b) and the continuation on printed
    p. 66. Multiplying by the product of reciprocal root Euler factors gives the
    global Laurent continuation of the actual standard integral. -/
def KPIntertwiningRationalityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (s n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection (s + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (s + 1) F))
      (ψ : (typeASteinbergProjection (s + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) hσ,
      KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ

end Langlands.KazhdanPatterson

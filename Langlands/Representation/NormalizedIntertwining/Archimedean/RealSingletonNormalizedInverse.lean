import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedValues
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle
import Langlands.Representation.Archimedean.RealBlockMultiplierNormalization

/-! # Inverse of a normalized adjacent exchange of real singleton blocks -/

open scoped Matrix.Norms.Operator

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealSingletonFourier

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean Langlands.Analysis.SeveralComplex BlockShape Set
open RealBlockRotation RealBlockFourierFinite RealBlockMultiplier

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {i j : Fin n} {π : Blocks ℝ (singletons n)}

local notation "sw" => Equiv.swap i j
local notation "PS" => realParameterSystem

private abbrev SwapPresentation (i j : Fin n) (π : Blocks ℝ (singletons n)) :=
  MeromorphicFamily (B := singletons n) (B' := permutedShape (singletons n) (Equiv.swap i j)) π
    (permutedBlocks (B := singletons n) (Equiv.swap i j) π) id
    (permutedParameter (B := singletons n) (Equiv.swap i j))

set_option maxHeartbeats 3200000 in
private theorem swap_swap_eval_of_generic (hij : j.val = i.val + 1) (a : ℝˣ)
    (d : Fin n → RealCharacterData) (hπ : ∀ l, (π l).IsIrreducibleAdmissible)
    (hmem : ∀ l, RealRankOneStandardModule.characterVector (d l) ∈ (π l).space)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (P : SwapPresentation i j π) (Q : SwapPresentation i j (permutedBlocks (B := singletons n) sw π))
    (hP : IsNormalizedPresentation PS a (B := singletons n) sw π P)
    (hQ : IsNormalizedPresentation PS a (B := singletons n) sw (permutedBlocks (B := singletons n) sw π) Q)
    {s : Fin n → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter (B := singletons n) sw s))
    (hs : IsGenericParameter (difference d i j s) (((d i).parity + (d j).parity).val : ℤ))
    (f : inducedKFinite π s) (k : unitaryCompact ℝ n) :
    ((Q.value (permutedParameter (B := singletons n) sw s)).val ((P.value s).val f)).val k.val =
      f.val k.val := by
  let t := permutedParameter (B := singletons n) sw s
  let d' : Fin n → RealCharacterData := d ∘ (sw : Equiv.Perm (Fin n)).symm
  let π' : Blocks ℝ (singletons n) := permutedBlocks (B := singletons n) sw π
  have hπ' : ∀ l, (π' l).IsIrreducibleAdmissible := fun l => hπ ((sw : Equiv.Perm (Fin n)).symm l)
  have hmem' : ∀ l, RealRankOneStandardModule.characterVector (d' l) ∈ (π' l).space :=
    fun l => hmem ((sw : Equiv.Perm (Fin n)).symm l)
  have hχ' : ∀ l (v : (π' l).KFinite) g, v.val g = (realSingletonChar d' l g : ℂ) * v.val 1 :=
    fun l => hχ ((sw : Equiv.Perm (Fin n)).symm l)
  have hdi : d' i = d j := by simp [d']
  have hdj : d' j = d i := by simp [d']
  have hti : t i = s j := by simp [t, permutedParameter]
  have htj : t j = s i := by simp [t, permutedParameter]
  have htgap : t i - t j = -(s i - s j) := by rw [hti, htj, neg_sub]
  have hu : difference d' i j t = -difference d i j s := by
    rw [difference, htgap, hdi, hdj, difference]
    ring
  have hp : (((d' i).parity + (d' j).parity).val : ℤ) =
      (((d i).parity + (d j).parity).val : ℤ) := by
    rw [hdi, hdj, add_comm]
  have hs' : IsGenericParameter (difference d' i j t) (((d' i).parity + (d' j).parity).val : ℤ) := by
    rw [hu, hp]
    exact hs.neg
  let v := (P.value s).val f
  let w := (Q.value t).val v
  let F := orbit i.val f.val k
  let G := orbit i.val w.val k
  have hcoeff (l : ℤ) : coeff l G = coeff l F := by
    have h₁ := normalized_value_orbit_coeff hij a d hπ hmem hχ P hP hPs hs f k l
    have h₂ := normalized_value_orbit_coeff (π := π') hij a d' hπ' hmem' hχ' Q hQ hQs hs' v k l
    change coeff l G = _
    rw [show coeff l G = _ from h₂]
    rw [show coeff l (orbit i.val v.val k) = _ from h₁, hu, hp, htgap, hdi, hdj]
    let c := realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j)
    let c' := realNormalizedCharacterSwapScalar a (d j) (d i) (-(s i - s j))
    let e : ℤ := (((d i).parity + (d j).parity).val : ℤ)
    let m := genericMultiplier (difference d i j s) e l
    let m' := genericMultiplier (-difference d i j s) e l
    change c' * (m' * (c * (m * coeff l F))) = coeff l F
    calc
      _ = (c' * c) * (m * m') * coeff l F := by ac_rfl
      _ = _ := by
        rw [show c' * c = 1 from realNormalizedCharacterSwapScalarInverse a (d i) (d j) (s i - s j),
          show m * m' = 1 from genericMultiplier_mul_neg hs l, one_mul, one_mul]
  have hi : i.val + 1 < n := by omega
  obtain ⟨Df, hf⟩ := exists_trigPoly_of_mem_kFiniteVectors hi f.2.1.1.continuous f.2.2
  obtain ⟨Dg, hg⟩ := exists_trigPoly_of_mem_kFiniteVectors hi w.2.1.1.continuous w.2.2
  have hf' : F ∈ trigPoly (max Df Dg) := trigPoly_mono (le_max_left _ _) (hf k.val k.property)
  have hg' : G ∈ trigPoly (max Df Dg) := trigPoly_mono (le_max_right _ _) (hg k.val k.property)
  have h : G 0 = F 0 := by
    rw [eq_sum_coeff_of_mem_trigPoly hg', eq_sum_coeff_of_mem_trigPoly hf']
    simp_rw [hcoeff]
  simpa only [F, G, w, v, t, orbit, blockRotation_zero, one_mul] using h

private theorem singleton_eq_of_compact {s : Fin n → ℂ} {f g : inducedKFinite π s}
    (d : Fin n → RealCharacterData)
    (hmem : ∀ l, RealRankOneStandardModule.characterVector (d l) ∈ (π l).space)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (h : ∀ k : unitaryCompact ℝ n, f.val k.val = g.val k.val) : f = g := by
  have hK (v : inducedKFinite π s) :
      v.val ∈ kFiniteFunctions (principalSeries ℝ n
        (singletonTwistedCharacter (realSingletonChar d) s)) (unitaryCompact ℝ n) := by
    rw [← inducedKFinite_singletons_eq_principalSeries (realSingletonChar d) hχ hmem]
    exact v.property
  exact Subtype.ext (PrincipalSeries.eq_of_eqOn_unitaryCompact_of_mem_principalSeries
    (hK f).1 (hK g).1 fun k hk => h ⟨k, hk⟩)

private theorem normalizedValue_identity_apply {v : Equiv.Perm (Fin n)} (hv : v = 1) (a : ℝˣ)
    (R : MeromorphicFamily π (permutedBlocks v π) id (permutedParameter v))
    (hR : IsNormalizedPresentation PS a v π R)
    {s : Fin n → ℂ} (hRs : R.IsRegularAt s) (f : inducedKFinite π s) :
    ((R.value s).val f).val = f.val := by
  subst v
  have hval : IsNormalizedValue PS a 1 π s (R.value s) := ⟨R, hR, hRs, rfl⟩
  rw [normalizedValue_one PS a hval]
  rfl

private theorem generic_of_nonreal {u : ℂ} (hu : u.im ≠ 0) (ε : ℤ) : IsGenericParameter u ε := by
  constructor <;> intro l hl <;> apply hu <;> rw [hl] <;> simp

private theorem openDense_nonzero {g : (Fin n → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hne : ∃ t, g t ≠ 0) :
    IsOpen {t | g t ≠ 0} ∧ Dense {t | g t ≠ 0} :=
  ⟨isOpen_ne_fun hg.continuous continuous_const, dense_ne_zero_of_differentiable hg hne⟩

private theorem openDense_inter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U ∧ Dense U) (hV : IsOpen V ∧ Dense V) : IsOpen (U ∩ V) ∧ Dense (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.inter_of_isOpen_left hV.2 hU.1⟩

/-- Two normalized adjacent exchanges of irreducible admissible real singleton
blocks compose to the identity after clearing denominators. -/
def RealSingletonNormalizedInverseStatement : Prop :=
  ∀ (a : ℝˣ) (n : ℕ) (π : Blocks ℝ (singletons n)),
    (∀ l, (π l).IsIrreducibleAdmissible) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      NormalizedCocycleAt (B := singletons n) PS a (Equiv.swap i j) (Equiv.swap i j) π

set_option maxHeartbeats 4000000 in
theorem realSingletonNormalizedInverse : RealSingletonNormalizedInverseStatement := by
  intro a n π hπ i j hij P Q R hP hQ hR
  choose d hmem hχ using fun l => exists_realCharacterData_of_block (π l) (hπ l)
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let φ := permutedParameter (B := singletons n) σ
  have hφ : Differentiable ℂ φ := differentiable_pi.2 fun l => differentiable_apply (σ.symm l)
  have hφs : Function.Surjective φ := fun t =>
    ⟨fun l => t (σ l), funext fun l => congrArg t (σ.apply_symm_apply l)⟩
  have hQopen : IsOpen {t | Q.den (φ t) ≠ 0} ∧ Dense {t | Q.den (φ t) ≠ 0} := by
    obtain ⟨t, ht⟩ := Q.den_ne_zero
    obtain ⟨u, rfl⟩ := hφs t
    exact openDense_nonzero (Q.den_differentiable.comp hφ) ⟨u, ht⟩
  have hD := openDense_inter (openDense_inter
    (openDense_nonzero P.den_differentiable P.den_ne_zero) hQopen)
    (openDense_nonzero R.den_differentiable R.den_ne_zero)
  let V : Set (Fin n → ℂ) := {t | (difference d i j t).im ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun
    (Complex.continuous_im.comp
      ((((continuous_apply i).sub (continuous_apply j)).add continuous_const).sub continuous_const))
    continuous_const
  have hVne : V.Nonempty := by
    let t (l : Fin n) : ℂ := (if l = i then Complex.I else 0) - (d l).exponent
    have hji : j ≠ i := by intro h; subst j; omega
    have ht : difference d i j t = Complex.I := by
      simp [difference, t, hji]
      ring
    refine ⟨t, ?_⟩
    change (difference d i j t).im ≠ 0
    rw [ht, Complex.I_im]
    exact one_ne_zero
  have hopen := hV.inter hD.1
  obtain ⟨s₀, hs₀⟩ := hD.2.inter_open_nonempty _ hV hVne
  let hadm := fun l => (hπ (σ.symm l)).2
  let T := P.compPermuted Q hadm hs₀.2.1.1 hs₀.2.1.2
  have he : ∀ t, R.den t • T.num t = T.den t • R.num t := by
    refine T.weighted_num_eq_of_nonempty_open R R.den_differentiable T.den_differentiable
      hopen ⟨s₀, hs₀⟩ ?_
    rintro t ⟨ht, ⟨hPt, hQt⟩, hRt⟩
    have hval : T.value t = R.value t := by
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      apply singleton_eq_of_compact (π := permutedBlocks (B := singletons n) (σ * σ) π)
        (fun l => d ((σ * σ).symm l)) (fun l => hmem ((σ * σ).symm l))
        (fun l => hχ ((σ * σ).symm l))
      intro k
      rw [show T.value t = _ from P.compPermuted_value Q hadm hs₀.2.1.1 hs₀.2.1.2 t]
      change ((Q.value (φ t)).val ((P.value t).val f)).val k.val = ((R.value t).val f).val k.val
      rw [normalizedValue_identity_apply (show σ * σ = 1 by simp [σ]) a R hR hRt f]
      exact swap_swap_eval_of_generic hij a d hπ hmem hχ P Q hP hQ hPt hQt
        (generic_of_nonreal ht _) f k
    have hTt : T.IsRegularAt t := mul_ne_zero hPt hQt
    have hTnum : T.den t • T.value t = T.num t := smul_inv_smul₀ hTt _
    have hRnum : R.den t • R.value t = R.num t := smul_inv_smul₀ hRt _
    rw [← hTnum, ← hRnum, hval, smul_smul, smul_smul, mul_comm]
  exact fun t => congrArg Subtype.val (he t)

end Langlands.NormalizedIntertwining.Archimedean.RealSingletonFourier

import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Covering.GenuineBorelRightTranslation

/-! # The exceptional global comparison in ranks zero and one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Filter Langlands.Global Langlands.GeneralLinear MeasureTheory NumberField

universe u w

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {E : Type w} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- In ranks zero and one every block in the Borel constant term has trivial radical. -/
theorem borelConstantTerm_smallRank [Subsingleton (Fin r)] (L : UnipotentLiftFamily p s)
    (f : E → ℂ) : borelConstantTerm L f = f := by
  have hr : r ≤ 1 := Fin.subsingleton_iff_le_one.mp inferInstance
  have hstep (φ : E → ℂ) (k : Fin r) :
      blockUnipotentAverage (L.lift (Nat.sub_add_cancel k.isLt.le)) φ = φ := by
    have hk : (k : ℕ) = 0 := by omega
    funext g
    have hX (X : Matrix (Fin (r - k)) (Fin k) (AdeleQuotient K)) : matrixLift X = 0 := by
      ext i j
      have hj := j.isLt
      omega
    simp [blockUnipotentAverage, constantTermIntegrand, hX, integral_const, measureReal_def]
  unfold borelConstantTerm
  induction List.finRange r with
  | nil => rfl
  | cons k ks ih => simpa only [List.foldl_cons, hstep] using ih

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear MeasureTheory NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- A right translate of a Kazhdan–Patterson inducing section is an inducing section for the
same character. -/
theorem rightTranslation_mem_kpEisensteinSections
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) (h : D.cocycle.Extension) :
    Whittaker.rightTranslation ℂ D.cocycle.Extension h f ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hi, ht⟩ := Submodule.mem_inf.mp hf
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · let ρ := borelInducedRightTranslation (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      (kpPowerCenterPreimage_le_borelPreimage D c) ω
    exact (ρ h ⟨f, hi⟩).property
  · apply (mem_rationalTorusInvariantFunctions σ _).mpr
    intro t g
    change f ((σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * g) * h) = f (g * h)
    rw [mul_assoc]
    exact (mem_rationalTorusInvariantFunctions σ f).mp ht t (g * h)

variable [CompactSpace (AdeleQuotient K)]
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The exceptional global comparison when the diagonal has at most one coordinate. -/
def KPExceptionalGlobalKernelSmallRank : Prop :=
  Subsingleton (Fin r) → KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ

/-- The root product is empty and the Eisenstein sum and intertwining integral each have
one term. The two residue maps therefore agree with the inducing section. -/
theorem kpExceptionalGlobalKernelSmallRank :
    KPExceptionalGlobalKernelSmallRank D c hOpen hπ hA σ hσ ε μ := by
  intro hr
  let := hr
  intro ω l _ _ _ χ _ Λ _ Eis Iw U hchamber hmero
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let S := kpEisensteinSections D c σ hOpen hπ hA hσ ω
  let L := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hlt (i j : Fin r) : ¬ i < j := fun hij => hij.ne (Subsingleton.elim _ _)
  have hdom (l' : Fin r → ℝ) : IsKPEisensteinDominant l' := by
    intro i j hij
    rw [Subsingleton.elim j i] at hij
    omega
  have hperm : (Fin.revPerm : Equiv.Perm (Fin r)) = 1 := by
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  have hS (f : D.cocycle.Extension → ℂ) (hf : f ∈ S) :
      ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ g, f (σ γ * g) = f g :=
    kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  let B := BlockShape.singletons r
  have hB (γ : RationalGL K r) : γ ∈ B.parabolic K := by
    rw [BlockShape.singletons_mem_parabolic_iff]
    exact fun i j hij => (hlt _ _ hij).elim
  let : Subsingleton (RationalParabolicCosets K B) := ⟨fun a b =>
    Quotient.inductionOn₂ a b fun γ δ => Quotient.sound (by
      change QuotientGroup.rightRel (B.parabolic K) γ δ
      rw [QuotientGroup.rightRel_apply]
      exact hB (δ * γ⁻¹))⟩
  have hseries (ν : Fin r → ℂ) (f : D.cocycle.Extension → ℂ) (hf : f ∈ S)
      (g : D.cocycle.Extension) :
      kpEisensteinSeries D σ (flatBorelFamily p f ν) g = flatBorelFamily p f ν g := by
    let z := ∑ i, ν i
    have hν : ν = fun i => (0 : Fin r → ℂ) i + z := by
      funext i
      have hz : z = ν i := Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hj => (hj (Subsingleton.elim _ _)).elim)
      simp [hz]
    have hp : p.comp σ = AdelicGL.rational K r := MonoidHom.ext hσ
    rw [kpEisensteinSeries, hν, genuineEisensteinSeries_flat_add_const hp,
      flatBorelFamily_add_const, flatBorelFamily_zero]
    congr 1
    let e : RationalParabolicCosets K B := Quotient.mk _ 1
    change (∑' q : RationalParabolicCosets K B, f (σ (Quotient.out q) * g)) = f g
    rw [tsum_eq_single e (fun q hq => (hq (Subsingleton.elim _ _)).elim)]
    exact hS f hf _ (hB _) g
  have hvalue (ν : Fin r → ℂ) (f : D.cocycle.Extension → ℂ) (hf : f ∈ S) :
      Eis ν f = flatBorelFamily p f ν ∧ Iw ν f = f := by
    obtain ⟨hE, hI⟩ := hchamber ν (hdom _) f hf _ (isFlatBorelFamily_flatBorelFamily p f)
    refine ⟨funext (fun g => (congrFun hE g).trans (hseries ν f hf g)), ?_⟩
    funext g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have h := hI g t ht
    rw [hperm, borelIntertwiningIntegral_one,
      isFlatBorelFamily_flatBorelFamily p f ν g t ht] at h
    have hν : (fun i => ν (Fin.rev i)) = ν := funext fun i =>
      congrArg ν (Subsingleton.elim _ _)
    rw [hν] at h
    have hne : borelHeightCharacter ν t ≠ 0 := by
      rw [borelHeightCharacter_eq_exp_sum]
      exact Complex.exp_ne_zero _
    exact (mul_left_cancel₀ hne h).symm
  have hnormalize (H : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (η : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ) :
      IsKPExceptionalResidue D S Λ H U η ↔
        ∀ f ∈ S, ∀ g, Tendsto (fun ν => H ν f g) (𝓝[U] 0) (𝓝 (η f g)) := by
    simp [IsKPExceptionalResidue, hlt]
  have hdense : Dense U := (hmero 0 (Submodule.zero_mem S) 1).1.2.1
  have : NeBot (𝓝[U] (0 : Fin r → ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (hdense _)
  have hElimit (f : D.cocycle.Extension → ℂ) (hf : f ∈ S) (g : D.cocycle.Extension) :
      Tendsto (fun ν => Eis ν f g) (𝓝[U] 0) (𝓝 (f g)) := by
    simp_rw [(hvalue _ f hf).1]
    have hc := ((isFlatBorelFamily_flatBorelFamily p f).differentiable g).continuous
    have h : Tendsto (fun ν => flatBorelFamily p f ν g) (𝓝[U] 0)
        (𝓝 (flatBorelFamily p f 0 g)) := hc.continuousAt.continuousWithinAt
    simpa only [flatBorelFamily_zero] using h
  have hIlimit (f : D.cocycle.Extension → ℂ) (hf : f ∈ S) (g : D.cocycle.Extension) :
      Tendsto (fun ν => Iw ν f g) (𝓝[U] 0) (𝓝 (f g)) := by
    simp_rw [(hvalue _ f hf).2]
    exact tendsto_const_nhds
  refine ⟨⟨id, (hnormalize Iw id).mpr hIlimit⟩, ?_⟩
  intro θ Ĩ hθ hĨ f hf
  have hθf : θ f = f := funext fun g =>
    tendsto_nhds_unique ((hnormalize Eis θ).mp hθ f hf g) (hElimit f hf g)
  have hĨf (f' : D.cocycle.Extension → ℂ) (hf' : f' ∈ S) : Ĩ f' = f' := funext fun g =>
    tendsto_nhds_unique ((hnormalize Iw Ĩ).mp hĨ f' hf' g) (hIlimit f' hf' g)
  refine ⟨?_, ?_, ?_⟩
  · change borelConstantTerm L (θ f) = Ĩ f
    rw [borelConstantTerm_smallRank, hθf, hĨf f hf]
  · intro h
    rw [hĨf f hf, hĨf _ (rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf h)]
  · rw [hθf, hĨf f hf]

end Langlands.KazhdanPatterson

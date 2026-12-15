import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.KazhdanPatterson.KPSmoothWhittakerLimit
import Langlands.Covering.KazhdanPatterson.KPThetaResidueContinuity
import Langlands.Analysis.SeveralComplex.RankWitness

/-! # Reduction of the finite expansion to Jacquet integrals

We apply `kpSmoothWhittakerLimit` to the smooth sections in the absolute convergence
expansion and to the separating test sections. Clearing the Jacquet factors gives
an identity which continues to the exceptional parameter before taking residues.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology Metric
open scoped Manifold
open Langlands.Analysis.SeveralComplex (differentiableOn_finset_prod_apply)

section Reduction

open _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The parameters `ν` for which `λ + Re ν` is strictly decreasing form a convex open set. -/
theorem isOpen_convex_setOf_strictAnti_add_re (l : Fin r → ℝ) :
    IsOpen {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} ∧
      Convex ℝ
        {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} := by
  constructor
  · have hset : {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 →
        l j + (ν j).re < l i + (ν i).re} =
        ⋂ i : Fin r, ⋂ j : Fin r,
          {ν : Fin r → ℂ | j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} := by
      ext ν
      simp
    rw [hset]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : j.val = i.val + 1
    · have hset' : {ν : Fin r → ℂ | j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} =
          {ν : Fin r → ℂ | l j + (ν j).re < l i + (ν i).re} := by
        ext ν
        simp [h]
      rw [hset']
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · have hset' : {ν : Fin r → ℂ | j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} =
          Set.univ := by
        ext ν
        simp [h]
      rw [hset']
      exact isOpen_univ
  · intro x hx y hy a b ha hb hab i j hij
    have h1 := hx i j hij
    have h2 := hy i j hij
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    obtain rfl : b = 1 - a := by linarith
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
    · subst ha'
      linarith

set_option maxHeartbeats 2400000 in
/-- Finite expansion from residue continuity in positive rank and the three properties
of the Jacquet integrals on sufficiently large finite sets of places. -/
theorem kpThetaWhittakerExpansionProperties_of [Finite A]
    (hC :
      ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
        IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
        IsKPAdelicExceptionalCharacter D c ω →
        ∀ χ : Fin r → Fin r → HeckeCharacter K,
          (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
        ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
        ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
          (U : Set (Fin r → ℂ)),
          (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
            ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
            ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
              IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
              Eis ν f = kpEisensteinSeries D σ (F ν)) →
          (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
            IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
        ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
          IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        0 < r → ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          @Continuous _ _ D.adelicTopology _ (θ f))
    (h1 : KPEisensteinWhittakerPlaceSetExpansionProperties D c hOpen hπ hA σ hσ ε μ)
    (h2 : KPPlaceSetWhittakerSeparationProperties D c hOpen hπ hA σ hσ ε μ)
    (h3 : KPPlaceSetWhittakerHolomorphyProperties D c hOpen hπ hA σ hσ ε μ) :
    KPThetaWhittakerExpansionProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  let _ : TopologicalSpace D.cocycle.Extension := D.adelicTopology
  intro ω l hEC hExp hExc χ hχ Λ hΛ Eis U hEis hMer θ hθ H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₁, hS₁⟩ := h1 ω l hEC hExp H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₂, hS₂⟩ := h2 ω hEC H hH hc hB ω' hω' ψ hψc hψK hψ1
  obtain ⟨S₃, hS₃⟩ := h3 ω l hEC hExp H hH hc hB ω' hω' ψ hψc hψK hψ1
  refine ⟨S₁ ∪ S₂ ∪ S₃, fun S hS => ?_⟩
  have hS1 : S₁ ⊆ S := fun x hx => hS (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hS2 : S₂ ⊆ S := fun x hx => hS (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hS3 : S₃ ⊆ S := fun x hx => hS (Finset.mem_union_right _ hx)
  obtain ⟨hfin, hexp⟩ := hS₁ S hS1
  have hsep := hS₂ S hS2
  have hhol := hS₃ S hS3
  -- The cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` and their representatives `η q`.
  have : Fintype (KPPlaceSetTorusCosets D H S) := Fintype.ofFinite _
  let η : KPPlaceSetTorusCosets D H S → D.cocycle.Extension := fun q => (Quotient.out q).1
  have hη : ∀ q, η q ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S :=
    fun q => (Quotient.out q).2
  have hdist : ∀ q q' : KPPlaceSetTorusCosets D H S, q' ≠ q →
      ∀ h ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S, η q' ≠ h * η q := by
    intro q q' hqq h hh heq
    apply hqq
    rw [← Quotient.out_eq q', ← Quotient.out_eq q]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.2
    rw [Subgroup.mem_subgroupOf]
    have hval : ((Quotient.out q * (Quotient.out q')⁻¹ :
        ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)) : D.cocycle.Extension) = h⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      change η q * (η q')⁻¹ = h⁻¹
      rw [heq, mul_inv_rev, mul_inv_cancel_left]
    rw [hval]
    exact inv_mem hh
  have hrep : ∀ y : ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S),
      (y : D.cocycle.Extension) *
          ((Quotient.out (Quotient.mk _ y : KPPlaceSetTorusCosets D H S) :
            ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)) : D.cocycle.Extension)⁻¹ ∈
        kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S := by
    intro y
    have h := Quotient.mk_out (s := QuotientGroup.rightRel
      ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
        (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))) y
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at h
    simpa using h
  -- The character `ω' δ_B^{1/2}` of `H̃_{*,𝔸}`.
  let χ' : kpAdelicLocalProduct D H →* ℂˣ :=
    ω' * (borelHalfModulus (kpNumberFieldAdelicProjection D)).comp (Subgroup.inclusion hB)
  have hχ' : ∀ h : kpAdelicLocalProduct D H, ((χ' h : ℂˣ) : ℂ) =
      (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨h, hB h.2⟩ : ℂ) :=
    fun h => rfl
  -- The separating test vectors.
  choose f₀q hf₀q fq hfq hJq hsphq hneq hvanq using
    fun q : KPPlaceSetTorusCosets D H S => hsep (η q) (hη q)
  let Wh : (D.cocycle.Extension → ℂ) → ℂ := fun φ =>
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1
  let Λs : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ := fun f x =>
    kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S : Set D.cocycle.Extension) f x
  let C : KPPlaceSetTorusCosets D H S → ℂ := fun q => Wh (θ (f₀q q)) / Λs (fq q) (η q)
  -- The coefficient function.
  let cS : D.cocycle.Extension → ℂ := fun x =>
    if hx : x ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S then
      (((χ' ⟨_, (hrep ⟨x, hx⟩).1⟩)⁻¹ : ℂˣ) : ℂ) * C (Quotient.mk _ ⟨x, hx⟩)
    else 0
  have hcS : ∀ (x : D.cocycle.Extension) (hx : x ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)
      (q : KPPlaceSetTorusCosets D H S) (_ : Quotient.mk _ ⟨x, hx⟩ = q)
      (hmem : x * (η q)⁻¹ ∈ kpAdelicLocalProduct D H),
      cS x = (((χ' ⟨_, hmem⟩)⁻¹ : ℂˣ) : ℂ) * C q := by
    intro x hx q hq hmem
    subst hq
    simp only [cS, hx, ↓reduceDIte]
    rfl
  refine ⟨cS, fun x hx => by simp only [cS, hx, ↓reduceDIte], ?_, ?_⟩
  · -- The transformation law.
    intro h y hhS hy
    have hhT : (h : D.cocycle.Extension) ∈ kpAdelicTorusPreimage D :=
      kpAdelicLocalProduct_le_kpAdelicTorusPreimage D _ hH.1 h.2
    have hhy : (h : D.cocycle.Extension) * y ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S :=
      ⟨mul_mem hhT hy.1, mul_mem hhS hy.2⟩
    have hq' : (Quotient.mk _ ⟨(h : D.cocycle.Extension) * y, hhy⟩ :
        KPPlaceSetTorusCosets D H S) = Quotient.mk _ ⟨y, hy⟩ := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.2
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      change y * ((h : D.cocycle.Extension) * y)⁻¹ ∈ _
      rw [mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem ⟨h.2, hhS⟩
    have hmy : y * (η (Quotient.mk _ ⟨y, hy⟩))⁻¹ ∈ kpAdelicLocalProduct D H :=
      (hrep ⟨y, hy⟩).1
    have hmhy : (h : D.cocycle.Extension) * y * (η (Quotient.mk _ ⟨y, hy⟩))⁻¹ ∈
        kpAdelicLocalProduct D H := by
      rw [mul_assoc]
      exact mul_mem h.2 hmy
    rw [hcS _ hhy _ hq' hmhy, hcS y hy _ rfl hmy]
    have hsplit : (⟨_, hmhy⟩ : kpAdelicLocalProduct D H) = h * ⟨_, hmy⟩ :=
      Subtype.ext (by simp [mul_assoc])
    rw [hsplit, map_mul, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val (χ' h), hχ' h,
      mul_assoc]
  · intro f₀ hf₀ f hf hJ hF hInv
    -- The coefficient function at the representatives.
    have hcSrep : ∀ q, cS (η q) = C q := by
      intro q
      have hq : (Quotient.mk _ ⟨η q, hη q⟩ : KPPlaceSetTorusCosets D H S) = q :=
        Quotient.out_eq q
      have hmem : η q * (η q)⁻¹ ∈ kpAdelicLocalProduct D H := by
        rw [mul_inv_cancel]
        exact one_mem _
      rw [hcS (η q) (hη q) q hq hmem]
      have h1 : (⟨_, hmem⟩ : kpAdelicLocalProduct D H) = 1 := Subtype.ext (mul_inv_cancel _)
      rw [h1, map_one, inv_one, Units.val_one, one_mul]
    -- The region of convergence of the Jacquet integrals.
    let Ω : Set (Fin r → ℂ) :=
      {ν | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re}
    obtain ⟨hΩo, hΩc⟩ := isOpen_convex_setOf_strictAnti_add_re l
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have h0Ω : (0 : Fin r → ℂ) ∈ Ω := by
      simp only [Ω, Set.mem_ofPred_eq, Pi.zero_apply, Complex.zero_re, add_zero]
      intro i j hij
      have h := hExc.natCast_mul_sub_eq_one hExp hij
      by_contra hle
      push Not at hle
      nlinarith
    have hDΩ : ∀ ν ∈ {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)}, ν ∈ Ω := by
      intro ν hν
      simp only [Ω, Set.mem_ofPred_eq]
      intro i j hij
      have := hν i j hij
      linarith
    -- The Jacquet integrals of the flat families.
    let e : KPPlaceSetTorusCosets D H S → (Fin r → ℂ) → ℂ := fun q ν =>
      Λs (flatBorelFamily (kpNumberFieldAdelicProjection D) (fq q) ν) (η q)
    let L : KPPlaceSetTorusCosets D H S → (Fin r → ℂ) → ℂ := fun q ν =>
      Λs (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (η q)
    have he : ∀ q, DifferentiableOn ℂ (e q) Ω := fun q => hhol (fq q) (hfq q) (η q) (hη q)
    have hL : ∀ q, DifferentiableOn ℂ (L q) Ω := fun q => hhol f hf (η q) (hη q)
    have he0 : ∀ q, e q 0 = Λs (fq q) (η q) := fun q => by simp only [e, flatBorelFamily_zero]
    have hL0 : ∀ q, L q 0 = Λs f (η q) := fun q => by simp only [L, flatBorelFamily_zero]
    have he0ne : ∀ q, e q 0 ≠ 0 := fun q => by rw [he0]; exact hneq q
    -- The continued Whittaker coefficients of the Eisenstein series.
    have hWf := fun (g : D.cocycle.Extension → ℂ)
        (hg : g ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) =>
      kpSmoothWhittakerLimit D c hOpen hπ hA σ hσ hEC hExp Eis U
        (fun z hz a ha => hEis z hz a ha _ (isFlatBorelFamily_flatBorelFamily _ a)) hMer
        Λ (fun i j hij => (hΛ i j hij).1) θ hθ g hg
        (fun hr => hC ω l hEC hExp hExc χ hχ Λ hΛ Eis U hEis hMer θ hθ hr g hg) ψ hψc hψK
    have hMs : ∀ o : Option (KPPlaceSetTorusCosets D H S),
        o.elim f₀ f₀q ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
      intro o
      cases o with
      | none => exact hf₀
      | some q => exact hf₀q q
    let M : Option (KPPlaceSetTorusCosets D H S) → (Fin r → ℂ) → ℂ := fun o ν =>
      Wh (Eis ν (o.elim f₀ f₀q))
    have hM : ∀ o, RegularOffDivisors (M o) U := fun o => (hWf _ (hMs o)).1
    have hU := hMer f₀ hf₀ 1
    let a : Option (KPPlaceSetTorusCosets D H S) → (Fin r → ℂ) → ℂ := fun o ν =>
      o.elim (∏ q, e q ν) fun q => -((∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν)
    have ha : ∀ o, DifferentiableOn ℂ (a o) Ω := by
      intro o
      cases o with
      | none => exact differentiableOn_finset_prod_apply _ fun q _ => he q
      | some q =>
        exact ((differentiableOn_finset_prod_apply _ fun q' _ => he q').mul (hL q)).neg
    -- The identity in the range of absolute convergence.
    have hvan : ∀ ν ∈ {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)},
        ν ∈ U → ∑ o, a o ν * M o ν = 0 := by
      intro ν hν _
      obtain ⟨cν, hcν⟩ := hexp ν hν
      have hM0 : M none ν = ∑ q, cν q * L q ν := by
        have h := hcν f₀ hf₀ f hf hJ hF hInv
        rw [finsum_eq_sum_of_fintype] at h
        show Wh (Eis ν f₀) = _
        rw [hEis ν hν f₀ hf₀ _ (isFlatBorelFamily_flatBorelFamily _ f₀)]
        exact h
      have hMq : ∀ q, M (some q) ν = cν q * e q ν := by
        intro q
        have h := hcν (f₀q q) (hf₀q q) (fq q) (hfq q) (hJq q) (hsphq q).1 (hsphq q).2
        rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single q] at h
        · show Wh (Eis ν (f₀q q)) = _
          rw [hEis ν hν (f₀q q) (hf₀q q) _ (isFlatBorelFamily_flatBorelFamily _ (f₀q q))]
          exact h
        · intro q' _ hq'
          rw [hvanq q (η q') (hη q') (hdist q q' hq') ν, mul_zero]
        · intro hq
          exact absurd (Finset.mem_univ q) hq
      rw [Fintype.sum_option]
      have ha0 : a none ν = ∏ q, e q ν := rfl
      have haq : ∀ q, a (some q) ν = -((∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν) :=
        fun q => rfl
      rw [ha0, hM0]
      simp only [haq, hMq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
      ring
    have hzero := eqOn_zero_of_regularOffDivisors hΩo hΩc.isPreconnected hU.1 hU.2.1 ha hM
      (isOpen_setOf_isKPEisensteinDominant l) hDΩ (nonempty_setOf_isKPEisensteinDominant l) hvan
    -- The residue limit.
    have hNe : (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
        AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] (0 : Fin r → ℂ)).NeBot :=
      neBot_nhdsWithin_kpExceptionalResidueDomain n (fun i j hij => (hΛ i j hij).1) hU.2.1
    have hT₀ := (hWf f₀ hf₀).2
    have hTq := fun q => (hWf (f₀q q) (hf₀q q)).2
    have hcont : ∀ φ : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ φ Ω →
        Tendsto φ (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
          AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0) (𝓝 (φ 0)) :=
      fun φ hφ => ((hφ.differentiableAt (hΩo.mem_nhds h0Ω)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hlim := ((tendsto_finsetProd Finset.univ fun q _ => hcont _ (he q)).mul hT₀).sub
      (tendsto_finsetSum Finset.univ fun q _ =>
        ((tendsto_finsetProd (Finset.univ.erase q) fun q' _ => hcont _ (he q')).mul
          (hcont _ (hL q))).mul (hTq q))
    have hlimeq := tendsto_nhds_unique hlim
      ((tendsto_const_nhds : Tendsto (fun _ : Fin r → ℂ => (0 : ℂ)) _ (𝓝 0)).congr' ?_)
    swap
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hΩo.mem_nhds h0Ω)]
        with ν hνV hνΩ
      have h := hzero ν hνΩ hνV.1
      rw [Fintype.sum_option] at h
      have hΦ : (∏ q, e q ν) * M none ν -
          ∑ q, (∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν * M (some q) ν = 0 := by
        have h' : ∑ q, a (some q) ν * M (some q) ν =
            -∑ q, (∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν * M (some q) ν := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          show -((∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν) * M (some q) ν = _
          ring
        have h0 : (∏ q, e q ν) * M none ν + ∑ q, a (some q) ν * M (some q) ν = 0 := h
        rw [h'] at h0
        linear_combination h0
      have key : ∀ N : ℂ, (∏ q, e q ν) * (N * M none ν) -
          ∑ q, (∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν * (N * M (some q) ν) =
          N * ((∏ q, e q ν) * M none ν -
            ∑ q, (∏ q' ∈ Finset.univ.erase q, e q' ν) * L q ν * M (some q) ν) := by
        intro N
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun q _ => ?_
          ring
      refine Eq.symm ((key _).trans ?_)
      rw [hΦ, mul_zero]
    -- Solve for the Whittaker coefficient of the residue.
    rw [finsum_eq_sum_of_fintype]
    change Wh (θ f₀) = ∑ q, cS (η q) * Λs f (η q)
    simp only [hcSrep, ← hL0]
    have hP0 : ∏ q, e q 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => he0ne q
    have hkey : ∀ q, (∏ q', e q' 0) * (C q * L q 0) =
        (∏ q' ∈ Finset.univ.erase q, e q' 0) * L q 0 * Wh (θ (f₀q q)) := by
      intro q
      have hC : C q = Wh (θ (f₀q q)) / e q 0 := by rw [he0 q]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), hC]
      field_simp [he0ne q]
    apply mul_left_cancel₀ hP0
    rw [Finset.mul_sum, Finset.sum_congr rfl fun q _ => hkey q]
    linear_combination hlimeq

/-- The reduction for the number field cover, using `kpThetaResidueContinuity`
for the continuity input. -/
theorem kpThetaWhittakerExpansionStatement_of
    (h1 : KPEisensteinWhittakerPlaceSetExpansionStatement.{u})
    (h2 : KPPlaceSetWhittakerSeparationStatement.{u})
    (h3 : KPPlaceSetWhittakerHolomorphyStatement.{u}) :
    KPThetaWhittakerExpansionStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  refine kpThetaWhittakerExpansionProperties_of _ c hOpen hπ _ _ _ ε μ ?_
    (h1 K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (h2 K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (h3 K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
  cases r with
  | zero =>
    intro ω l hEC hExp hExc χ hχ Λ hΛ Eis U hEis hMer θ hθ hr
    exact (Nat.lt_irrefl _ hr).elim
  | succ r =>
    intro ω l hEC hExp hExc χ hχ Λ hΛ Eis U hEis hMer θ hθ _
    exact kpThetaResidueContinuity K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
      ω l hEC hExp hExc χ hχ Λ hΛ Eis U hEis hMer θ hθ

end Reduction

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPWhittakerUnitaryAverage
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergence

/-! # The finite Whittaker coefficient for smooth sections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.LocalFactor.Archimedean Langlands.Archimedean
open scoped Manifold Topology Classical

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u w

section Transfer

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V∞" => NumberField.InfinitePlace K
local notation "R" => (Fin r → ℂ)
local notation "G" => GeneralLinear r ℂ

private theorem normalization_meromorphic (n : ℕ) [NeZero n]
    (k : V∞ → Fin r → ℤ) (s : V∞ → R) :
    ∃ Z, IsMeromorphicOn 𝓘(ℂ, R)
      (fun ν => ∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν)) Z := by
  let E₂ (ν : R) := ∏ v, (kpComplexMetaplecticLProduct n (k v) (s v + ν))⁻¹
  have hd : Differentiable ℂ E₂ := differentiable_prod_comp_add
    (C := fun v t => (kpComplexMetaplecticLProduct n (k v) t)⁻¹)
    (fun v => differentiable_kpComplexMetaplecticLProduct_inv (k v)) s
  obtain ⟨z, -, hz⟩ := exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion 0 s
  have hn := NeZero.pos n
  have hne : E₂ z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => inv_ne_zero
    (kpComplexMetaplecticLProduct_ne_zero hn (k v) fun i j hij =>
      lt_trans (neg_neg_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))) (hz v i j hij))
  refine ⟨{ν | E₂ ν ≠ 0}, isMeromorphicOn_of_eqOn_div (isOpen_ne_fun hd.continuous continuous_const)
    (Langlands.Analysis.SeveralComplex.dense_ne_zero hd fun h => hne (congrFun h z)) hd
    (differentiable_prod_comp_add
      (C := fun v t => (kpComplexMetaplecticGammaFactor n (k v) t)⁻¹)
      (fun v => differentiable_kpComplexMetaplecticGammaFactor_inv (k v)) s)
    (fun _ h => h) (fun ν _ => ?_)⟩
  simp only [E₂, div_eq_mul_inv, kpComplexNormalizedWhittakerFactor, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, inv_inv]

variable {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {j : KPComplexPlaceLiftFamily D} {k : NumberField.InfinitePlace K → Fin r → ℤ} {s : NumberField.InfinitePlace K → (Fin r → ℂ)}
  {J : NumberField.InfinitePlace K → (Fin r → ℂ) → (GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
local notation "E" => D.cocycle.Extension
local notation "Families" => (V∞ → R → G → ℂ)
variable {S : Submodule ℂ (D.cocycle.Extension → ℂ)} {B : kpFiniteAdelicCover D → ℂ}

set_option maxHeartbeats 1000000 in
private theorem smooth_transfer {L : (E → ℂ) → ℂ}
    (h : 0 < r → KPUnitaryAverageEvaluation j S L) (z : V∞ → R)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v)) (a : ℂ)
    (hfin : ∀ (F : Families) (f : E → ℂ),
      (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) → f ∈ S →
      IsKPComplexSectionFactorization D j f B (fun v => F v (s v)) →
      L f = a * ∏ v, J v (z v) (F v (z v)))
    (F : Families) (f : E → ℂ) (hF : ∀ v, IsKPComplexFlatFamily (k v) (F v))
    (hf : f ∈ S) (hfac : IsKPComplexSectionFactorization D j f B (fun v => F v (s v))) :
    L f = a * ∏ v, J v (z v) (F v (z v)) := by
  by_cases hr : 0 < r
  · exact (h hr).transfer hr s z hJ a B hfin F f hF hf hfac
  have : r = 0 := Nat.eq_zero_of_not_pos hr
  subst r
  apply hfin F f _ hf hfac
  intro v
  have : Subsingleton (GeneralLinear 0 ℂ) := ⟨fun x y => Units.ext (Subsingleton.elim _ _)⟩
  exact ⟨hF v, fun t => Submodule.mem_inf.mpr
    ⟨(hF v).1 t, (mem_kFiniteVectors_iff _ _ _).mpr (by infer_instance)⟩⟩

set_option maxHeartbeats 1000000 in
private theorem transfer_limit {L : (E → ℂ) → ℂ}
    (h : 0 < r → KPUnitaryAverageEvaluation j S L)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    (hs : ∀ v, s v ∈ kpComplexDominantRegion r)
    (hB : ∀ F : Families, (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) →
      ∃ f ∈ S, IsKPComplexSectionFactorization D j f B (fun v => F v (s v)))
    {q : R → ℂ} {V : Set R} (hd : Dense V)
    (hfin : ∀ (F : Families) (f : E → ℂ),
      (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) → f ∈ S →
      IsKPComplexSectionFactorization D j f B (fun v => F v (s v)) →
      Tendsto (fun ν => q ν * ∏ v, kpComplexCoordinateJacquetIntegral (F v (s v)))
        (𝓝[V] 0) (𝓝 (L f)))
    (F : Families) (f : E → ℂ) (hF : ∀ v, IsKPComplexFlatFamily (k v) (F v))
    (hf : f ∈ S) (hfac : IsKPComplexSectionFactorization D j f B (fun v => F v (s v))) :
    Tendsto (fun ν => q ν * ∏ v, kpComplexCoordinateJacquetIntegral (F v (s v)))
      (𝓝[V] 0) (𝓝 (L f)) := by
  choose H hH hne using fun v => exists_kpComplexKFiniteFlatFamily_jacquetIntegral_ne_zero
    (k v) (s v) (hs v)
  obtain ⟨g, hg, hgf⟩ := hB H hH
  let b := ∏ v, kpComplexCoordinateJacquetIntegral (H v (s v))
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hne v
  have hq : Tendsto q (𝓝[V] 0) (𝓝 (L g / b)) := by
    refine ((hfin H g hH hg hgf).div_const b).congr fun ν => ?_
    exact mul_div_cancel_right₀ _ hb
  have : NeBot (𝓝[V] (0 : R)) := mem_closure_iff_nhdsWithin_neBot.mp (hd 0)
  have he (H : Families) (hH : ∀ v, IsKPComplexFlatFamily (k v) (H v)) :
      (∏ v, J v (s v) (H v (s v))) = ∏ v, kpComplexCoordinateJacquetIntegral (H v (s v)) :=
    Finset.prod_congr rfl fun v _ => (hJ v _ (hH v)).2 _ (hs v)
  have hx : L f = L g / b * ∏ v, J v (s v) (F v (s v)) := by
    refine smooth_transfer h s hJ _ ?_ F f hF hf hfac
    intro H' g' hH' hg' hgf'
    rw [he H' (fun v => (hH' v).1)]
    exact tendsto_nhds_unique (hfin H' g' hH' hg' hgf') (hq.mul tendsto_const_nhds)
  rw [hx, he F hF]
  exact hq.mul tendsto_const_nhds

set_option maxHeartbeats 1300000 in
private theorem transfer_regular {L : R → (E → ℂ) → ℂ} {U V : Set R}
    (h : 0 < r → ∀ ν ∈ U, KPUnitaryAverageEvaluation j S (L ν))
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    {J' : V∞ → R → (G → ℂ) →ₗ[ℂ] ℂ}
    (hJ' : ∀ v, IsKPComplexJacquetContinuation (k v) (J' v))
    {Φ q : R → ℂ} (hΦ : IsMeromorphicOn 𝓘(ℂ, R) Φ V) (hV : V ⊆ U)
    (hq : IsMeromorphicOn 𝓘(ℂ, R) q V)
    (hfin : ∀ (F : Families) (f : E → ℂ),
      (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) → f ∈ S →
      IsKPComplexSectionFactorization D j f B (fun v => F v (s v)) →
      IsMeromorphicOn 𝓘(ℂ, R) (fun ν => L ν f) U ∧
      ∃ V' : Set R, IsOpen V' ∧ V'.Nonempty ∧ ∀ ν ∈ V',
        Φ ν * (∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) *
          J v (s v + ν) (F v (s v + ν))) = q ν * L ν f)
    (F : Families) (f : E → ℂ) (hF : ∀ v, IsKPComplexFlatFamily (k v) (F v))
    (hf : f ∈ S) (hfac : IsKPComplexSectionFactorization D j f B (fun v => F v (s v))) :
    let arch (ν : R) := ∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) *
      J' v (s v + ν) (F v (s v + ν))
    ∃ V' : Set R, V' ⊆ V ∧ IsMeromorphicOn 𝓘(ℂ, R) arch V' ∧
      ∀ ν ∈ V', Φ ν * arch ν = q ν * L ν f := by
  intro arch
  let N (ν : R) := ∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν)
  obtain ⟨Z, hN⟩ : ∃ Z, IsMeromorphicOn 𝓘(ℂ, R) N Z := normalization_meromorphic n k s
  let C (H : Families) (ν : R) := ∏ v, J v (s v + ν) (H v (s v + ν))
  have hC (H : Families) (hH : ∀ v, IsKPComplexFlatFamily (k v) (H v)) :
      IsMeromorphicOn 𝓘(ℂ, R) (C H) univ :=
    isMeromorphicOn_univ_of_differentiable_entire (differentiable_prod_comp_add
      (C := fun v t => J v t (H v t)) (fun v => (hJ v _ (hH v)).1) s)
  choose T hTo hTd hTe using fun v => (hJ' v).exists_eq_entire (hJ v) (hF v)
  let V' := (V ∩ Z) ∩ {ν | ∀ v, s v + ν ∈ T v}
  have ho : IsOpen V' := (hΦ.1.inter hN.1).inter (isOpen_setOf_forall_add_mem s hTo)
  have hd : Dense V' := (hΦ.2.1.inter_of_isOpen_left hN.2.1 hΦ.1).inter_of_isOpen_left
    (dense_setOf_forall_add_mem s hTo hTd) (hΦ.1.inter hN.1)
  have he (ν : R) (hν : ν ∈ V') : arch ν = N ν * C F ν := by
    dsimp only [arch, N, C]
    rw [Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun v _ => hTe v _ (hν.2 v))
  refine ⟨V', fun _ h => h.1.1, (hN.mul (hC F hF)).congr_mono ho hd
    (fun ν h => ⟨h.1.2, mem_univ ν⟩) (fun ν h => he ν h), ?_⟩
  intro ν hν
  rw [he ν hν, ← mul_assoc]
  symm
  refine smooth_transfer (L := fun g => q ν * L ν g)
    (fun hr => (h hr ν (hV hν.1.1)).const_mul _) (fun v => s v + ν) hJ (Φ ν * N ν)
    ?_ F f hF hf hfac
  intro H g hH hg hgf
  obtain ⟨hm, W, hWo, hWne, hW⟩ := hfin H g hH hg hgf
  refine (hq.mul hm).eq_of_eqOn_isOpen ((hΦ.mul hN).mul (hC H (fun v => (hH v).1)))
    hWo hWne ?_ ν ⟨hν.1.1, hV hν.1.1⟩ ⟨hν.1, mem_univ ν⟩
  intro z hz _ _
  have hx := hW z hz
  rw [Finset.prod_mul_distrib, ← mul_assoc] at hx
  exact hx.symm

end Transfer

open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open Langlands.Automorphic

section Smooth

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]

local notation "Parameters" => (Fin r → ℂ)
local notation "Place" => NumberField.InfinitePlace K
local notation "ComplexFunctions" => (Langlands.GeneralLinear r ℂ → ℂ)

set_option maxHeartbeats 4800000 in
private theorem smooth_of_compactFinite [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)
    (j : KPComplexPlaceLiftFamily D) (hj : IsKPComplexPlaceSplitting D j)
    (h23 : KPEisensteinWhittakerContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (h24 : KPFiniteWhittakerContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε j)
    (hcont : 0 < r →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    let sections := kpEisensteinSections D c σ hOpen hπ hA hσ ω
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : Parameters → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set Parameters),
      (∀ ν : Parameters, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ sections, ∀ F : Parameters → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ sections, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) U) →
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D sections Λ Eis U θ →
        ∀ f ∈ sections, @Continuous _ _ D.adelicTopology _ (θ f)) :
    KPFiniteWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε j := by
  intro ω l sections hω hl χ hχ Λ hΛ Eis U hEis hmer ψ hψ hψK hψ1 hψC k s hk J hJ roots W shift
  let S := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω
  have hS : S ≤ sections := inf_le_left
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ := fun i j hij => (hΛ i j hij).1
  have hE (hr : 0 < r) := kpWhittakerUnitaryAverageEvaluation D hOpen hπ hA σ c hσ hj hr hω hl
    Eis U (fun ν hν f hf => hEis ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f))
    hmer ψ hψ hψK
  have hW (f) (hf : f ∈ S) : IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => W (Eis ν f)) U := by
    have H := h23 ω l hω hl χ hχ Λ hΛ
    have he : {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
        IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f} =
        (S : Set (D.cocycle.Extension → ℂ)) :=
      Set.ext fun f => (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).symm
    dsimp only at H
    rw [he] at H
    exact (H Eis U (fun ν hν g hg => hEis ν hν g (hS hg))
      (fun g hg => hmer g (hS hg)) ψ hψ hψK hψ1 f hf).1.1
  choose J₀ hJ₀ using fun v => exists_isKPComplexEntireJacquetContinuation
    kpComplexIntertwiningConvergence kpComplexJacquetEntireContinuation (k v)
  obtain ⟨a, ha, H⟩ := h24 ω l hω hl χ hχ Λ hΛ Eis U
    (fun ν hν f hf => hEis ν hν f (hS hf)) (fun f hf => hmer f (hS hf))
    ψ hψ hψK hψ1 hψC k s hk J₀ (fun v => (hJ₀ v).isKPComplexJacquetContinuation.kFinite)
  refine ⟨a, ha, fun B => ?_⟩
  intro factors hB
  have hfin (F : Place → Parameters → ComplexFunctions) (f : D.cocycle.Extension → ℂ)
      (hF : ∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) (hf : factors F f) : f ∈ S := by
    refine ⟨hf.1, hf.2.isInfiniteCompactFinite (fun v => (hj v).2)
      (kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hf.1) ?_⟩
    exact fun v => (Submodule.mem_inf.mp ((hF v).2 (s v))).2
  have hB₀ (F : Place → Parameters → ComplexFunctions)
      (hF : ∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) := hB F (fun v => (hF v).1)
  obtain ⟨Φ, V, hΦ, hVU, hVan, hreg, hfact⟩ := H B (fun F hF => by
    obtain ⟨f, hf⟩ := hB₀ F hF
    exact ⟨f, hfin F f hF hf, hf.2⟩)
  refine ⟨Φ, V, hΦ, hVU, hVan, hreg, ?_⟩
  intro F f hF hf arch
  constructor
  · let c₀ := (Real.pi : ℂ) ^ (Fintype.card Place * roots.card)
    let q (ν : Parameters) := c₀ * ∏ p ∈ roots, Λ p.1 p.2 (1 + shift ν p.1 p.2)
    have hq : IsMeromorphicOn 𝓘(ℂ, Parameters) q V := by
      have hm := isMeromorphicOn_prod_roots_affine (n := n) hΛm 1 hΦ.1 hΦ.2.1
        (fun ν hν i j hij => (hVan ν hν i j hij).2)
      exact ((isMeromorphicOn_const (E := Parameters) c₀).mul hm).restrict_domain hΦ.1 hΦ.2.1
        (fun ν hν => ⟨mem_univ _, hν⟩)
    refine transfer_regular (L := fun ν g => W (Eis ν g)) (S := sections)
      (fun hr => (hE hr).1) hJ₀ hJ hΦ hVU hq ?_ F f hF hf.1 hf.2
    intro H g hH hg hgf
    have hg' := hfin H g hH ⟨hg, hgf⟩
    obtain ⟨V', -, hV', he⟩ := (hfact H g hH ⟨hg', hgf⟩).1
    exact ⟨hW g hg', V', hV'.1, hV'.2.1.nonempty, he⟩
  · intro hex θ hθ
    have hs (v : Place) : s v ∈ kpComplexDominantRegion r :=
      mem_kpComplexDominantRegion_of_mul_sub_eq (NeZero.pos n) fun i j hij =>
        (hex.eq_of_infiniteComponents hχ hk v hij.le).2
    have hav (hr : 0 < r) : KPUnitaryAverageEvaluation j sections
        (fun g => (a : ℂ) * W (θ g)) :=
      ((hE hr).2 Λ hΛm θ hθ
        (hcont hr ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmer θ hθ)).const_mul _
    refine transfer_limit (q := fun ν => Φ ν * (∏ p ∈ roots,
      kpFiniteRootLFunction n k s p.1 p.2 (Λ p.1 p.2) (shift ν p.1 p.2))⁻¹)
      hav hJ₀ hs hB₀ hΦ.2.1 ?_ F f hF hf.1 hf.2
    intro H g hH hg hgf
    exact (hfact H g hH ⟨hfin H g hH ⟨hg, hgf⟩, hgf⟩).2 hex θ (fun x hx => hθ x (hS hx))

end Smooth

set_option maxHeartbeats 2400000 in
/-- Kazhdan–Patterson, Corollary II.2.4, for smooth complex inducing sections. -/
theorem kpFiniteWhittakerContinuation : KPFiniteWhittakerContinuationStatement.{u} := by
  intro K _ _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor D _ _ hOpen hπ ε j hε hj
  refine smooth_of_compactFinite D c hOpen hπ _ _ _ ε j hj
    (kpEisensteinWhittakerContinuationKFinite K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (kpFiniteWhittakerContinuationKFinite K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε j hε hj) ?_
  intro hr
  cases r with
  | zero => exact (lt_irrefl _ hr).elim
  | succ r => exact kpThetaResidueContinuity K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε

end Langlands.KazhdanPatterson

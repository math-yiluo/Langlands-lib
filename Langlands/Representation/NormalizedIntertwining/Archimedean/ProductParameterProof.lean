import Langlands.Representation.Archimedean.ComplexLanglandsConstituentDominanceProof
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientUniqueProof
import Langlands.Representation.Archimedean.ComplexStandardFiniteLengthProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockInductionSubquotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexProductParameterDominance
import Langlands.Representation.NormalizedIntertwining.Archimedean.GKConstituentPermutation
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedConstituentDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardBlockHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardBlockStages

/-! # The Langlands parameters of irreducible archimedean products -/

open scoped BigOperators Matrix TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open BlockInductionSubquotient ConstituentCompression
open HarishChandraPair (coefficientIntertwiners mem_coefficientIntertwiners)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem map_update {ι α : Type*} [DecidableEq ι] {β : ι → Type*}
    (f : ∀ i, α → β i) (a : ι → α) (j : ι) (x : α) :
    (fun i => f i (Function.update a j x i)) = Function.update (fun i => f i (a i)) j (f j x) := by
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

private theorem ne_top_of_le_ker_ne_zero {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {a : M →ₗ[ℂ] N} {W : Submodule ℂ M}
    (hW : W ≤ LinearMap.ker a) (ha : a ≠ 0) : W ≠ ⊤ := by
  intro he
  exact ha (LinearMap.ker_eq_top.mp (top_le_iff.mp (he ▸ hW)))

private theorem exists_linearEquiv_of_product_constituent {F : Type} [RCLike F] [MeasurableSpace F]
    {n : ℕ} {B : BlockShape n} {b : Block F n} {δ : Blocks F B} {v : Fin B.length → ℝ}
    (hprod : IsProductPresentation b B δ v) (hb : IsIrreducibleGKModule b.gkRep b.gkLie)
    {J : Type*} [AddCommGroup J] [Module ℂ J]
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ J}
    (hirr : IsIrreducibleGKModule σ τ)
    (h : IsInducedGKConstituent δ (fun i => (v i : ℂ)) σ τ) :
    ∃ e : J ≃ₗ[ℂ] b.KFinite, (∀ k x, e (σ k x) = b.gkRep k (e x)) ∧
      ∀ X x, e (τ X x) = b.gkLie X (e x) := by
  let : Nontrivial J := hirr.1
  obtain ⟨T, hT, hbij⟩ := hprod
  obtain ⟨hTK, hTL⟩ := mem_coefficientIntertwiners.mp hT
  obtain ⟨e, heK, heL⟩ := (h.of_bijective T hbij hTK hTL).exists_linearEquiv hb
  exact ⟨e.symm, linearEquiv_symm_map_ops e heK, linearEquiv_symm_map_ops e heL⟩

section Real

private theorem realParameterSquareSum_le_of_induced_constituent
    (hstages : BlockInductionStagesAtZeroFor ℝ) {n : ℕ} {B : BlockShape n}
    {ds : Fin B.length → List RealBlock} (hr : ∀ i, realRank (ds i) = B.size i)
    (hw : ∀ i d, RealBlock.induced d ∈ ds i → 0 < d.weight) (v : Fin B.length → ℝ)
    {J : Type} [AddCommGroup J] [Module ℂ J]
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ J}
    (hGK : IsRealGKModule n σ τ) (hirr : IsIrreducibleGKModule σ τ)
    (hadm : IsAdmissibleGKModule σ)
    {es : List RealBlock} (her : realRank es = n)
    (heo : Langlands.Archimedean.IsRealLanglandsOrdered es)
    {q : (realStandardBlock n es).KFinite →ₗ[ℂ] J} (hq0 : q ≠ 0)
    (hq : IsRealStandardIntertwiner n σ τ es q)
    (h : IsInducedGKConstituent (fun i => realStandardBlock (B.size i) (ds i))
      (fun i => (v i : ℂ)) σ τ) :
    realParameterSquareSum es 0 ≤ ∑ i, realParameterSquareSum (ds i) (v i) := by
  let union := twistedParameterUnion RealLeviSlices.twistBlock ds v
  let fs := union.mergeSort realLanglandsLE
  have hperm : fs.Perm union := List.mergeSort_perm _ _
  have hur : realRank union = n := realRank_twistedParameterUnion ds hr v
  have hfr : realRank fs = n := (realRank_perm hperm).trans hur
  have hstd := (realStandardGKConstituent_iff_induced hstages ds hr hw v).mpr h
  have hf := realStandardGKConstituent_perm hirr hperm.symm hur hstd
  obtain ⟨W, hW, p, hp⟩ := isOperatorConstituent_iff_exists_isGKSubquotientMap.mp hf
  have hle := (realLanglandsConstituentShiftedSquares hfr her
    (isRealLanglandsOrdered_mergeSort union) heo hGK hirr hadm hW hp hq0 hq 0).1
  rwa [← realParameterSquareSum_eq_exponentList, ← realParameterSquareSum_eq_exponentList,
    realParameterSquareSum_of_perm hperm, realParameterSquareSum_twistedParameterUnion] at hle

/-- In the real case the ordered twisted union maps onto the irreducible
product, by induction in stages and comparison of Langlands exponents. -/
theorem realProductParameter_of_induction
    (hstages : BlockInductionStagesAtZeroFor ℝ) (hkernel : BlockInductionKernelFor ℝ)
    (hquotient : BlockInductionQuotientFor ℝ) :
    ProductParameterFor ℝ realParameterSystem realBlockTwist := by
  intro n b B δ v hb hδ hprod ds hds
  have hr (i) : realRank (ds i) = B.size i := (hds i).1
  have ho (i) : Langlands.Archimedean.IsRealLanglandsOrdered (ds i) := (hds i).2.1
  have hw (i) : ∀ d, RealBlock.induced d ∈ ds i → 0 < d.weight := (hds i).2.2.1
  let A : Blocks ℝ B := fun i => realStandardBlock (B.size i) (ds i)
  have hex (i) : ∃ a : coefficientIntertwiners (A i).gkRep (A i).gkLie (δ i).gkRep (δ i).gkLie,
      a.val ≠ 0 ∧ Function.Surjective a.val := by
    obtain ⟨p, hp0, hp⟩ := (hds i).2.2.2
    exact ⟨⟨p, mem_coefficientIntertwiners.mpr ⟨hp.map_realStandardRep, hp.map_realStandardLie⟩⟩,
      hp0, hp.surjective (hδ i).1 hp0⟩
  choose a ha0 ha using hex
  let union := twistedParameterUnion RealLeviSlices.twistBlock ds v
  let es := union.mergeSort realLanglandsLE
  have hperm : es.Perm union := List.mergeSort_perm _ _
  have her : realRank es = n := (realRank_perm hperm).trans (realRank_twistedParameterUnion ds hr v)
  have heo : Langlands.Archimedean.IsRealLanglandsOrdered es := isRealLanglandsOrdered_mergeSort union
  have hew : ∀ d, RealBlock.induced d ∈ es → 0 < d.weight :=
    fun d hd => weight_pos_of_mem_twistedParameterUnion ds hw v d (hperm.mem_iff.mp hd)
  obtain ⟨J, iJ, mJ, σ, τ, hGK, hadm, hirr, q, hq, hqK, hqL⟩ :=
    realStandardBlock_exists_irreducibleQuotient her
  have hnt : Nontrivial J := hirr.1
  have hq0 := LinearMap.ne_zero_of_surjective hq
  have hqs := isRealStandardIntertwiner_of_map_actions q hqK hqL
  have hc := realStandardGKConstituent_perm hirr hperm her
    (isGKConstituent_of_surjective q hq hqK hqL)
  have hA := (realStandardGKConstituent_iff_induced hstages ds hr hw v).mp hc
  have hf (i) := RealStandardFiniteLength.realStandardFiniteLength (B.size i) (ds i) (hr i)
  have hc' : IsInducedGKConstituent δ (fun i => (v i : ℂ)) σ τ := by
    refine inducedGKConstituent_of_cover_exclusion hkernel hquotient a ha
      (fun i => (hf i).1) (fun i => (hf i).2) hirr ?_ hA
    intro j U W hW hUW
    obtain ⟨hWGK, hWadm, fsj, hfr, hfo, hfw, p, hp0, hp, hps⟩ :=
      realStandardBlock_simpleQuotient (isRealGKModule_realStandardModule (B.size j) (ds j))
        (realStandardAdmissible (B.size j) (ds j)) hUW
    have hlt := (realLanglandsConstituentShiftedSquares (hr j) hfr (ho j) hfo hWGK
      (isIrreducibleGKModule_stableQuotient_of_covBy hUW) hWadm W.prop
      (isGKSubquotientMap_stableQuotient U W) hp0 hps (v j)).2
        (ne_top_of_le_ker_ne_zero hW (ha0 j))
    have hlt' : realParameterSquareSum fsj (v j) < realParameterSquareSum (ds j) (v j) := by
      simpa only [realParameterSquareSum_eq_exponentList] using hlt
    refine ⟨realStandardBlock (B.size j) fsj, p, hp, ?_⟩
    let fs := Function.update ds j fsj
    have hfs (i) : realRank (fs i) = B.size i ∧
        ∀ d, RealBlock.induced d ∈ fs i → 0 < d.weight := by
      by_cases hi : i = j
      · subst i
        simpa only [fs, Function.update_self] using And.intro hfr hfw
      · simpa only [fs, Function.update_of_ne hi] using And.intro (hr i) (hw i)
    intro h
    have h' : IsInducedGKConstituent (fun i => realStandardBlock (B.size i) (fs i))
        (fun i => (v i : ℂ)) σ τ := by
      rwa [map_update (fun i => realStandardBlock (B.size i)) ds j fsj]
    have hle := realParameterSquareSum_le_of_induced_constituent hstages
      (fun i => (hfs i).1) (fun i => (hfs i).2) v hGK hirr hadm her heo hq0 hqs h'
    have hsum : ∑ i, realParameterSquareSum (fs i) (v i) <
        ∑ i, realParameterSquareSum (ds i) (v i) :=
      sum_update_lt (f := fun i d => realParameterSquareSum d (v i)) hlt'
    rw [realParameterSquareSum_of_perm hperm, realParameterSquareSum_twistedParameterUnion] at hle
    exact (not_lt_of_ge hle) hsum
  obtain ⟨e, heK, heL⟩ := exists_linearEquiv_of_product_constituent hprod hb.1 hirr hc'
  let p : (realStandardBlock n es).KFinite →ₗ[ℂ] b.KFinite := e.toLinearMap.comp q
  have hbnt : Nontrivial b.KFinite := hb.1.1
  have hp0 : p ≠ 0 := LinearMap.ne_zero_of_surjective (e.surjective.comp hq)
  have hp : IsRealStandardIntertwiner n b.gkRep b.gkLie es p := by
    apply isRealStandardIntertwiner_of_map_actions p
    · intro k x
      change e (q (realStandardRep n es k x)) = b.gkRep k (e (q x))
      rw [hqK, heK]
    · intro X x
      change e (q (realStandardLie n es X x)) = b.gkLie X (e (q x))
      rw [hqL, heL]
  refine ⟨⟨es, her, heo, hew, p, hp0, hp⟩, ?_⟩
  intro fs hfs
  obtain ⟨hfr, hfo, hfw, p', hp'0, hp'⟩ := hfs
  have hbGK := isRealGKModule_kFinite b.space b.smooth
    (fun k _ f hf => b.translate k f hf) b.derivative
  exact (realLanglandsQuotientUnique n b.KFinite b.gkRep b.gkLie fs es p' p hbGK hb.1 hb.2
    hfr her hfo heo hfw hew hp'0 hp' hp0 hp).trans hperm

end Real

section Complex

private theorem complexParameterSquareSum_le_of_induced_constituent
    (hstages : BlockInductionStagesAtZeroFor ℂ)
    (hdom : ComplexLanglandsConstituentDominanceStatement.{0}) {n : ℕ} {B : BlockShape n}
    {ds : Fin B.length → List ComplexCharacterData} (hr : ∀ i, (ds i).length = B.size i)
    (v : Fin B.length → ℝ)
    {J : Type} [AddCommGroup J] [Module ℂ J]
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ J}
    (hGK : IsComplexGKModule n σ τ) (hirr : IsIrreducibleGKModule σ τ)
    (hadm : IsAdmissibleGKModule σ)
    {es : List ComplexCharacterData} (her : es.length = n)
    (heo : Langlands.Archimedean.IsComplexLanglandsOrdered es)
    {q : (complexStandardModuleBlock n es).KFinite →ₗ[ℂ] J} (hq0 : q ≠ 0)
    (hq : IsComplexStandardIntertwining n σ τ es q)
    (h : IsInducedGKConstituent (fun i => complexStandardModuleBlock (B.size i) (ds i))
      (fun i => (v i : ℂ)) σ τ) :
    complexParameterSquareSum es 0 ≤ ∑ i, complexParameterSquareSum (ds i) (v i) := by
  let union := twistedParameterUnion (fun v x => characterOfParams x.weight (x.exponent + v)) ds v
  let fs := union.mergeSort complexLanglandsLE
  have hperm : fs.Perm union := List.mergeSort_perm _ _
  have hur : union.length = n := length_twistedParameterUnion _ ds hr v
  have hfr : fs.length = n := hperm.length_eq.trans hur
  have hstd := (complexStandardGKConstituent_iff_induced hstages ds hr v).mpr h
  have hf := complexStandardGKConstituent_perm hirr hperm.symm hur hstd
  obtain ⟨W, hW, p, hp⟩ := isOperatorConstituent_iff_exists_isGKSubquotientMap.mp hf
  have hle := (complexLanglandsConstituentShiftedSquares hdom hfr her
    (isComplexLanglandsOrdered_mergeSort union) heo hGK hirr hadm hW hp hq0 hq 0).1
  rwa [complexParameterSquareSum_of_perm hperm,
    complexParameterSquareSum_twistedParameterUnion] at hle

/-- In the complex case the ordered twisted union maps onto the irreducible
product, by induction in stages and comparison of Langlands exponents. -/
theorem complexProductParameter_of_induction
    (hstages : BlockInductionStagesAtZeroFor ℂ) (hkernel : BlockInductionKernelFor ℂ)
    (hquotient : BlockInductionQuotientFor ℂ) (hfinite : ComplexStandardFiniteLengthStatement)
    (hdom : ComplexLanglandsConstituentDominanceStatement.{0}) :
    ProductParameterFor ℂ complexParameterSystem complexCharacterTwist := by
  intro n b B δ v hb hδ hprod ds hds
  have hr (i) : (ds i).length = B.size i := (hds i).1
  have ho (i) : Langlands.Archimedean.IsComplexLanglandsOrdered (ds i) := (hds i).2.1
  let A : Blocks ℂ B := fun i => complexStandardModuleBlock (B.size i) (ds i)
  have hex (i) : ∃ a : coefficientIntertwiners (A i).gkRep (A i).gkLie (δ i).gkRep (δ i).gkLie,
      a.val ≠ 0 ∧ Function.Surjective a.val := by
    obtain ⟨p, hp0, hp⟩ := (hds i).2.2
    exact ⟨⟨p, mem_coefficientIntertwiners.mpr ⟨hp.map_rep, hp.map_lie⟩⟩,
      hp0, surjective_of_isComplexStandardIntertwining _ (hδ i).1 hp hp0⟩
  choose a ha0 ha using hex
  let union := twistedParameterUnion (fun v x => characterOfParams x.weight (x.exponent + v)) ds v
  let es := union.mergeSort complexLanglandsLE
  have hperm : es.Perm union := List.mergeSort_perm _ _
  have her : es.length = n :=
    hperm.length_eq.trans (length_twistedParameterUnion _ ds hr v)
  have heo : Langlands.Archimedean.IsComplexLanglandsOrdered es :=
    isComplexLanglandsOrdered_mergeSort union
  obtain ⟨J, iJ, mJ, σ, τ, hGK, hadm, hirr, q, hq, hqK, hqL⟩ :=
    complexStandardModuleBlock_exists_irreducibleQuotient her (hfinite n es her).2
  have hnt : Nontrivial J := hirr.1
  have hq0 := LinearMap.ne_zero_of_surjective hq
  have hqs := isComplexStandardIntertwining_of_map_actions q hqK hqL
  have hc := complexStandardGKConstituent_perm hirr hperm her
    (isGKConstituent_of_surjective q hq hqK hqL)
  have hA := (complexStandardGKConstituent_iff_induced hstages ds hr v).mp hc
  have hf (i) := hfinite (B.size i) (ds i) (hr i)
  have hc' : IsInducedGKConstituent δ (fun i => (v i : ℂ)) σ τ := by
    refine inducedGKConstituent_of_cover_exclusion hkernel hquotient a ha
      (fun i => (hf i).1) (fun i => (hf i).2) hirr ?_ hA
    intro j U W hW hUW
    obtain ⟨hWGK, hWadm, fsj, hfr, hfo, p, hp0, hp, hps⟩ :=
      complexStandardModuleBlock_simpleQuotient
        (isComplexGKModule_complexStandardModule (B.size j) (ds j))
        (PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ (B.size j)
          (complexPositionCharacter (ds j))) hUW
    have hlt := (complexLanglandsConstituentShiftedSquares hdom (hr j) hfr (ho j) hfo hWGK
      (isIrreducibleGKModule_stableQuotient_of_covBy hUW) hWadm W.prop
      (isGKSubquotientMap_stableQuotient U W) hp0 hps (v j)).2
        (ne_top_of_le_ker_ne_zero hW (ha0 j))
    refine ⟨complexStandardModuleBlock (B.size j) fsj, p, hp, ?_⟩
    let fs := Function.update ds j fsj
    have hfs (i) : (fs i).length = B.size i := by
      by_cases hi : i = j
      · subst i
        simpa only [fs, Function.update_self] using hfr
      · simpa only [fs, Function.update_of_ne hi] using hr i
    intro h
    have h' : IsInducedGKConstituent (fun i => complexStandardModuleBlock (B.size i) (fs i))
        (fun i => (v i : ℂ)) σ τ := by
      rwa [map_update (fun i => complexStandardModuleBlock (B.size i)) ds j fsj]
    have hle := complexParameterSquareSum_le_of_induced_constituent hstages hdom
      hfs v hGK hirr hadm her heo hq0 hqs h'
    have hsum : ∑ i, complexParameterSquareSum (fs i) (v i) <
        ∑ i, complexParameterSquareSum (ds i) (v i) :=
      sum_update_lt (f := fun i d => complexParameterSquareSum d (v i)) hlt
    rw [complexParameterSquareSum_of_perm hperm,
      complexParameterSquareSum_twistedParameterUnion] at hle
    exact (not_lt_of_ge hle) hsum
  obtain ⟨e, heK, heL⟩ := exists_linearEquiv_of_product_constituent hprod hb.1 hirr hc'
  let p : (complexStandardModuleBlock n es).KFinite →ₗ[ℂ] b.KFinite := e.toLinearMap.comp q
  have hbnt : Nontrivial b.KFinite := hb.1.1
  have hp0 : p ≠ 0 := LinearMap.ne_zero_of_surjective (e.surjective.comp hq)
  have hp : IsComplexStandardIntertwining n b.gkRep b.gkLie es p := by
    apply isComplexStandardIntertwining_of_map_actions p
    · intro k x
      change e (q (complexStandardRep n es k x)) = b.gkRep k (e (q x))
      rw [hqK, heK]
    · intro X x
      change e (q (complexStandardLie n es X x)) = b.gkLie X (e (q x))
      rw [hqL, heL]
  refine ⟨⟨es, her, heo, p, hp0, hp⟩, ?_⟩
  intro fs hfs
  obtain ⟨hfr, hfo, p', hp'0, hp'⟩ := hfs
  have hbGK := isComplexGKModule_kFinite b.space b.smooth
    (fun k _ f hf => b.translate k f hf) b.derivative
  exact (complexLanglandsQuotientUnique n b.KFinite b.gkRep b.gkLie fs es p' p hbGK hb.1 hb.2
    hfr her hfo heo hp'0 hp' hp0 hp).trans hperm

end Complex

/-- Induction in stages, exactness, finite length and the Langlands comparison
theorems give the parameter of an irreducible archimedean product. -/
theorem productParameter_of_induction
    (hstagesR : BlockInductionStagesAtZeroFor ℝ) (hstagesC : BlockInductionStagesAtZeroFor ℂ)
    (hkernelR : BlockInductionKernelFor ℝ) (hkernelC : BlockInductionKernelFor ℂ)
    (hquotientR : BlockInductionQuotientFor ℝ) (hquotientC : BlockInductionQuotientFor ℂ)
    (hfinite : ComplexStandardFiniteLengthStatement)
    (hdom : ComplexLanglandsConstituentDominanceStatement.{0}) :
    ProductParameterStatement :=
  ⟨realProductParameter_of_induction hstagesR hkernelR hquotientR,
    complexProductParameter_of_induction hstagesC hkernelC hquotientC hfinite hdom⟩

/-- The Langlands parameter of an irreducible archimedean product is the
union of the twisted parameters of its factors, up to permutation. -/
theorem productParameter : ProductParameterStatement := by
  obtain ⟨⟨hkernelR, hquotientR⟩, ⟨hkernelC, hquotientC⟩⟩ := blockInductionSubquotient
  exact productParameter_of_induction
    (blockInductionStagesAtZero LeviTensor.realCompactFactor)
    (blockInductionStagesAtZero LeviTensor.complexCompactFactor)
    hkernelR hkernelC hquotientR hquotientC
    complexStandardFiniteLength complexLanglandsConstituentDominance

end Langlands.NormalizedIntertwining.Archimedean

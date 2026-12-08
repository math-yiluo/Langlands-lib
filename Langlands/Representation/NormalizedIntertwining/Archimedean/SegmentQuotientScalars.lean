import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientChamber
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement

/-! # Normalizing factors for archimedean segment quotients -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock)

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem segmentInversion_prod {m : ℕ} (n k : Fin m → ℕ)
    (τ : Equiv.Perm (Fin m)) {M : Type*} [CommMonoid M]
    (f : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) → M) :
    ∏ ab ∈ permutationInversions _ (refinedPermutation _ (segmentRefinement n k) τ), f ab =
      ∏ ij ∈ permutationInversions m τ, ∏ a : Fin (k ij.1 + 1), ∏ b : Fin (k ij.2 + 1),
        f (segmentPosition k ⟨ij.1, a⟩, segmentPosition k ⟨ij.2, b⟩) := by
  let e := refinedInversionEquiv (segmentBlockShape n k) (segmentRefinement n k) τ
  rw [← Finset.prod_coe_sort (permutationInversions _
    (refinedPermutation (segmentBlockShape n k) (segmentRefinement n k) τ)),
    ← Finset.prod_coe_sort (permutationInversions m τ)]
  refine (Fintype.prod_equiv e (fun q => f (e q).val) (fun ab => f ab.val)
    (fun _ => rfl)).symm.trans ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

private def pairLProduct {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (z : ℂ) (t : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (z + t ij.1 - t ij.2)

private def epsilonProduct {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (c : Fˣ) (t : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) c (t ij.1 - t ij.2) : ℂ)

private theorem denominator_eq_pairL_mul_epsilon {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (c : Fˣ) (t : Fin m → ℂ) :
    normalizingDenominator S σ ds c t =
      pairLProduct σ ds 0 t * epsilonProduct σ ds c t := by
  simp only [normalizingDenominator, pairLProduct, epsilonProduct, zero_add,
    Finset.prod_mul_distrib]

private theorem epsilonProduct_ne_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (c : Fˣ) (t : Fin m → ℂ) :
    epsilonProduct σ ds c t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

private theorem epsilonProduct_comp_differentiable {m r : ℕ} (σ : Equiv.Perm (Fin r))
    (ds : Fin r → List S.Param) (c : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (lam : (Fin m → ℂ) → Fin r → ℂ)
    (hlam : ∀ j, Differentiable ℂ (fun t => lam t j)) :
    Differentiable ℂ (fun t => epsilonProduct σ ds c (lam t)) := by
  intro t
  let f := fun (ij : Fin r × Fin r) (s : Fin m → ℂ) =>
    (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) c (lam s ij.1 - lam s ij.2) : ℂ)
  have hf (ij : Fin r × Fin r) : Differentiable ℂ (f ij) :=
    (hε _ _).comp ((hlam ij.1).sub (hlam ij.2))
  exact (HasFDerivAt.finsetProd (g' := fun ij => fderiv ℂ (f ij) t)
    fun ij _ => (hf ij t).hasFDerivAt).differentiableAt

private theorem exists_epsilon_ratio {m r : ℕ} (τ : Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin r)) (ds : Fin m → List S.Param) (es : Fin r → List S.Param)
    (c : Fˣ) (lam : (Fin m → ℂ) → Fin r → ℂ)
    (hlam : ∀ j, Differentiable ℂ (fun t => lam t j))
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ z t, pairLProduct τ ds z t = pairLProduct σ es z (lam t)) :
    ∃ u : (Fin m → ℂ) → ℂ, Differentiable ℂ u ∧ (∀ t, u t ≠ 0) ∧
      (∀ t, normalizingNumerator S τ ds t = normalizingNumerator S σ es (lam t)) ∧
      ∀ t, normalizingDenominator S σ es c (lam t) = u t * normalizingDenominator S τ ds c t := by
  let u := fun t => epsilonProduct σ es c (lam t) / epsilonProduct τ ds c t
  have hd := epsilonProduct_comp_differentiable τ ds c hε id differentiable_apply
  refine ⟨u, ?_, fun t =>
      div_ne_zero (epsilonProduct_ne_zero σ es c (lam t)) (epsilonProduct_ne_zero τ ds c t),
    hL 1, ?_⟩
  · intro t
    rw [show u = (fun s => epsilonProduct σ es c (lam s)) *
        (fun s => (epsilonProduct τ ds c s)⁻¹) from
      funext fun s => div_eq_mul_inv _ _]
    have hi := (differentiableAt_inv (epsilonProduct_ne_zero τ ds c t)).comp t (hd t)
    exact (epsilonProduct_comp_differentiable σ es c hε lam hlam t).mul hi
  · intro t
    rw [denominator_eq_pairL_mul_epsilon, denominator_eq_pairL_mul_epsilon, hL 0 t]
    dsimp only [u]
    rw [mul_comm (pairLProduct σ es 0 (lam t)) (epsilonProduct τ ds c t), ← mul_assoc,
      div_mul_cancel₀ _ (epsilonProduct_ne_zero τ ds c t), mul_comm]

private def pairKernelProduct {α : Type} (L : α → α → ℂ → ℂ)
    (xs ys : List α) (z : ℂ) : ℂ :=
  (xs.map fun p => (ys.map fun q => L p q z).prod).prod

private theorem pairKernelProduct_eq_prod_ofFn {α : Type} (L : α → α → ℂ → ℂ)
    {a b : ℕ} (p : Fin a → α) (q : Fin b → α) {xs ys : List α}
    (hx : xs.Perm (List.ofFn p)) (hy : ys.Perm (List.ofFn q)) (z : ℂ) :
    pairKernelProduct L xs ys z = ∏ i, ∏ j, L (p i) (q j) z := by
  unfold pairKernelProduct
  rw [(hx.map _).prod_eq, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (ys.map fun y => L (p i) y z).prod = _
  rw [(hy.map _).prod_eq, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem pairLProduct_segmentRefinement {m : ℕ} (n k : Fin m → ℕ)
    (τ : Equiv.Perm (Fin m)) (p : Fin m → S.Param)
    (v : ∀ i, Fin (k i + 1) → ℝ) (tw : ℝ → S.Param → S.Param)
    (L : S.Param → S.Param → ℂ → ℂ)
    (hL : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct L xs ys z)
    (htw : ∀ a b x y z, L (tw a x) (tw b y) z = L x y (z + (a : ℂ) - b))
    (ds : Fin m → List S.Param) (es : Fin (∑ i, (k i + 1)) → List S.Param)
    (hd : ∀ i, (ds i).Perm (List.ofFn fun a => tw (v i a) (p i)))
    (he : ∀ i a, es (segmentPosition k ⟨i, a⟩) = [p i])
    (lam : (Fin m → ℂ) → Fin (∑ i, (k i + 1)) → ℂ)
    (hlam : ∀ t i a, lam t (segmentPosition k ⟨i, a⟩) = t i + (v i a : ℂ))
    (z : ℂ) (t : Fin m → ℂ) :
    pairLProduct τ ds z t =
      pairLProduct (refinedPermutation _ (segmentRefinement n k) τ) es z (lam t) := by
  unfold pairLProduct
  rw [segmentInversion_prod n k τ (fun ij =>
    (S.pairL (es ij.1) ((es ij.2).map S.dual)).denominator (z + lam t ij.1 - lam t ij.2))]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [hL, pairKernelProduct_eq_prod_ofFn _ _ _ (hd ij.1) (hd ij.2)]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  rw [htw, he ij.1 a, he ij.2 b, hL, hlam t ij.1 a, hlam t ij.2 b]
  simp only [pairKernelProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  ring

private theorem scalarComparison_of_parameters {m : ℕ} (c : Fˣ) (n k : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1)) (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (p : Fin m → S.Param) (tw : ℝ → S.Param → S.Param) (L : S.Param → S.Param → ℂ → ℂ)
    (hL : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct L xs ys z)
    (htw : ∀ a b x y z, L (tw a x) (tw b y) z = L x y (z + (a : ℂ) - b))
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hd : ∀ i ds, S.IsParameter (J i) ds →
      ds.Perm (List.ofFn fun a : Fin (k i + 1) => tw (x i + k i - (a : ℕ)) (p i)))
    (he : ∀ i es, S.IsParameter (π i) es → es = [p i]) :
    SegmentQuotientScalarComparison F S c n k π x J τ w' := by
  dsimp only [SegmentQuotientScalarComparison]
  intro ds es hds hes
  have hcoarse (i : Fin m) :
      (ds i).Perm (List.ofFn fun a => tw (reversedSegmentOffset k x i a) (p i)) := by
    have hrev : (List.ofFn fun a => tw (reversedSegmentOffset k x i a) (p i)) =
        (List.ofFn fun a : Fin (k i + 1) => tw (x i + k i - (a : ℕ)) (p i)).reverse := by
      simpa only [reversedSegmentOffset, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]
        using LeviTensor.ofFn_revPerm (fun a : Fin (k i + 1) => tw (x i + k i - (a : ℕ)) (p i))
    rw [hrev]
    exact (hd i (ds i) (hds i)).trans (List.reverse_perm _).symm
  have hfine (i : Fin m) (a : Fin (k i + 1)) : es (segmentPosition k ⟨i, a⟩) = [p i] := by
    apply he i
    have h := hes (segmentPosition k ⟨i, a⟩)
    change S.IsParameter
      (π ((segmentPosition k).symm
        ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, a⟩))))).1)
      (es (segmentPosition k ⟨i, a⟩)) at h
    rw [reversedSegment_reindex k w' i a, (segmentPosition k).symm_apply_apply] at h
    exact h
  refine exists_epsilon_ratio τ _ ds es c _ ?_ hε ?_
  · intro j
    obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
    change Differentiable ℂ
      (fun t => reversedQuotientSegmentParameter n k x w' t (segmentPosition k ⟨i, a⟩))
    simp_rw [reversedQuotientSegmentParameter_apply n k x w']
    exact (differentiable_apply i).add (differentiable_const _)
  · exact pairLProduct_segmentRefinement n k τ p (reversedSegmentOffset k x) tw L hL htw
      ds es hcoarse hfine _ (reversedQuotientSegmentParameter_apply n k x w')

private theorem prod_map_flatMap {α β M : Type*} [Monoid M]
    (xs : List α) (bs : α → List β) (f : β → M) :
    ((xs.flatMap bs).map f).prod = (xs.map fun p => ((bs p).map f).prod).prod := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

private def realKernel (p q : RealBlock) (z : ℂ) : ℂ :=
  ((p.tensor (dualBlock q)).map fun d => d.lFactor.denominator z).prod

private theorem realPairDenominator_eq (xs ys : List RealBlock) (z : ℂ) :
    (realParameterSystem.pairL xs (ys.map realParameterSystem.dual)).denominator z =
      pairKernelProduct realKernel xs ys z := by
  change (realPairLFactor xs (ys.map dualBlock)).denominator z = _
  simp only [realPairLFactor, denominator_realLFactor, realPairBlocks, prod_map_flatMap,
    List.flatMap_map, pairKernelProduct, realKernel]

private theorem realKernel_twist (a b : ℝ) (p q : RealBlock) (z : ℂ) :
    realKernel (RealComplexTwist.realBlockComplexTwist (a : ℂ) p)
      (RealComplexTwist.realBlockComplexTwist (b : ℂ) q) z =
        realKernel p q (z + (a : ℂ) - b) := by
  cases p <;> cases q <;>
    simp only [realKernel, RealComplexTwist.realBlockComplexTwist, dualBlock, RealBlock.tensor,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, RealBlock.lFactor,
      RealCharacterData.lFactor, ComplexCharacterData.realInducedLFactor,
      ComplexCharacterData.lFactor, realTateL, complexTateL, ReciprocalEntire.denominator_shift,
      RealCharacterData.mul, ComplexCharacterData.twistReal, ComplexCharacterData.mul,
      ComplexCharacterData.conj, RealCharacterData.inverse, ComplexCharacterData.inverse,
      RealJacquetFrobenius.charData, characterOfParams] <;> ring_nf

private def complexKernel (p q : ComplexCharacterData) (z : ℂ) : ℂ :=
  (p.mul q.inverse).lFactor.denominator z

private theorem complexPairDenominator_eq (xs ys : List ComplexCharacterData) (z : ℂ) :
    (complexParameterSystem.pairL xs (ys.map complexParameterSystem.dual)).denominator z =
      pairKernelProduct complexKernel xs ys z := by
  change (complexPairLFactor xs (ys.map ComplexCharacterData.inverse)).denominator z = _
  simp only [complexPairLFactor, denominator_complexLFactor, complexPairBlocks, prod_map_flatMap,
    List.map_map, pairKernelProduct, complexKernel]
  rfl

private theorem complexKernel_twist (a b : ℝ) (p q : ComplexCharacterData) (z : ℂ) :
    complexKernel (characterOfParams p.weight (p.exponent + (a : ℂ)))
      (characterOfParams q.weight (q.exponent + (b : ℂ))) z =
        complexKernel p q (z + (a : ℂ) - b) := by
  simp only [complexKernel, ComplexCharacterData.lFactor, complexTateL,
    ReciprocalEntire.denominator_shift, ComplexCharacterData.mul, ComplexCharacterData.inverse,
    characterOfParams]
  ring_nf

private theorem exists_discreteParameter {d : ℕ} {π : Block F d}
    (h : ∃ t : ℝ, IsDiscreteSeriesBlock S π t) :
    ∃ p : S.Param, S.IsParameter π [p] ∧ S.IsDiscrete p := by
  obtain ⟨_, p, hp, hd, _⟩ := h
  exact ⟨p, hp, hd⟩

private theorem realLanglandsParameter_perm_of_unique (hu : RealLanglandsQuotientUniqueStatement.{0})
    {n : ℕ} {b : Block ℝ n} (hb : b.IsIrreducibleAdmissible) {ds es : List RealBlock}
    (hd : IsRealLanglandsParameter b ds) (he : IsRealLanglandsParameter b es) :
    ds.Perm es := by
  obtain ⟨hdn, hdo, hdp, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, hep, E, hE0, hE⟩ := he
  exact hu n b.KFinite b.gkRep b.gkLie ds es A E
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hdn hen hdo heo hdp hep hA0 hA hE0 hE

/-- Real scalar comparison for discrete-series segment quotients, using uniqueness of
real Langlands quotient parameters. -/
theorem realSegmentQuotientScalarComparison (hu : RealLanglandsQuotientUniqueStatement.{0})
    {m : ℕ} (c : ℝˣ) (n k : Fin m → ℕ) (π : ∀ i, Block ℝ (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ,
      IsDiscreteSeriesBlock realParameterSystem (π i) t)
    (x : Fin m → ℝ) (J : Blocks ℝ (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    SegmentQuotientScalarComparison ℝ realParameterSystem c n k π x J τ w' := by
  choose p hp hunit using fun i => exists_discreteParameter (hπ i).2
  refine scalarComparison_of_parameters c n k π x J τ w' p
    (fun a => RealComplexTwist.realBlockComplexTwist (a : ℂ))
    realKernel realPairDenominator_eq realKernel_twist (realPairEpsilon_differentiable c) ?_ ?_
  · intro i ds hds
    exact realLanglandsParameter_perm_of_unique hu (hJ i).1 hds
      (isRealLanglandsParameter_segmentQuotient (hπ i).1 (hp i) (hunit i) (hJ i))
  · intro i es hes
    have hperm := realLanglandsParameter_perm_of_tempered (hπ i).1 (hp i) hes
      (fun q hq => (congrArg realBlockExponent (List.mem_singleton.mp hq)).trans (hunit i).1)
    simpa using hperm.symm

/-- Complex scalar comparison for discrete-series segment quotients. -/
theorem complexSegmentQuotientScalarComparison {m : ℕ} (c : ℂˣ) (n k : Fin m → ℕ)
    (π : ∀ i, Block ℂ (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ,
      IsDiscreteSeriesBlock complexParameterSystem (π i) t)
    (x : Fin m → ℝ) (J : Blocks ℂ (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    SegmentQuotientScalarComparison ℂ complexParameterSystem c n k π x J τ w' := by
  choose p hp hunit using fun i => exists_discreteParameter (hπ i).2
  refine scalarComparison_of_parameters c n k π x J τ w' p
    (fun a d => characterOfParams d.weight (d.exponent + (a : ℂ)))
    complexKernel complexPairDenominator_eq complexKernel_twist
      (complexPairEpsilon_differentiable c) ?_ ?_
  · intro i ds hds
    exact complexLanglandsParameter_perm (hJ i).1 hds
      (isComplexLanglandsParameter_segmentQuotient (hπ i).1 (hp i) (hunit i) (hJ i))
  · intro i es hes
    simpa using complexLanglandsParameter_perm (hπ i).1 hes (hp i)

end Langlands.NormalizedIntertwining.Archimedean

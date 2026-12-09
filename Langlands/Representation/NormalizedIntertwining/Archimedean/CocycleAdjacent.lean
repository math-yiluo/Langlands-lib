import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPlancherel
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleMeasure
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleSigns
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-! # The adjacent inverse law and the opposite Plancherel scalar -/

open Set MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

private def identityPresentationOfEq (π : Blocks F B) (w : Equiv.Perm (Fin B.length))
    (hw : w = 1) : PermutationPresentation π w := by
  subst w
  exact identityPresentation π

private theorem identityPresentation_regular (w : Equiv.Perm (Fin B.length)) (hw : w = 1)
    (s : Fin B.length → ℂ) : (identityPresentationOfEq π w hw).IsRegularAt s := by
  subst w
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

private theorem identityPresentation_value (w : Equiv.Perm (Fin B.length)) (hw : w = 1)
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    (((identityPresentationOfEq π w hw).value s).1 f).1 = f.1 := by
  subst w
  change (((1 : ℂ)⁻¹ • (LinearMap.id : inducedKFinite π s →ₗ[ℂ] inducedKFinite π s)) f).1 = f.1
  simp

/-- For opposite adjacent operators, a scalar comparison with the identity
continues from a nonempty open set to every common regular parameter. -/
theorem adjacent_scalar_comp_of_nonempty_open {k k' : Fin B.length}
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    {P : PermutationPresentation π (simpleReflection k k')}
    {Q : PermutationPresentation (permutedBlocks (simpleReflection k k') π)
      (simpleReflection k k')}
    {a b : (Fin B.length → ℂ) → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hopen : ∃ W : Set (Fin B.length → ℂ), IsOpen W ∧ W.Nonempty ∧
      ∀ s ∈ W, P.IsRegularAt s ∧ Q.IsRegularAt (permutedParameter (simpleReflection k k') s) ∧
        ∀ (f : inducedKFinite π s) (g : GeneralLinear N F),
          a s * ((Q.value (permutedParameter (simpleReflection k k') s)).1
            ((P.value s).1 f)).1 g = b s * f.1 g) :
    ∀ s, P.IsRegularAt s → Q.IsRegularAt (permutedParameter (simpleReflection k k') s) →
      ∀ (f : inducedKFinite π s) (g : GeneralLinear N F),
        a s * ((Q.value (permutedParameter (simpleReflection k k') s)).1
          ((P.value s).1 f)).1 g = b s * f.1 g := by
  let r := simpleReflection k k'
  have hr : r * r = 1 := by simp [r, simpleReflection]
  let R := identityPresentationOfEq π (r * r) hr
  have hR (s) : R.IsRegularAt s := identityPresentation_regular (r * r) hr s
  have hval (s) (f : inducedKFinite π s) : ((R.value s).1 f).1 = f.1 :=
    identityPresentation_value (r * r) hr s f
  have hrDiff : Differentiable ℂ (permutedParameter (B := B) r) :=
    differentiable_pi.2 fun i => differentiable_apply (r.symm i)
  have hcomp := weighted_comp_of_nonempty_open (P := P) (Q := Q) (R := R) hadm
    (ha.mul R.den_differentiable) (hb.mul (P.den_differentiable.mul
      (Q.den_differentiable.comp hrDiff))) (by
      obtain ⟨W, hWo, hWne, hW⟩ := hopen
      refine ⟨W, hWo, hWne, fun s hs => ?_⟩
      obtain ⟨hPs, hQs, h⟩ := hW s hs
      apply (weighted_value_comp_iff_cleared hPs hQs (hR s) (a s) (b s)).mp
      ext f : 1
      apply Subtype.ext
      funext g
      change a s * ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 g =
        b s * ((R.value s).1 f).1 g
      rw [hval s f]
      exact h f g)
  intro s hPs hQs f g
  have h := (weighted_value_comp_iff_cleared hPs hQs (hR s) (a s) (b s)).mpr (hcomp s)
  have hv := congrFun (congrArg Subtype.val (LinearMap.congr_fun h f)) g
  change a s * ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 g =
    b s * ((R.value s).1 f).1 g at hv
  rwa [hval s f] at hv

private theorem adjacent_inverse_of_open {k k' : Fin B.length}
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    {P : PermutationPresentation π (simpleReflection k k')}
    {Q : PermutationPresentation (permutedBlocks (simpleReflection k k') π)
      (simpleReflection k k')}
    (hopen : ∃ W : Set (Fin B.length → ℂ), IsOpen W ∧ W.Nonempty ∧
      ∀ s ∈ W, P.IsRegularAt s ∧ Q.IsRegularAt (permutedParameter (simpleReflection k k') s) ∧
        ∀ (f : inducedKFinite π s) (g : GeneralLinear N F),
          ((Q.value (permutedParameter (simpleReflection k k') s)).1 ((P.value s).1 f)).1 g =
            f.1 g) :
    ∀ s, P.IsRegularAt s → Q.IsRegularAt (permutedParameter (simpleReflection k k') s) →
      ∀ f : inducedKFinite π s,
        ((Q.value (permutedParameter (simpleReflection k k') s)).1 ((P.value s).1 f)).1 = f.1 := by
  have h := adjacent_scalar_comp_of_nonempty_open (P := P) (Q := Q) hadm
    (differentiable_const (1 : ℂ)) (differentiable_const (1 : ℂ)) (by
      simpa only [one_mul] using hopen)
  intro s hPs hQs f
  exact funext fun g => by simpa only [one_mul] using h s hPs hQs f g

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- The reciprocal pair factors give an entire opposite product. -/
theorem oppositeLProduct_differentiable (xs ys : List S.Param) (c : ℂ) :
    Differentiable ℂ (oppositeLProduct S xs ys c) :=
  ((S.pairL xs (ys.map S.dual)).entire.comp ((differentiable_const c).add differentiable_id)).mul
    ((S.pairL ys (xs.map S.dual)).entire.comp ((differentiable_const c).sub differentiable_id))

/-- The product of the epsilon factors for a swap and its opposite. -/
def oppositeEpsilonProduct (xs ys : List S.Param) (a : Fˣ) (z : ℂ) : ℂ :=
  (S.pairEpsilon xs (ys.map S.dual) a z : ℂ) *
    (S.pairEpsilon ys (xs.map S.dual) a (-z) : ℂ)

/-- The opposite integral calculation at each scaled additive character. -/
def ScaledAdjacentPlancherelFor (scale : Fˣ → ℝ≥0) : Prop :=
  ∀ a, AdjacentPlancherelAt S a (scale a)

/-- For one family and one adjacent pair, the Plancherel comparison for the
standard measure gives the comparison for a positive coordinate rescaling of
that measure. -/
theorem adjacentPlancherelLocal_of_standard {a : Fˣ} {sc : ℝ≥0} (hsc : sc ≠ 0)
    (hmeasure : (S.selfDualMeasure a).measure = (sc : ℝ≥0∞) • (S.selfDualMeasure 1).measure)
    {k k' : Fin B.length} (hk : k.val + 1 = k'.val)
    (hstandard : AdjacentPlancherelLocal S 1 1 π k k') :
    AdjacentPlancherelLocal S a sc π k k' := by
  let r := simpleReflection k k'
  intro ds hds P Q hP hQ s hs ht f g
  obtain ⟨U, hUden, hU, hUval⟩ := exists_rescaled_unnormalizedPresentation hsc hmeasure hP
  obtain ⟨V, hVden, hV, hVval⟩ := exists_rescaled_unnormalizedPresentation hsc hmeasure hQ
  have hsU : U.IsRegularAt s := by simpa only [MeromorphicFamily.IsRegularAt, hUden] using hs
  have htV : V.IsRegularAt (permutedParameter r s) := by
    simpa only [MeromorphicFamily.IsRegularAt, hVden] using ht
  have hcard : Fintype.card (InversionCoordinates (permutedShape B r) r) =
      B.size k * B.size k' := by
    rw [card_inversionCoordinates_simpleReflection (B := permutedShape B r) hk]
    change B.size ((Equiv.swap k k')⁻¹ k) * B.size ((Equiv.swap k k')⁻¹ k') = _
    rw [Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.mul_comm]
  let l := (sc : ℂ) ^ (B.size k * B.size k')
  have hl : l ≠ 0 := pow_ne_zero _ (by exact_mod_cast hsc)
  have hUval' : (U.value s).1 = l⁻¹ • (P.value s).1 := by
    rw [hUval, card_inversionCoordinates_simpleReflection hk]
  have hVval' : (V.value (permutedParameter r s)).1 = l⁻¹ • (Q.value (permutedParameter r s)).1 := by
    rw [hVval, hcard]
  have hval :
      ((V.value (permutedParameter r s)).1 ((U.value s).1 f)).1 g =
        (l ^ 2)⁻¹ * ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 g := by
    rw [hUval', hVval', LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    change l⁻¹ * (l⁻¹ * _) = _
    rw [← mul_assoc, ← pow_two, inv_pow]
  have h := hstandard ds hds U V hU hV s hsU htV f g
  dsimp only at h ⊢
  rw [hval] at h
  simp only [NNReal.coe_one, Complex.ofReal_one, one_pow, mul_one] at h
  have heq := congrArg (fun w : ℂ => l ^ 2 * w) h
  rw [mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero 2 hl)] at heq
  rw [← pow_mul, mul_comm 2 (B.size k * B.size k'), pow_mul]
  exact heq.trans ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)

/-- The Plancherel comparison for the standard measure gives the comparison
for every positive coordinate rescaling of that measure. -/
theorem scaledAdjacentPlancherel_of_standard (scale : Fˣ → ℝ≥0)
    (hscale : ∀ a, scale a ≠ 0)
    (hmeasure : ∀ a,
      (S.selfDualMeasure a).measure = (scale a : ℝ≥0∞) • (S.selfDualMeasure 1).measure)
    (hstandard : AdjacentPlancherelAt S 1 1) :
    ScaledAdjacentPlancherelFor S scale := by
  intro a N B π hπ k k' hk
  exact adjacentPlancherelLocal_of_standard S (hscale a) (hmeasure a) hk
    (hstandard N B π hπ k k' hk)

open Langlands.Global.RankinSelbergGlobal Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean

/-- For the complex self-dual measures, only the standard character is needed
in the opposite integral comparison. -/
theorem complex_scaledAdjacentPlancherel_of_standard
    (hstandard : AdjacentPlancherelAt complexParameterSystem 1 1) :
    ScaledAdjacentPlancherelFor complexParameterSystem fun a => ‖(a : ℂ)‖₊ := by
  apply scaledAdjacentPlancherel_of_standard complexParameterSystem _ _ _ hstandard
  · intro a
    exact (nnnorm_pos.mpr a.ne_zero).ne'
  · intro a
    change (ArchimedeanLocal.complexSelfDualMeasure a).measure =
      (‖(a : ℂ)‖₊ : ℝ≥0∞) • (ArchimedeanLocal.complexSelfDualMeasure 1).measure
    simp only [ArchimedeanLocal.complexSelfDualMeasure, complexScaledMeasure, Units.val_one,
      nnnorm_one, AdditiveHaarMeasure.scale_one, AdditiveHaarMeasure.scale_measure,
      Measure.coe_nnreal_smul]

/-- The real self-dual measure for `a` is `|a|^½` times the one for `1`. -/
theorem real_selfDualMeasure_measure (a : ℝˣ) :
    (realParameterSystem.selfDualMeasure a).measure =
      (NNReal.sqrt ‖(a : ℝ)‖₊ : ℝ≥0∞) • (realParameterSystem.selfDualMeasure 1).measure := by
  change (ArchimedeanLocal.realSelfDualMeasure a).measure =
    (NNReal.sqrt ‖(a : ℝ)‖₊ : ℝ≥0∞) • (ArchimedeanLocal.realSelfDualMeasure 1).measure
  simp only [ArchimedeanLocal.realSelfDualMeasure, realScaledMeasure, Units.val_one,
    nnnorm_one, NNReal.sqrt_one, AdditiveHaarMeasure.scale_one, AdditiveHaarMeasure.scale_measure,
    Measure.coe_nnreal_smul]

/-- The real self-dual measure for the standard character is Lebesgue measure. -/
theorem real_selfDualMeasure_one : realParameterSystem.selfDualMeasure 1 = realStandardMeasure := by
  apply AdditiveHaarMeasure.ext
  change (ArchimedeanLocal.realSelfDualMeasure 1).measure = _
  simp only [ArchimedeanLocal.realSelfDualMeasure, realScaledMeasure, Units.val_one,
    nnnorm_one, NNReal.sqrt_one, AdditiveHaarMeasure.scale_one]

/-- For the real self-dual measures, only the standard character is needed in
the opposite integral comparison. -/
theorem real_scaledAdjacentPlancherel_of_standard
    (hstandard : AdjacentPlancherelAt realParameterSystem 1 1) :
    ScaledAdjacentPlancherelFor realParameterSystem fun a => NNReal.sqrt ‖(a : ℝ)‖₊ := by
  apply scaledAdjacentPlancherel_of_standard realParameterSystem _ _ real_selfDualMeasure_measure
    hstandard
  intro a
  exact (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)).ne'

/-- The scalar factors are independent of the choices of Langlands parameters. -/
def NormalizingFactorsIndependentFor : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {π : Blocks F B}, (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ {ds es}, IsBlockParameters S π ds → IsBlockParameters S π es →
      ∀ (σ : Equiv.Perm (Fin B.length)) (a : Fˣ) (s : Fin B.length → ℂ),
        normalizingNumerator S σ ds s = normalizingNumerator S σ es s ∧
        normalizingDenominator S σ ds a s = normalizingDenominator S σ es a s

/-- The normalized adjacent inverse law for one family of blocks and one adjacent
pair. -/
def NormalizedAdjacentInverseAt (a : Fˣ) (π : Blocks F B) (k k' : Fin B.length) : Prop :=
  let r := simpleReflection k k'
  ∀ (P : PermutationPresentation π r) (Q : PermutationPresentation (permutedBlocks r π) r),
    IsNormalizedPresentation S a r π P →
    IsNormalizedPresentation S a (B := permutedShape B r) r (permutedBlocks r π) Q →
    ∀ s, P.IsRegularAt s → Q.IsRegularAt (permutedParameter r s) →
      ∀ f : inducedKFinite π s,
        ((Q.value (permutedParameter r s)).1 ((P.value s).1 f)).1 = f.1

/-- For one family and one adjacent pair, the opposite Plancherel scalar gives
the normalized adjacent inverse, provided the normalizing factors of the
permuted family do not depend on its choice of parameters and the signed
Weyl-square action matches the epsilon and measure factors. -/
theorem normalizedAdjacentInverseAt_of_plancherel {a : Fˣ} {sc : ℝ≥0} {k k' : Fin B.length}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hk : k.val + 1 = k'.val)
    (hL : AdjacentPlancherelLocal S a sc π k k')
    (hparams : ∀ ds es, IsBlockParameters S π ds →
      IsBlockParameters S (permutedBlocks (simpleReflection k k') π) es → ∀ t,
        normalizingNumerator S (simpleReflection k k') es t =
          normalizingNumerator S (simpleReflection k k') (ds ∘ (simpleReflection k k').symm) t ∧
        normalizingDenominator S (simpleReflection k k') es a t =
          normalizingDenominator S (simpleReflection k k')
            (ds ∘ (simpleReflection k k').symm) a t)
    (hcenter : ∀ ds, IsBlockParameters S π ds →
      ∀ s (f : inducedKFinite π s) (g : GeneralLinear N F),
        (oppositeEpsilonProduct S (ds k) (ds k') a (s k - s k') *
          ((sc : ℂ) ^ 2) ^ (B.size k * B.size k')) *
            f.1 (adjacentWeylSquare (F := F) k k' * g) = f.1 g) :
    NormalizedAdjacentInverseAt S a π k k' := by
  set r := simpleReflection k k' with hr
  change ∀ (P : PermutationPresentation π r) (Q : PermutationPresentation (permutedBlocks r π) r),
    IsNormalizedPresentation S a r π P → IsNormalizedPresentation S a (B := permutedShape B r) r
      (permutedBlocks r π) Q → _
  intro P Q hP hQ
  obtain ⟨ds, U, hds, hU, hP⟩ := hP
  obtain ⟨es, V, hes, hV, hQ⟩ := hQ
  let n₁ := normalizingNumerator S r ds
  let n₂ := normalizingNumerator S r es
  let d₁ := normalizingDenominator S r ds a
  let d₂ := normalizingDenominator S r es a
  let W₁ := {s | P.IsRegularAt s} ∩ ({s | U.IsRegularAt s} ∩ {s | n₁ s ≠ 0})
  let W₂ := {s | Q.IsRegularAt s} ∩ ({s | V.IsRegularAt s} ∩ {s | n₂ s ≠ 0})
  have hinter {A C : Set (Fin B.length → ℂ)} (hA : IsOpen A ∧ Dense A)
      (hC : IsOpen C ∧ Dense C) : IsOpen (A ∩ C) ∧ Dense (A ∩ C) :=
    ⟨hA.1.inter hC.1, hA.2.inter_of_isOpen_left hC.2 hA.1⟩
  have hW₁ : IsOpen W₁ ∧ Dense W₁ := hinter P.open_dense_regular
    (hinter U.open_dense_regular (normalizingNumerator_nonzero_open_dense S r ds))
  have hW₂ : IsOpen W₂ ∧ Dense W₂ := hinter Q.open_dense_regular
    (hinter V.open_dense_regular (normalizingNumerator_nonzero_open_dense S r es))
  let W := W₁ ∩ ((permutedParameter (B := B) r) ⁻¹' W₂)
  have hW : IsOpen W ∧ Dense W := hinter hW₁ (open_dense_preimage_permutedParameter r hW₂)
  apply adjacent_inverse_of_open (fun i => (hπ i).2)
  refine ⟨W, hW.1, hW.2.nonempty, fun s hs => ?_⟩
  let t := permutedParameter r s
  obtain ⟨⟨hPr, hUr, hn₁⟩, hQr, hVr, hn₂⟩ := hs
  change n₁ s ≠ 0 at hn₁
  change n₂ t ≠ 0 at hn₂
  refine ⟨hPr, hQr, fun f g => ?_⟩
  have eqP : n₁ s • (P.value s).1 = d₁ s • (U.value s).1 := by
    change n₁ s • ((P.den s)⁻¹ • (P.num s).1) = _
    rw [smul_comm (n₁ s), smul_num_eq_smul_value P U s hUr (hP s),
      smul_smul, inv_mul_cancel_left₀ hPr]
  have eqQ : n₂ t • (Q.value t).1 = d₂ t • (V.value t).1 := by
    change n₂ t • ((Q.den t)⁻¹ • (Q.num t).1) = _
    rw [smul_comm (n₂ t), smul_num_eq_smul_value Q V t hVr (hQ t),
      smul_smul, inv_mul_cancel_left₀ hQr]
  have hcomp : (n₁ s * n₂ t) • ((Q.value t).1.comp (P.value s).1) =
      (d₁ s * d₂ t) • ((V.value t).1.comp (U.value s).1) := by
    calc
      _ = (n₂ t • (Q.value t).1).comp (n₁ s • (P.value s).1) := by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
      _ = (d₂ t • (V.value t).1).comp (d₁ s • (U.value s).1) := by rw [eqP, eqQ]
      _ = _ := by rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
  have hcompg := congrFun (congrArg Subtype.val (LinearMap.congr_fun hcomp f)) g
  let x := ((V.value t).1 ((U.value s).1 f)).1 g
  change (n₁ s * n₂ t) * ((Q.value t).1 ((P.value s).1 f)).1 g = (d₁ s * d₂ t) * x at hcompg
  apply mul_left_cancel₀ (mul_ne_zero hn₁ hn₂)
  rw [hcompg]
  have hinv : permutationInversions B.length r = {(k, k')} :=
    permutationInversions_swap_adjacent hk.symm
  have hr₁ : r.symm k = k' := by simp [r, simpleReflection]
  have hr₂ : r.symm k' = k := by simp [r, simpleReflection]
  let z := s k - s k'
  have hz : t k - t k' = -z := by
    change s (r.symm k) - s (r.symm k') = -z
    rw [hr₁, hr₂, neg_sub]
  obtain ⟨hn₂', hd₂'⟩ := hparams ds es hds hes t
  have hn : n₁ s * n₂ t = oppositeLProduct S (ds k) (ds k') 1 z := by
    change n₁ s * normalizingNumerator S r es t = _
    rw [hn₂']
    simp only [n₁, normalizingNumerator, hinv, Finset.prod_singleton, Function.comp_apply,
      hr₁, hr₂, add_sub_assoc, hz, oppositeLProduct]
    rw [sub_eq_add_neg (1 : ℂ) z]
  have hd : d₁ s * d₂ t = oppositeEpsilonProduct S (ds k) (ds k') a z *
      oppositeLProduct S (ds k) (ds k') 0 z := by
    change d₁ s * normalizingDenominator S r es a t = _
    rw [hd₂']
    simp only [d₁, normalizingDenominator, hinv, Finset.prod_singleton, Function.comp_apply,
      hr₁, hr₂, hz, oppositeEpsilonProduct, oppositeLProduct, zero_add, zero_sub]
    ring
  have hcalc := hL ds hds U V hU hV s hUr hVr f g
  let c : ℂ := ((sc : ℂ) ^ 2) ^ (B.size k * B.size k')
  let L₀ := oppositeLProduct S (ds k) (ds k') 0 z
  let L₁ := oppositeLProduct S (ds k) (ds k') 1 z
  let ε := oppositeEpsilonProduct S (ds k) (ds k') a z
  let y := f.1 (adjacentWeylSquare (F := F) k k' * g)
  change L₀ * x = (L₁ * c) * y at hcalc
  have hc := hcenter ds hds s f g
  change (ε * c) * y = f.1 g at hc
  rw [hd, hn]
  change (ε * L₀) * x = L₁ * f.1 g
  calc
    _ = ε * (L₀ * x) := mul_assoc _ _ _
    _ = ε * ((L₁ * c) * y) := congrArg (ε * ·) hcalc
    _ = L₁ * ((ε * c) * y) := by ring
    _ = _ := congrArg (L₁ * ·) hc

/-- When the signed Weyl-square action matches the epsilon and measure factors,
the opposite Plancherel scalar gives the normalized adjacent inverse. -/
theorem normalizedAdjacentInverse_of_scaledPlancherel (scale : Fˣ → ℝ≥0)
    (hL : ScaledAdjacentPlancherelFor S scale) (hparams : NormalizingFactorsIndependentFor S)
    (hcenter : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible) →
      ∀ (k k' : Fin B.length), k.val + 1 = k'.val →
        ∀ ds, IsBlockParameters S π ds → ∀ s (f : inducedKFinite π s) (g : GeneralLinear N F),
          (oppositeEpsilonProduct S (ds k) (ds k') a (s k - s k') *
            ((scale a : ℂ) ^ 2) ^ (B.size k * B.size k')) *
              f.1 (adjacentWeylSquare (F := F) k k' * g) = f.1 g) :
    NormalizedAdjacentInverseFor S := by
  intro a N B π hπ k k' hk
  exact normalizedAdjacentInverseAt_of_plancherel S hπ hk (hL a N B π hπ k k' hk)
    (fun ds es hds hes t => hparams (π := permutedBlocks (simpleReflection k k') π)
      (fun i => hπ _) hes (es := ds ∘ (simpleReflection k k').symm) (fun i => hds _) _ a t)
    (hcenter a N B π hπ k k' hk)

omit [MeasurableSpace F] in
/-- If the signed Weyl square acts by a scalar `c`, then `c` times that action
is the identity, since the square of the Weyl square is one. -/
theorem cancel_adjacentWeylSquare {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) {s : Fin B.length → ℂ} (f : inducedKFinite π s) (c : ℂ)
    (h : ∀ g, f.1 (adjacentWeylSquare (F := F) k k' * g) = c * f.1 g) (g : GeneralLinear N F) :
    c * f.1 (adjacentWeylSquare (F := F) k k' * g) = f.1 g := by
  have hsq : adjacentWeylSquare (F := F) k k' ^ 2 = 1 :=
    weylRepresentative_simpleReflection_pair_sq hk
  have hg := h (adjacentWeylSquare (F := F) k k' * g)
  rw [← mul_assoc, ← pow_two, hsq, one_mul] at hg
  exact hg.symm

/-- The complex Plancherel comparison gives the adjacent inverse. -/
theorem complex_normalizedAdjacentInverse_of_scaledPlancherel
    (hL : ScaledAdjacentPlancherelFor complexParameterSystem fun a => ‖(a : ℂ)‖₊) :
    NormalizedAdjacentInverseFor complexParameterSystem := by
  apply normalizedAdjacentInverse_of_scaledPlancherel complexParameterSystem _ hL
  · intro N B π hπ ds es hds hes σ a s
    exact complexNormalizingFactors_eq hπ hds hes σ a s
  · intro a N B π hπ k k' hk ds hds s f g
    apply cancel_adjacentWeylSquare hk
    exact complex_left_mul_weylRepresentative_simpleReflection_pair hk hds hπ f a (s k - s k')

/-- The real Plancherel comparison gives the adjacent inverse under uniqueness
of real Langlands parameters up to permutation. -/
theorem real_normalizedAdjacentInverse_of_scaledPlancherel
    (hparams : ∀ {n : ℕ} (b : Block ℝ n), b.IsIrreducibleAdmissible →
      ∀ xs ys, IsRealLanglandsParameter b xs → IsRealLanglandsParameter b ys → xs.Perm ys)
    (hL : ScaledAdjacentPlancherelFor realParameterSystem fun a => NNReal.sqrt ‖(a : ℝ)‖₊) :
    NormalizedAdjacentInverseFor realParameterSystem := by
  apply normalizedAdjacentInverse_of_scaledPlancherel realParameterSystem _ hL
  · intro N B π hπ ds es hds hes σ a s
    exact realNormalizingFactors_eq_of_perm (fun i => hparams (π i) (hπ i) _ _ (hds i) (hes i))
      σ a s
  · intro a N B π hπ k k' hk ds hds s f g
    apply cancel_adjacentWeylSquare hk
    exact real_left_mul_weylRepresentative_simpleReflection_pair hk hds hπ f a (s k - s k')

/-- MW §I.1 (1) over `ℝ` and `ℂ` from the existence of unnormalized presentations and the
opposite Plancherel identity at the standard character. The Langlands parameters of an
irreducible admissible real block are unique up to order by `realLanglandsQuotientUnique`. -/
theorem normalizedCocycleStatement_of_adjacentPlancherel
    (hU : UnnormalizedPresentationExistence) (hL : AdjacentPlancherelStatement) :
    NormalizedCocycleStatement :=
  have hparams : ∀ {n : ℕ} (b : Block ℝ n), b.IsIrreducibleAdmissible →
      ∀ xs ys, IsRealLanglandsParameter b xs → IsRealLanglandsParameter b ys → xs.Perm ys :=
    fun _ hb _ _ hx hy =>
      realLanglandsParameter_perm_of_unique Langlands.Archimedean.realLanglandsQuotientUnique
        hb hx hy
  ⟨real_normalizedCocycle_of_adjacent_inverse hparams hU.1
      (real_normalizedAdjacentInverse_of_scaledPlancherel hparams
        (real_scaledAdjacentPlancherel_of_standard hL.1)),
    complex_normalizedCocycle_of_adjacent_inverse hU.2
      (complex_normalizedAdjacentInverse_of_scaledPlancherel
        (complex_scaledAdjacentPlancherel_of_standard hL.2))⟩

end

end Langlands.NormalizedIntertwining.Archimedean

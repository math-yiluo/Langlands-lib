import Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityStatement
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement
import Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement
import Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement
import Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement
import Langlands.Automorphic.Unramified.ComplexPlaceParameterNorm
import Langlands.Automorphic.Unramified.ComplexPlaceParameterTransportInvolution
import Langlands.Automorphic.AssociatedGammaTCReductionProof
import Langlands.Automorphic.CuspidalComplexPlaceParameterUniqueness
import Langlands.Automorphic.DegreeOneCuspidalDescent
import Langlands.Global.Arithmetic.CMUnramifiedInfinityProof
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.HarrisDatumArchimedean
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationTCProof
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs
import Langlands.Global.RankinSelberg.ComplexPlaceContragredientReduction
import Langlands.Global.RankinSelberg.ComplexPlaceParameterIrreducibleProof
import Langlands.Global.RankinSelberg.ComplexStandardPairingParameterProof

/-!
# Cyclic weak base change at complex places from six inputs

The theorem `cyclicBaseChangeComplexPlaceCompatibilityReduction` derives
`CyclicBaseChangeComplexPlaceCompatibilityStatement` from six statements: the archimedean gamma
order of two families of pairs, the Euler matching of twists by a Hecke character under isobaric
weak base change, the Galois stability of the complex-place parameters of a weak base change,
the isolation of one complex place by twists of large weight, the unlinkedness of the
complex-place parameters of unitary isobaric data (over the base field and over the extension),
and the recovery of an unlinked parameter from its exponents. The argument compares archimedean
gamma factors of pairs with Hecke characters of prescribed infinity type; it needs no finite
place and holds for every cyclic degree. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.RankinSelbergGlobal Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Automorphic.CuspidalOperatorRealization
open scoped Classical NumberField.LiesOver

local notation "CP" K:max => {v : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsComplex v}

section GammaQuotients

private theorem complexPairLFactor_append (ds es fs : List ComplexCharacterData) :
    complexPairLFactor (ds ++ es) fs =
      (complexPairLFactor ds fs).mul (complexPairLFactor es fs) := by
  simp only [complexPairLFactor, complexPairBlocks, List.flatMap_append, complexLFactor_append]

private theorem twistGammaQuotient_append (ds es : List ComplexCharacterData)
    (μ : ComplexCharacterData) (s : ℂ) :
    complexTwistGammaQuotient (ds ++ es) μ s =
      complexTwistGammaQuotient ds μ s * complexTwistGammaQuotient es μ s := by
  simp only [complexTwistGammaQuotient, List.map_append, complexPairLFactor_append,
    ReciprocalEntire.denominator_mul, mul_div_mul_comm]

private theorem twistGammaQuotient_flatten {n : ℕ} (d : Fin n → List ComplexCharacterData)
    (μ : ComplexCharacterData) (s : ℂ) :
    complexTwistGammaQuotient (List.ofFn d).flatten μ s =
      ∏ i, complexTwistGammaQuotient (d i) μ s := by
  induction n with
  | zero => simp [complexTwistGammaQuotient, complexPairLFactor, complexPairBlocks,
      ReciprocalEntire.one]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, twistGammaQuotient_append, Fin.prod_univ_succ, ih]

private theorem meromorphicAt_twistGammaQuotient (ds : List ComplexCharacterData)
    (μ : ComplexCharacterData) (s : ℂ) : MeromorphicAt (complexTwistGammaQuotient ds μ) s := by
  have h := (complexPairLFactor (ds.map ComplexCharacterData.inv) [μ.inv]).entire
  exact ((complexPairLFactor ds [μ]).entire.analyticAt s).meromorphicAt.div
    (((h.analyticAt (1 - s)).comp (show AnalyticAt ℂ (fun z : ℂ => 1 - z) s by fun_prop)).meromorphicAt)

private theorem twistGammaOrder_flatten {n : ℕ} (d : Fin n → List ComplexCharacterData)
    (μ : ComplexCharacterData) (s : ℂ) :
    meromorphicOrderAt (complexTwistGammaQuotient (List.ofFn d).flatten μ) s =
      ∑ i, meromorphicOrderAt (complexTwistGammaQuotient (d i) μ) s := by
  rw [show complexTwistGammaQuotient (List.ofFn d).flatten μ =
      (fun z => ∏ i, complexTwistGammaQuotient (d i) μ z) from
        funext (twistGammaQuotient_flatten d μ)]
  exact meromorphicOrderAt_fun_prod fun i _ => meromorphicAt_twistGammaQuotient (d i) μ s

private theorem complexLFactor_map_conj (ds : List ComplexCharacterData) :
    complexLFactor (ds.map ComplexCharacterData.conj) = complexLFactor ds := by
  simp only [complexLFactor_eq_gammaProduct, List.map_map, Function.comp_def,
    ComplexCharacterData.gammaBlock, ComplexCharacterData.conj, Int.natAbs_neg]
  rfl

private theorem complexPairBlocks_singleton (ds : List ComplexCharacterData)
    (μ : ComplexCharacterData) : complexPairBlocks ds [μ] = ds.map (fun d => d.mul μ) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [complexPairBlocks, ← ih]

private theorem complexPairLFactor_conj (ds : List ComplexCharacterData)
    (μ : ComplexCharacterData) :
    complexPairLFactor (ds.map ComplexCharacterData.conj) [μ.conj] = complexPairLFactor ds [μ] := by
  simp only [complexPairLFactor, complexPairBlocks_singleton, List.map_map, Function.comp_def,
    ← ComplexCharacterDataLemmas.conj_mul]
  change complexLFactor (ds.map (ComplexCharacterData.conj ∘ fun d => d.mul μ)) = _
  rw [List.comp_map, complexLFactor_map_conj]

private theorem complexCharacterData_conj_inv (d : ComplexCharacterData) :
    d.conj.inv = d.inv.conj := by
  refine ComplexCharacterDataLemmas.ext ?_ rfl rfl
  ext z
  rfl

private theorem twistGammaQuotient_conj (ds : List ComplexCharacterData) (μ : ComplexCharacterData) :
    complexTwistGammaQuotient (ds.map ComplexCharacterData.conj) μ.conj =
      complexTwistGammaQuotient ds μ := by
  funext s
  simp only [complexTwistGammaQuotient, List.map_map, Function.comp_def,
    complexCharacterData_conj_inv, complexPairLFactor_conj]
  change _ / (complexPairLFactor
    (ds.map (ComplexCharacterData.conj ∘ ComplexCharacterData.inv)) [μ.inv.conj]).denominator
    (1 - s) = _
  rw [List.comp_map, complexPairLFactor_conj]

end GammaQuotients

section Characters

variable {F : Type uF} [Field F] [NumberField F]

private theorem anticyclotomicCharacter_apply (z : ℂ) (hz : z ≠ 0) (p : ℤ) :
    z ^ p * star z ^ (-p) = (z / (‖z‖ : ℂ)) ^ (2 * p) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hratio : z / star z = (z / (‖z‖ : ℂ)) ^ (2 : ℤ) := by
    change z / (starRingEnd ℂ z) = _
    have hc : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
    rw [zpow_ofNat]
    apply (div_eq_iff hc).mpr
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hnorm)]
    rw [pow_two z, mul_assoc, Complex.mul_conj']
  rw [zpow_neg, ← div_eq_mul_inv, ← div_zpow, hratio, ← zpow_mul]

/-- An anticyclotomic infinity type with a positive prescribed weight in each selected
coordinate and its negative at the conjugate embedding. -/
private theorem exists_cm_weight_twist [IsCMField F] (v : CP F) (N : ℕ) :
    ∃ (μ : HeckeCharacter F) (d : CP F → ComplexCharacterData),
      (∀ u, μ.HasComplexPlaceParameter u (d u)) ∧
      (∀ u, (d u).exponent = 0) ∧ (N : ℤ) ≤ (d v).weight ∧
      ∀ u, u ≠ v → 2 * (d v).weight ≤ (d u).weight := by
  let b (u : NumberField.InfinitePlace F) : ℤ := if u = v.1 then (N : ℤ) else 2 * (N : ℤ)
  let a : InfinityType F := fun σ =>
    if σ = (InfinitePlace.mk σ).embedding then b (InfinitePlace.mk σ)
    else -b (InfinitePlace.mk σ)
  have hne (σ : F →+* ℂ) : ComplexEmbedding.conjugate σ ≠ σ := by
    intro h
    exact (InfinitePlace.not_isReal_of_mk_isComplex (IsTotallyComplex.isComplex (InfinitePlace.mk σ)))
      (ComplexEmbedding.isReal_iff.mpr h)
  have ha : a.IsAnticyclotomic := by
    intro σ
    change (if ComplexEmbedding.conjugate σ = (InfinitePlace.mk (ComplexEmbedding.conjugate σ)).embedding
        then b (InfinitePlace.mk (ComplexEmbedding.conjugate σ))
        else -b (InfinitePlace.mk (ComplexEmbedding.conjugate σ))) =
      -(if σ = (InfinitePlace.mk σ).embedding then b (InfinitePlace.mk σ) else -b (InfinitePlace.mk σ))
    rw [InfinitePlace.mk_conjugate_eq]
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ)) with h | h
    · have h' : ComplexEmbedding.conjugate σ ≠ (InfinitePlace.mk σ).embedding := by
        rw [h]
        exact hne σ
      rw [ite_eq_right h', ite_eq_left h.symm]
    · have hc : ComplexEmbedding.conjugate σ = (InfinitePlace.mk σ).embedding :=
        (congrArg ComplexEmbedding.conjugate h).symm.trans
          (ComplexEmbedding.involutive_conjugate F _)
      have h' : σ ≠ (InfinitePlace.mk σ).embedding :=
        fun h'' => hne _ (h.trans h'')
      rw [ite_eq_left hc, ite_eq_right h', neg_neg]
  have hselected (u : NumberField.InfinitePlace F) : a u.embedding = b u := by
    simp [a, u.mk_embedding]
  obtain ⟨m, μ, hm, -, hμ, -⟩ := cmUnramifiedInfinityRealization F a ha
  let d (u : CP F) := Langlands.Archimedean.characterOfParams (2 * ((m : ℤ) * b u.1)) 0
  refine ⟨μ, d, ?_, fun _ => rfl, ?_, ?_⟩
  · intro u x
    apply Units.ext
    rw [HarrisDatum.infiniteComponent_eq_atInfinity, hμ, HarrisDatum.toCharacter_single]
    rw [ha, mul_neg, hselected, (d u).character_eq]
    simpa [d] using anticyclotomicCharacter_apply (extensionEmbedding u.1 x.val)
      ((map_ne_zero _).2 x.ne_zero) ((m : ℤ) * b u.1)
  · change (N : ℤ) ≤ 2 * ((m : ℤ) * b v.1)
    rw [show b v.1 = (N : ℤ) by simp [b]]
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hN : (0 : ℤ) ≤ N := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hN]
  · intro u hu
    have hne' : u.1 ≠ v.1 := fun h => hu (Subtype.ext h)
    change 2 * (2 * ((m : ℤ) * b v.1)) ≤ 2 * ((m : ℤ) * b u.1)
    simp only [b, ite_eq_left rfl, ite_eq_right hne']
    ring_nf
    rfl

private theorem hasTrivialInfinity_of_normKernel [IsTotallyComplex F]
    {E : Type uE} [Field E] [NumberField E] [Algebra F E]
    {κ : HeckeCharacter F} (hκ : κ.HasNormKernel E) (j : ℕ) :
    (κ ^ j).HasPrescribedInfinityComponent 1 := by
  have hlocal (v : NumberField.InfinitePlace F) (x : v.Completionˣ) :
      κ.infiniteComponent v x = 1 := by
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := F) (K := E) v
    let q : InfinitePlacesAbove E v := ⟨w, ⟨AbsoluteValue.ext (InfinitePlace.comp_of_comap_eq hw)⟩⟩
    let : q.1.LiesOver v := q.2
    let y := Units.map (NumberField.LiesOver.completionMap v q.1).toMonoidHom x
    have hy : InfiniteExtension.localUnitNorm v q.1 y = x := by
      apply Units.ext
      change InfiniteExtension.localNorm v q.1
          (NumberField.LiesOver.completionMap v q.1 x.val) = x.val
      rw [InfiniteExtension.localNorm_algebraMap,
        (isUnramified_of_isComplex v (IsTotallyComplex.isComplex v) q).finrank_eq_one v, pow_one]
    change κ (ideleClassMap F (infiniteIdeleInclusion F v x)) = 1
    rw [← hy, ← ideleNorm_infiniteIdeleInclusion v q y]
    exact hκ.isTrivialOnNorm (ideleClassMap E (infiniteIdeleInclusion E q.1 y))
  apply ContinuousMonoidHom.ext
  intro z
  let y (v : NumberField.InfinitePlace F) : v.Completionˣ :=
    Units.map (Pi.evalRingHom (fun v : NumberField.InfinitePlace F => v.Completion) v).toMonoidHom z
  have hz : ∏ v : NumberField.InfinitePlace F, HarrisDatum.single v (y v) = z := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Finset.univ_prod_mulSingle z.val
  have h : κ.atInfinity z = 1 := by
    rw [← hz, map_prod]
    exact Finset.prod_eq_one fun v _ => (HarrisDatum.infiniteComponent_eq_atInfinity κ v (y v)).symm.trans
      (hlocal v (y v))
  change (κ ^ j) (ideleClassMap F (infiniteIdelesInclusion F z)) = 1
  rw [ContinuousMonoidHom.pow_apply]
  change (κ.atInfinity z) ^ j = 1
  rw [h, one_pow]

end Characters

section PairSetups

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  [IsTotallyComplex F]

local instance : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} :=
  ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v.1)) v.2⟩

private theorem exists_heckePairSetup {r : ℕ} (S : CuspidalOperatorRealization F r)
    (ds : CP F → List ComplexCharacterData)
    (hds : ∀ v, S.realization.HasComplexPlaceParameter v (ds v))
    (μ : HeckeCharacter F) (d : CP F → ComplexCharacterData)
    (hd : ∀ v, μ.HasComplexPlaceParameter v (d v)) :
    ∃ A : AutomorphicTwistSetup.{uF,uV} (standardGlobalAdditiveCharacter F) r 0,
      A.T = S ∧ A.T' = RankOneHecke.cuspidal μ ∧ A.dC = ds ∧ A.dC' = fun v => [d v] := by
  let T := RankOneHecke.cuspidal μ
  obtain ⟨Sd, hSd⟩ := cuspidalContragredientExistence F r S
  obtain ⟨Td, hTd⟩ := cuspidalContragredientExistence F 0 T
  obtain ⟨P, hP⟩ := S.exists_presentation_irreducible_admissible.{uF,uV}
  obtain ⟨Q, hQ⟩ := T.exists_presentation_irreducible_admissible.{uF,uV}
  obtain ⟨Pd, hPd⟩ := Sd.exists_presentation_irreducible_admissible.{uF,uV}
  obtain ⟨Qd, hQd⟩ := Td.exists_presentation_irreducible_admissible.{uF,uV}
  choose dsDual hdsDual using (Langlands.Global.cuspidalArchimedeanParameterExistenceTC F r Sd).2
  choose dDual hdDual using (Langlands.Global.cuspidalArchimedeanParameterExistenceTC F 0 Td).2
  let A : AutomorphicTwistSetup.{uF,uV} (standardGlobalAdditiveCharacter F) r 0 := {
    T := S, T' := T, Td := Sd, Td' := Td, hTd := hSd, hTd' := hTd
    P := P, P' := Q, Pd := Pd, Pd' := Qd, h := hP, h' := hQ, hd := hPd, hd' := hQd
    additive := standardFiniteAdditiveComponent F
    additive_spec := isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent F
    measure := fun v => Correspondence.localSelfDualHaar (padicField v) (standardFiniteAdditiveComponent F v)
    measure_spec := fun v =>
      Correspondence.isSelfDual_localSelfDualHaar (padicField v) (standardFiniteAdditiveComponent F v)
    aR := isEmptyElim, aR_spec := isEmptyElim
    aC := fun _ => 1
    aC_spec := fun v => standardGlobalAdditiveCharacter_isComplexComponent F v.1 v.2
    dR := isEmptyElim, dR' := isEmptyElim, dRd := isEmptyElim, dRd' := isEmptyElim
    dR_spec := isEmptyElim, dR'_spec := isEmptyElim, dRd_spec := isEmptyElim, dRd'_spec := isEmptyElim
    dC := ds, dC_spec := hds
    dC' := fun v => [d v]
    dC'_spec := fun v => (isoClass_hasComplexPlaceParameter T v [d v]).mp
      (RankOneHecke.cuspidal_hasComplexPlaceParameter (hd v))
    dCd := dsDual, dCd_spec := hdsDual
    dCd' := dDual, dCd'_spec := hdDual
    w₀ := Classical.arbitrary _ }
  exact ⟨A, rfl, rfl, rfl, rfl⟩

private theorem standardPair_hasEngineInputs {r t : ℕ}
    (A : AutomorphicTwistSetup.{uF,uV} (standardGlobalAdditiveCharacter F) r t) :
    A.HasEngineInputs := by
  intro χ hχ
  obtain ⟨S, -, hS⟩ := A.exists_engineInputs_tc cuspidalPairGlobalFunctionalEquationTC
    (CuspidalWhittaker.exists_adelicCharacter_ne_one F) (standardGlobalAdditiveCharacter_diagonal F)
    χ hχ
  exact ⟨S, hS⟩

set_option maxHeartbeats 400000 in
private theorem infiniteGammaOrder_heckePair {r : ℕ}
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    (A : AutomorphicTwistSetup.{uF,uV} ψ r 0) (d : CP F → ComplexCharacterData)
    (hd : A.dC' = fun v => [d v]) (s : ℂ) :
    meromorphicOrderAt (fun z => A.infiniteEpsilon z * A.dualInfiniteL (1 - z) / A.infiniteL z) s =
      ∑ v, meromorphicOrderAt (complexTwistGammaQuotient (A.dC v) (d v)) s := by
  have hdual := complexPlaceContragredientParameterReduction.{uF} complexPlaceParameterIrreducible
    complexStandardPairingParameter
  have hL (v : CP F) : complexPairLFactor (A.dCd v) (A.dCd' v) =
      complexPairLFactor ((A.dC v).map ComplexCharacterData.inv) [(d v).inv] := by
    have h := complexPairLFactor_perm
      (hdual F r A.T A.Td A.hTd v _ _ (A.dC_spec v) (A.dCd_spec v))
      (hdual F 0 A.T' A.Td' A.hTd' v _ _ (A.dC'_spec v) (A.dCd'_spec v))
    simpa [hd] using h
  have hsplit : (fun z => A.infiniteEpsilon z * A.dualInfiniteL (1 - z) / A.infiniteL z) =
      A.infiniteEpsilon * (fun z => ∏ v, complexTwistGammaQuotient (A.dC v) (d v) z) := by
    funext z
    simp only [AutomorphicTwistSetup.infiniteL, AutomorphicTwistSetup.dualInfiniteL,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, hL, hd, Pi.mul_apply,
      complexTwistGammaQuotient, mul_div_assoc, ← Finset.prod_div_distrib, inv_div_inv]
  have hε : Differentiable ℂ A.infiniteEpsilon := by
    unfold AutomorphicTwistSetup.infiniteEpsilon
    exact (Differentiable.fun_finsetProd fun v _ => differentiable_realEpsilon _ _ _ _).mul
      (Differentiable.fun_finsetProd fun v _ => differentiable_complexEpsilon _ _ _ _)
  have hεne : A.infiniteEpsilon s ≠ 0 := by
    unfold AutomorphicTwistSetup.infiniteEpsilon
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
  rw [hsplit, meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) hεne]
  exact meromorphicOrderAt_fun_prod fun v _ => meromorphicAt_twistGammaQuotient (A.dC v) (d v) s

end PairSetups

section PlacesAbove

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F]
  [Field E] [NumberField E] [Algebra F E]

/-- An enumeration by `Fin [E : F]` of the places of `E` above a complex place of `F`: every
archimedean local degree above a complex place is one, so there are `[E : F]` such places. -/
private def enumeratePlacesAbove (v : CP F) :
    Fin (Module.finrank F E) ≃ InfinitePlacesAbove E v.1 :=
  (Fintype.equivFinOfCardEq (by
    have h := infiniteLocalDegree_sum (L := E) v.1
    rw [Finset.sum_congr rfl fun w _ => (isUnramified_of_isComplex v.1 v.2 w).finrank_eq_one v.1,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h)).symm

private def lowerComplexPlace [IsTotallyComplex F] (q : CP E) : CP F :=
  ⟨q.1.comap (algebraMap F E), IsTotallyComplex.isComplex _⟩

private def complexPlacesAboveEquiv [IsTotallyComplex F] (v : CP F) :
    InfinitePlacesAbove E v.1 ≃ {q : CP E // lowerComplexPlace q = v} where
  toFun w := ⟨complexPlaceAbove v w,
    Subtype.ext (NumberField.InfinitePlace.LiesOver.comap_eq w.1 v.1)⟩
  invFun q := ⟨q.1.1, ⟨AbsoluteValue.ext
    (InfinitePlace.comp_of_comap_eq (congrArg Subtype.val q.2))⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Enumerating each fiber indexes every upstairs complex place exactly once. -/
private def complexPlaceIndexEquiv [IsTotallyComplex F] :
    (Σ _ : CP F, Fin (Module.finrank F E)) ≃ CP E :=
  (Equiv.sigmaCongrRight fun u => (enumeratePlacesAbove u).trans (complexPlacesAboveEquiv u)).trans
    (Equiv.sigmaFiberEquiv lowerComplexPlace)

private theorem exists_normPullback_parameters [IsTotallyComplex F]
    (μ : HeckeCharacter F) (d : CP F → ComplexCharacterData)
    (hd : ∀ u, μ.HasComplexPlaceParameter u (d u)) :
    ∃ dE : CP E → ComplexCharacterData,
      (∀ q, HeckeCharacter.HasComplexPlaceParameter
        (μ.comp (ideleClassNorm (K := F) (L := E))) q (dE q)) ∧
      ∀ (u : CP F) (j : Fin (Module.finrank F E)),
        dE (complexPlaceAbove u (enumeratePlacesAbove (E := E) u j)) =
          normParameter u (enumeratePlacesAbove (E := E) u j) (d u) := by
  let e := complexPlaceIndexEquiv (F := F) (E := E)
  let dAbove (p : Σ _ : CP F, Fin (Module.finrank F E)) :=
    normParameter p.1 (enumeratePlacesAbove (E := E) p.1 p.2) (d p.1)
  let dE (q : CP E) := dAbove (e.symm q)
  have halong (p : Σ _ : CP F, Fin (Module.finrank F E)) : dE (e p) = dAbove p := by
    change dAbove (e.symm (e p)) = dAbove p
    rw [Equiv.symm_apply_apply]
  refine ⟨dE, ?_, ?_⟩
  · intro q
    obtain ⟨⟨u, j⟩, rfl⟩ := e.surjective q
    rw [halong]
    exact hasComplexPlaceParameter_comp_ideleClassNorm (hd u) (enumeratePlacesAbove (E := E) u j)
  · intro u j
    change dE (e ⟨u, j⟩) = dAbove ⟨u, j⟩
    exact halong _

private theorem twistGammaQuotient_transport (v : CP F) (w : InfinitePlacesAbove E v.1)
    (ds : List ComplexCharacterData) (μ : ComplexCharacterData) :
    complexTwistGammaQuotient (complexPlaceParameterTransport v w ds) μ =
      complexTwistGammaQuotient ds (normParameter v w μ) := by
  unfold complexPlaceParameterTransport normParameter
  split_ifs
  · rfl
  · simpa only [ComplexCharacterDataLemmas.conj_conj] using twistGammaQuotient_conj ds μ.conj

private theorem complexPlaceParameterTransport_perm (v : CP F) (w : InfinitePlacesAbove E v.1)
    {ds es : List ComplexCharacterData} (h : ds.Perm es) :
    (complexPlaceParameterTransport v w ds).Perm (complexPlaceParameterTransport v w es) := by
  unfold complexPlaceParameterTransport
  split_ifs
  · exact h
  · exact h.map _

private theorem complexPlaceParameterTransport_unlinked (v : CP F) (w : InfinitePlacesAbove E v.1)
    {ds : List ComplexCharacterData} (h : Langlands.Archimedean.IsComplexUnlinked ds) :
    Langlands.Archimedean.IsComplexUnlinked (complexPlaceParameterTransport v w ds) := by
  unfold complexPlaceParameterTransport
  split_ifs
  · exact h
  · unfold Langlands.Archimedean.IsComplexUnlinked at h ⊢
    rw [List.pairwise_map]
    refine h.imp (fun {d e} hde ⟨p, q, hpq, hp, hq⟩ => hde ⟨q, p, ?_, ?_, ?_⟩)
    · simpa only [mul_comm q p] using hpq
    · simpa only [ComplexCharacterData.conj, Int.cast_neg, neg_div, sub_neg_eq_add] using hq
    · simpa only [ComplexCharacterData.conj, Int.cast_neg, neg_div, sub_eq_add_neg] using hp

end PlacesAbove

section ListMultiplicity

private theorem flatten_ofFn_perm {α : Type*} {n : ℕ} (f g : Fin n → List α)
    (h : ∀ i, (f i).Perm (g i)) : (List.ofFn f).flatten.Perm (List.ofFn g).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih _ _ fun i => h i.succ)

private theorem coe_flatten_ofFn_const {α : Type*} (n : ℕ) (xs : List α) :
    ((List.ofFn fun _ : Fin n => xs).flatten : Multiset α) = n • (xs : Multiset α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, ih, succ_nsmul, add_comm]

private theorem perm_of_repeated_flatten_perm {α : Type*} {n : ℕ} (hn : n ≠ 0)
    {xs ys : List α} (h : (List.ofFn fun _ : Fin n => xs).flatten.Perm
      (List.ofFn fun _ : Fin n => ys).flatten) : xs.Perm ys := by
  apply Multiset.coe_eq_coe.mp
  apply nsmul_right_injective hn
  simpa only [coe_flatten_ofFn_const] using Multiset.coe_eq_coe.mpr h

end ListMultiplicity

set_option maxHeartbeats 1200000 in
/-- **Reduction of complex-place compatibility of cyclic weak base change.** The archimedean
gamma order of two pair families (presentations in the spectral universes `uV` over `F` and `uW`
over `E`, index types in `Type`), the Euler matching of twists by a Hecke character under
isobaric weak base change (at the same universes), the Galois stability of the complex-place
parameters of an isobaric weak base change, the isolation of one complex place by twists of
large weight (over the complex places of `F`), the unlinkedness of the complex-place parameters
of unitary isobaric data over `F` and over `E`, and the recovery of an unlinked complex
parameter from its two exponent multisets together imply
`CyclicBaseChangeComplexPlaceCompatibilityStatement` at the universes `uF`, `uE`, `uV`, `uW`. -/
theorem cyclicBaseChangeComplexPlaceCompatibilityReduction
    (hOrder : PairFamilyArchimedeanGammaOrderStatement.{uF,uE,uV,uW,0,0})
    (hMatch : IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF,uE,uV,uW,0,uV,uW})
    (hStable : IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF,uE,uV,uW})
    (hIsolate : ComplexWeightTwistIsolationStatement.{uF})
    (hUnlinkF : Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement.{uF})
    (hUnlinkE : Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement.{uE})
    (hRecover : Langlands.Archimedean.ComplexUnlinkedParameterRecoveryStatement) :
    CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF,uE,uV,uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ r S D hS hD hBC v w params
  let _ : IsTotallyComplex E := NumberField.isTotallyComplex_of_algebra F E
  let c := PositiveRankCuspidalClass.ofFixedRank S.isoClass
  let D₀ := IsobaricData.ofCuspidal c
  let n := Module.finrank F E
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  let constituents := D.toList
  let k := constituents.length
  let σ : Fin k → PositiveRankCuspidalClass E := constituents.get
  have hσ : Finset.univ.val.map σ = D := by
    rw [Fin.univ_val_map]
    change (↑(List.ofFn constituents.get) : Multiset _) = D
    rw [List.ofFn_get]
    exact Multiset.coe_toList D
  choose T hT using fun i : Fin k => (σ i).2.exists_representative
  choose lower hLower using (cuspidalArchimedeanParameterExistenceTC F r S).2
  choose upper hUpper using fun i : Fin k => (cuspidalArchimedeanParameterExistenceTC E _ (T i)).2
  have hLowerClass (u : CP F) : c.HasComplexPlaceParameter u (lower u) :=
    (isoClass_hasComplexPlaceParameter S u _).mpr (hLower u)
  have hLowerParameter (u : CP F) : D₀.HasComplexPlaceParameter u (lower u) :=
    (IsobaricData.hasComplexPlaceParameter_ofCuspidal c u _).mpr
      ⟨lower u, hLowerClass u, List.Perm.refl _⟩
  let upperAggregate (q : CP E) := (List.ofFn fun i => upper i q).flatten
  have hUpperParameter (q : CP E) : D.HasComplexPlaceParameter q (upperAggregate q) := by
    refine ⟨k, σ, hσ, fun i => upper i q, ?_, List.Perm.refl _⟩
    intro i
    change (σ i).2.HasComplexPlaceParameter q (upper i q)
    rw [← hT i]
    exact (isoClass_hasComplexPlaceParameter (T i) q _).mpr (hUpper i q)

  let en (u : CP F) := enumeratePlacesAbove (E := E) u
  let e := complexPlaceIndexEquiv (F := F) (E := E)
  let lowerLists (u : CP F) := (List.ofFn fun _ : Fin n => lower u).flatten
  let upperLists (u : CP F) :=
    complexPlaceLanglandsSum u (en u) (fun q => upperAggregate (complexPlaceAbove u q))
  obtain ⟨κ, hκ⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).1
  have hOrders : ∀ N : ℕ, ∃ d : CP F → ComplexCharacterData,
      (∀ u, (d u).exponent = 0) ∧ (N : ℤ) ≤ (d v).weight ∧
      (∀ u, u ≠ v → 2 * (d v).weight ≤ (d u).weight) ∧ ∀ s : ℂ,
        ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (lowerLists u) (d u)) s =
          ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (upperLists u) (d u)) s := by
    intro N
    obtain ⟨μ, d, hd, hUnitary, hWeight, hWeights⟩ := exists_cm_weight_twist v N
    let μE : HeckeCharacter E := μ.comp (ideleClassNorm (K := F) (L := E))
    obtain ⟨dE, hdEParameter, hdE⟩ := exists_normPullback_parameters (E := E) μ d hd

    obtain ⟨A, hAT, hAT', hAdC, hAdC'⟩ :=
      exists_heckePairSetup.{uF,uV} S lower hLower μ d hd
    choose U hUT hUT' hUdC hUdC' using fun i : Fin k =>
      exists_heckePairSetup.{uE,uW} (T i) (upper i) (hUpper i) μE dE hdEParameter
    have hUClass (i : Fin k) : PositiveRankCuspidalClass.ofFixedRank (U i).T.isoClass = σ i := by
      simp only [PositiveRankCuspidalClass.ofFixedRank, hUT i, hT i]
      exact Sigma.eta (σ i)
    have hMatching := hMatch F E (Fin k) κ μ hκ A U
      (congrArg CuspidalOperatorRealization.isoClass hAT')
      (fun i => congrArg CuspidalOperatorRealization.isoClass (hUT' i))
      (by simpa only [hAT, hUClass, hσ] using hBC)
    refine ⟨d, hUnitary, hWeight, hWeights, ?_⟩
    intro s
    have hEqual := hOrder F E (Fin n) (Fin k) (fun _ => A) (fun j => κ ^ (j : ℕ)) U
      (fun _ => standardPair_hasEngineInputs A) (fun i => standardPair_hasEngineInputs (U i))
      (fun j => hasTrivialInfinity_of_normKernel hκ j) hMatching s
    calc
      (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (lowerLists u) (d u)) s) =
          ∑ _j : Fin n, ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (lower u) (d u)) s := by
        simp only [lowerLists, twistGammaOrder_flatten]
        exact Finset.sum_comm
      _ = ∑ _j : Fin n, meromorphicOrderAt
          (fun z => A.infiniteEpsilon z * A.dualInfiniteL (1 - z) / A.infiniteL z) s := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [infiniteGammaOrder_heckePair A d hAdC' s, hAdC]
      _ = ∑ i, meromorphicOrderAt
          (fun z => (U i).infiniteEpsilon z * (U i).dualInfiniteL (1 - z) / (U i).infiniteL z) s :=
        hEqual
      _ = ∑ i, ∑ q, meromorphicOrderAt (complexTwistGammaQuotient (upper i q) (dE q)) s := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [infiniteGammaOrder_heckePair (U i) dE (hUdC' i) s, hUdC i]
      _ = ∑ q, meromorphicOrderAt (complexTwistGammaQuotient (upperAggregate q) (dE q)) s := by
        simp only [upperAggregate, twistGammaOrder_flatten]
        exact Finset.sum_comm
      _ = ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (upperLists u) (d u)) s := by
        let f (q : CP E) := meromorphicOrderAt (complexTwistGammaQuotient (upperAggregate q) (dE q)) s
        change ∑ q, f q = _
        rw [← e.sum_comp f, Fintype.sum_sigma]
        simp only [upperLists, complexPlaceLanglandsSum, twistGammaOrder_flatten,
          twistGammaQuotient_transport]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
        change f (complexPlaceAbove u (en u j)) = _
        simp only [f, en, hdE]

  obtain ⟨hZ, hZBar⟩ := hIsolate (CP F) v lowerLists upperLists hOrders
  let es := upperAggregate (complexPlaceAbove v w)
  let transported := complexPlaceParameterTransport v w es
  have hUpperPerm : (upperLists v).Perm (List.ofFn fun _ : Fin n => transported).flatten := by
    apply flatten_ofFn_perm
    intro j
    exact hStable F E D D₀ hBC v (en v j) w _ es (hUpperParameter _) (hUpperParameter _)
  have hCancel (f : ComplexCharacterData → ℂ)
      (h : ((lowerLists v).map f).Perm ((upperLists v).map f)) :
      ((lower v).map f).Perm (transported.map f) := by
    have hCopies := h.trans (hUpperPerm.map f)
    apply perm_of_repeated_flatten_perm hn
    simpa only [lowerLists, List.map_flatten, List.map_ofFn, Function.comp_def] using hCopies
  have hLeftUnlinked := hUnlinkF F D₀ v (lower v)
    (IsobaricData.isUnitary_ofCuspidal.mpr (S.isUnitarizable_of_hasUnitaryCentralCharacter hS))
    (hLowerParameter v)
  have hRightUnlinked := complexPlaceParameterTransport_unlinked v w
    (hUnlinkE E D (complexPlaceAbove v w) es hD (hUpperParameter _))
  have hParamPerm := hRecover (lower v) transported hLeftUnlinked hRightUnlinked
    (hCancel _ hZ) (hCancel _ hZBar)
  have hInv := complexPlaceParameterTransport_involutive v w
  constructor
  · intro h
    obtain ⟨ds, hds, hp⟩ := (IsobaricData.hasComplexPlaceParameter_ofCuspidal c v params).mp h
    have hparams := hp.trans (c.complexPlaceParameters_perm v hds (hLowerClass v))
    have htransport := complexPlaceParameterTransport_perm v w (hparams.trans hParamPerm)
    have htransport' : (complexPlaceParameterTransport v w params).Perm es := by
      simpa only [transported, hInv es] using htransport
    exact (hUpperParameter (complexPlaceAbove v w)).of_perm htransport'.symm
  · intro h
    have hu := hStable F E D D₀ hBC v w w _ es h (hUpperParameter _)
    have hp : params.Perm transported := by
      simpa only [hInv params, transported] using hu
    exact (hLowerParameter v).of_perm (hp.trans hParamPerm.symm).symm

end Langlands.Automorphic.Unramified

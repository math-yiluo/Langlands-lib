import Langlands.Global.Factors.CuspidalPairFactorData
import Langlands.Global.Factors.CuspidalPairEisensteinSeries
import Langlands.Automorphic.CuspidalContragredientLocalCompatibilityProof
import Langlands.Automorphic.ContragredientSymmetry
import Langlands.Automorphic.PadicLocalCategory
import Langlands.Correspondence.AutomorphicPairFactors
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.Classification.TwoSupercuspidalProductStructureStatement
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.Contragredient.Equivalence
import Langlands.Representation.Clifford.Twist

/-! # Finite-place normalization data for the block swap of a cuspidal pair -/

noncomputable section

set_option autoImplicit false

open Polynomial

universe u uV uP uQ

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

section Local

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Given pair factors `L`, `e` of `inv(σ)` and a presentation `P₀` of `M(σ, π, ·)` for the
self-dual measure, some rational family satisfies the cleared identity of
`IsNormalizedPresentation` with exactly these `L`, `e` and `P₀`. -/
theorem exists_normalizedNumerator_of_pairFactors {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{u, max u uV} F.canonicalTopologicalData B}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hLe : IsInversionPairFactors.{u, uV} F ψ ν σ π L e)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      ∀ s : Fin B.length → ℂ,
        (normalizingNumerator F.canonicalTopologicalData σ L s * P₀.denAt s) • P.num s =
          (P.denAt s * normalizingDenominator F.canonicalTopologicalData σ L e s) • P₀.num s := by
  have hN := isOpen_dense_normalizingNumerator F.canonicalTopologicalData σ L hLe.ne_zero
  have hD := isOpen_dense_regular P₀ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  obtain ⟨t, ht⟩ := (isOpen_dense_inter hN hD).2.nonempty
  have h : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegularOfPairFactors F.canonicalTopologicalData σ L * P₀.den) t ≠ 0 :=
    ⟨t, by
      rw [regularEval_mul, regularEval_normalizingNumeratorRegularOfPairFactors]
      exact mul_ne_zero ht.1 ht.2⟩
  refine ⟨P₀.rescale _
    (normalizingDenominatorRegularOfPairFactors F.canonicalTopologicalData σ L e) h, fun s => ?_⟩
  rw [RationalFamily.rescale_num, RationalFamily.rescale_denAt,
    regularEval_normalizingNumeratorRegularOfPairFactors,
    regularEval_normalizingDenominatorRegularOfPairFactors, smul_smul]

variable (F ψ ν) in
/-- The clauses of `IsNormalizedPresentation` with specified witnesses: `L`, `e` are the pair
factors of `inv(σ)`, `P₀` presents `M(σ, π, ·)` for the self-dual measure, and `P` satisfies
the cleared identity `P.num s / P.den(χ_s) = (normalizingDenominator / normalizingNumerator) ·
P₀.num s / P₀.den(χ_s)` with these `L`, `e`, `P₀`. -/
def IsNormalizedPresentationWith {N : ℕ} {B : BlockShape N} (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{u, max u uV} F.canonicalTopologicalData B)
    (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  IsInversionPairFactors.{u, uV} F ψ ν σ π L e ∧
    IsSelfDualUnnormalizedPresentation.{u, uV} F ψ ν σ π P₀ ∧
    ∀ s : Fin B.length → ℂ,
      (normalizingNumerator F.canonicalTopologicalData σ L s * P₀.denAt s) • P.num s =
        (P.denAt s * normalizingDenominator F.canonicalTopologicalData σ L e s) • P₀.num s

/-- A presentation with specified witnesses is a presentation of `N(σ, π, ·)`. -/
theorem IsNormalizedPresentationWith.isNormalizedPresentation {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{u, max u uV} F.canonicalTopologicalData B}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {P₀ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (h : IsNormalizedPresentationWith.{u, uV} F ψ ν σ π L e P₀ P) :
    IsNormalizedPresentation.{u, uV} F ψ ν σ π P :=
  ⟨L, e, P₀, h⟩

/-- For pair factors `L`, `e` of `inv(σ)` and a presentation `P₀` of `M(σ, π, ·)` for the
self-dual measure, some rational family presents `N(σ, π, ·)` with these witnesses. -/
theorem exists_isNormalizedPresentationWith {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{u, max u uV} F.canonicalTopologicalData B}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hLe : IsInversionPairFactors.{u, uV} F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation.{u, uV} F ψ ν σ π P₀) :
    ∃ P, IsNormalizedPresentationWith.{u, uV} F ψ ν σ π L e P₀ P := by
  obtain ⟨P, hP⟩ := exists_normalizedNumerator_of_pairFactors hLe P₀
  exact ⟨P, hLe, hP₀, hP⟩

end Local

section TwoBlock

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData

variable {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

variable {m n : ℕ}

/-- The Rankin–Selberg pair factors of `(A, A')` are the inversion pair factors of the two
blocks `π₀`, `π₁` when `π₀ ≅ A` and `π̃₁ ≅ A'`. -/
theorem twoBlock_isInversionPairFactors
    (π₀ : SmoothRep.{0, u, u} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, u} ℂ (GeneralLinear (n + 1) F.Carrier))
    (A : Correspondence.AutomorphicObject.{u, u} F m.succPNat)
    (A' : Correspondence.AutomorphicObject.{u, u} F n.succPNat)
    (a : π₀.representation.Equiv A.obj.representation)
    (a' : (smoothContragredient π₁.representation).Equiv A'.obj.representation)
    {P : ℂ[X]} {c : ℂˣ × ℤ}
    (hP : Correspondence.IsAutomorphicPairLPolynomial F ψ ν.val
      (Correspondence.automorphicClassOf F A) (Correspondence.automorphicClassOf F A') P)
    (hc : Correspondence.IsAutomorphicPairEpsilonFactor F ψ ν.val
      (Correspondence.automorphicClassOf F A) (Correspondence.automorphicClassOf F A') c) :
    IsInversionPairFactors.{u, u} F ψ ν (Equiv.swap (0 : Fin 2) 1)
      (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁)
      (fun _ _ => P) (fun _ _ => c) := by
  have hInv : permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {(0, 1)} := by decide
  intro ij hij
  change ij ∈ permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) at hij
  rw [hInv, Finset.mem_singleton] at hij
  subst hij
  exact ⟨(Correspondence.isAutomorphicPairLPolynomial_iff F A A' π₀ _ a a').mp hP,
    (Correspondence.isAutomorphicPairEpsilonFactor_iff F A A' π₀ _ a a').mp hc⟩

/-- For irreducible admissible blocks `π₀ ≅ A`, `π₁` with `π̃₁ ≅ A'`, the Rankin–Selberg pair
factors `P`, `c` of `(A, A')` are the pair factors of the swap. Some `P₀` presents
`M(τ, π, ·)` for the self-dual measure, and some `Pn` satisfies the cleared normalization
identity with `P`, `c` and `P₀`. -/
theorem twoBlock_exists_normalizedData
    (π₀ : SmoothRep.{0, u, u} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, u} ℂ (GeneralLinear (n + 1) F.Carrier))
    (h₀ : π₀.IsIrreducible ∧ π₀.IsAdmissible) (h₁ : π₁.IsIrreducible ∧ π₁.IsAdmissible)
    (A : Correspondence.AutomorphicObject.{u, u} F m.succPNat)
    (A' : Correspondence.AutomorphicObject.{u, u} F n.succPNat)
    (a : π₀.representation.Equiv A.obj.representation)
    (a' : (smoothContragredient π₁.representation).Equiv A'.obj.representation)
    {P : ℂ[X]} {c : ℂˣ × ℤ}
    (hP : Correspondence.IsAutomorphicPairLPolynomial F ψ ν.val
      (Correspondence.automorphicClassOf F A) (Correspondence.automorphicClassOf F A') P)
    (hc : Correspondence.IsAutomorphicPairEpsilonFactor F ψ ν.val
      (Correspondence.automorphicClassOf F A) (Correspondence.automorphicClassOf F A') c) :
    ∃ P₀ Pn : RationalFamily
        (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁)
        (permutedBlocks (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁))
        id (permutedParameter (Equiv.swap (0 : Fin 2) 1)),
      IsNormalizedPresentationWith.{u, u} F ψ ν (Equiv.swap (0 : Fin 2) 1)
        (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁)
        (fun _ _ => P) (fun _ _ => c) P₀ Pn := by
  have hLe := twoBlock_isInversionPairFactors π₀ π₁ A A' a a' hP hc
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof.{u, u} p F ψ ν _ _
    (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁)
    (fun i => by refine Fin.cases ?_ (Fin.cases ?_ finZeroElim) i <;> assumption)
    (Equiv.swap (0 : Fin 2) 1)
  obtain ⟨Pn, hPn⟩ := exists_isNormalizedPresentationWith hLe hP₀
  exact ⟨P₀, Pn, hPn⟩

end TwoBlock

end Langlands.NormalizedIntertwining

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairFunctionalEquation
open CompletionPadic (padicField)
open Langlands.NormalizedIntertwining

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {Pd : CuspidalSpectralPresentation.{u, uQ} Td} {Pd' : CuspidalSpectralPresentation.{u, uQ} Td'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
  {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}

local instance blockSwapFiniteRationalAddCommGroup (n : ℕ) :
    AddCommGroup (Automorphic.RationalInvariantFunctions F n) := Submodule.addCommGroup _

local instance blockSwapFiniteContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (Automorphic.ContinuousRationalFunctions F n) := Submodule.addCommGroup _

local instance blockSwapFiniteSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (Automorphic.FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _

local instance blockSwapFiniteFormsAddCommGroup (n : ℕ) :
    AddCommGroup (Automorphic.AutomorphicForms F n) := Submodule.addCommGroup _

local instance blockSwapFiniteLocalSpaceAddCommGroup {n : ℕ} {v : FinitePlace F}
    (S : Automorphic.LocalRealization F n v) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- At a finite place `v`, let `π₀ ≅ Π_v` and `π₁ ≅ Π^∨'_v`, where `Π^∨'` is the presented
dual realization of `Π'`. With the local data of a finite pair factor choice, the pair
L-polynomial and epsilon factor of `(Π_v, Π'_v)` are the pair factors of the swap of the two
blocks `(π₀, π₁)` for `ψ_v` and its self-dual measure. Some `P₀` presents `M(τ, π, ·)`, and
some `Pn` satisfies the cleared normalization identity with these factors and `P₀`. -/
theorem exists_finiteBlockSwapNormalizationData
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd')
    (Dd : CuspidalSpectralPresentation.{u, uP} (CuspidalPairEisenstein.dualRealization T'))
    (v : FinitePlace F)
    (hI : (Dd.localComponent v).IsIrreducible) (hA : (Dd.localComponent v).IsAdmissible) :
    letI := (padicField v).canonicalTopologicalData.topology
    ∀ (π₀ : SmoothRep.{0, u, u} ℂ (GeneralLinear (r + 1) (padicField v).Carrier))
      (π₁ : SmoothRep.{0, u, u} ℂ (GeneralLinear (t + 1) (padicField v).Carrier)),
      π₀.representation.Equiv (P.localComponent v).representation →
      π₁.representation.Equiv (Dd.localComponent v).representation →
      ∃ P₀ Pn : RationalFamily
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) π₀ π₁)
          (permutedBlocks (Equiv.swap (0 : Fin 2) 1)
            (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) π₀ π₁))
          id (permutedParameter (Equiv.swap (0 : Fin 2) 1)),
        IsNormalizedPresentationWith.{u, u} (padicField v) (e.additive v)
          ⟨e.measure v, e.measure_spec v⟩ (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) π₀ π₁)
          (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) P₀ Pn := by
  intro π₀ π₁ a b
  let := (padicField v).canonicalTopologicalData.topology
  have : ∀ n, IsTopologicalGroup (GeneralLinear n (padicField v).Carrier) := fun n =>
    (padicField v).canonicalGeneralLinearTopologicalGroup n
  let A := (P.localComponent v).padicObject (h v).1 (h v).2
  let A' := (P'.localComponent v).padicObject (h' v).1 (h' v).2
  have hTT' := Automorphic.CuspidalOperatorRealization.isContragredientOf_symm
    (Automorphic.cuspidalContragredientExistence F t T').choose_spec
  obtain ⟨compat⟩ := Automorphic.cuspidalContragredientLocalCompatibility.{u, uP, uQ} F t
    (CuspidalPairEisenstein.dualRealization T') T' hTT' Dd P' v hI hA (h' v).1 (h' v).2
  let a' : (smoothContragredient π₁.representation).Equiv A'.obj.representation :=
    (smoothContragredientEquiv b).symm.trans compat.symm
  have b' : π₁.representation.Equiv ((Dd.localComponent v).padicObject hI hA).obj.representation :=
    b
  have h₀ : π₀.IsIrreducible ∧ π₀.IsAdmissible :=
    ⟨Clifford.isIrreducible_of_equiv a.symm A.property.1,
      isAdmissible_of_injective a.toIntertwiningMap a.injective A.property.2⟩
  have h₁ : π₁.IsIrreducible ∧ π₁.IsAdmissible :=
    ⟨Clifford.isIrreducible_of_equiv b'.symm
        ((Dd.localComponent v).padicObject hI hA).property.1,
      isAdmissible_of_injective b'.toIntertwiningMap b'.injective
        ((Dd.localComponent v).padicObject hI hA).property.2⟩
  exact twoBlock_exists_normalizedData (ψ := e.additive v) (ν := ⟨e.measure v, e.measure_spec v⟩)
    π₀ π₁ h₀ h₁ A A' a a' (e.lPolynomial_spec v) (e.epsilon_spec v)

end Langlands.Global.GeneralLinearResidual

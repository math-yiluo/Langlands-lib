import Langlands.Automorphic.RankOneHeckeRealization
import Langlands.Combinatorics.SingletonLists
import Langlands.Automorphic.CuspidalComplexPlaceParameterUniqueness
import Langlands.Automorphic.Unramified.HeckeFamilyEndpoint
import Langlands.Automorphic.WeakInductionAssociationReduction

/-!
# Rank-one realizations at a Hecke-family Euler endpoint

The automorphic `GL(1)` realization `RankOneHecke.cuspidal χ` of a Hecke character `χ`,
viewed as a mixed-rank cuspidal class, has the twisted constant presentation as an attached
spectral system. Its complex-place parameter lists are exactly the singleton `[d]` for the
parameter `d` of `χ`, and that parameter is unique. If the Euler polynomials of isobaric data
`D` are those of a Hecke family `μ` (`IsobaricData.HasHeckeFamily`), the attached spectral
system of `D` and the finite sum of the rank-one systems of the `μ i` have the same Euler
polynomials outside a finite set. If `D` is the multiset of the rank-one classes of the
`μ i`, the complex-place parameter lists of `D` and of the family `μ` coincide.
-/

noncomputable section

open scoped BigOperators

universe uF uV

set_option autoImplicit false

namespace Langlands.Automorphic

open Langlands.Global Langlands.Unramified Langlands.LocalFactor.Archimedean

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

namespace RankOneHecke

/-- The mixed-rank cuspidal class of the `GL(1)` realization of `χ`. -/
def cuspidalClass (χ : HeckeCharacter F) : PositiveRankCuspidalClass F :=
  PositiveRankCuspidalClass.ofFixedRank (cuspidal χ).isoClass

@[simp]
theorem rank_cuspidalClass (χ : HeckeCharacter F) : (cuspidalClass χ).rank = 1 :=
  rfl

/-- The spectral system of the twisted constant presentation of `cuspidal χ`, with the rank
of `cuspidalClass χ`. -/
def cuspidalSystem (χ : HeckeCharacter F) :
    SpectralSystem (FinitePlace F) (cuspidalClass χ).rank :=
  (presentation.{uF, uV} χ).spectralSystem

/-- The twisted constant presentation witnesses attachment of its system to the class. -/
theorem cuspidalClass_hasSpectralSystem (χ : HeckeCharacter F) :
    PositiveRankCuspidalClass.HasSpectralSystem.{uF, uV} (cuspidalClass χ)
      (cuspidalSystem.{uF, uV} χ) :=
  ⟨cuspidal χ, presentation.{uF, uV} χ, rfl, rfl⟩

/-- Outside its exceptional set, the Euler polynomial of `cuspidalSystem χ` at `v` is
`1 - χ_v(ϖ) X`, where `ϖ` is the uniformizer `uniformizerUnit` of the canonical `p`-adic
package `CompletionPadic.padicField v` of `F_v`. -/
theorem cuspidalSystem_eulerPolynomial (χ : HeckeCharacter F) (v : FinitePlace F)
    (hv : v ∉ (cuspidalSystem.{uF, uV} χ).exceptional) :
    (cuspidalSystem.{uF, uV} χ).eulerPolynomial v hv =
      1 - Polynomial.C ((χ.finiteComponent v
        (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit : ℂˣ) : ℂ) *
          Polynomial.X :=
  presentation_eulerPolynomial.{uF, uV} χ v hv

/-- If `χ` has the parameter `d` at the complex place `v`, the parameter lists of
`cuspidalClass χ` at `v` are exactly `[d]`. -/
theorem cuspidalClass_hasComplexPlaceParameter_iff {χ : HeckeCharacter F} {v : CP}
    {d : ComplexCharacterData} (hd : χ.HasComplexPlaceParameter v d)
    (ds : List ComplexCharacterData) :
    (cuspidalClass χ).HasComplexPlaceParameter v ds ↔ ds = [d] := by
  have h₀ : (cuspidalClass χ).HasComplexPlaceParameter v [d] :=
    cuspidal_hasComplexPlaceParameter hd
  constructor
  · intro h
    exact List.perm_singleton.mp ((cuspidalClass χ).complexPlaceParameters_perm v h h₀)
  · rintro rfl
    exact h₀

end RankOneHecke

namespace HeckeCharacterParameter

open RankOneHecke

/-- The complex-place parameter of a Hecke character is unique: both parameters give the
one-block parameter of the same rank-one cuspidal class. -/
theorem eq_of_hasComplexPlaceParameter {χ : HeckeCharacter F} {v : CP}
    {d d' : ComplexCharacterData} (hd : χ.HasComplexPlaceParameter v d)
    (hd' : χ.HasComplexPlaceParameter v d') : d = d' := by
  have h := (cuspidalClass_hasComplexPlaceParameter_iff hd' [d]).mp
    (cuspidal_hasComplexPlaceParameter hd)
  exact List.singleton_inj.mp h

/-- With parameters `d i` of the members, the parameter lists of a Hecke family are exactly
the permutations of `List.ofFn d`. -/
theorem familyHasComplexPlaceParameter_iff {n : ℕ} {μ : Fin n → HeckeCharacter F} {v : CP}
    {d : Fin n → ComplexCharacterData} (hd : ∀ i, (μ i).HasComplexPlaceParameter v (d i))
    (ds : List ComplexCharacterData) :
    HeckeCharacter.FamilyHasComplexPlaceParameter μ v ds ↔ ds.Perm (List.ofFn d) := by
  constructor
  · rintro ⟨d', hd', hp⟩
    have hdd : d' = d := funext fun i => eq_of_hasComplexPlaceParameter (hd' i) (hd i)
    subst hdd
    exact hp
  · intro hp
    exact ⟨d, hd, hp⟩

end HeckeCharacterParameter

namespace IsobaricData

open RankOneHecke

omit [NumberField F] [CompactSpace (AdeleQuotient F)] in
/-- The concatenation of the lists `P (τ j)` is, as a multiset, the bind of `P` over the
multiset enumerated by `τ`. -/
private theorem coe_flatten_ofFn_comp {X Y : Type*} {b : ℕ} (τ : Fin b → X) (P : X → List Y) :
    (((List.ofFn fun j => P (τ j)).flatten : List Y) : Multiset Y) =
      (Finset.univ.val.map τ).bind fun x => (P x : Multiset Y) := by
  rw [Fin.univ_val_map, Multiset.coe_bind, List.flatMap_def, List.map_ofFn]
  rfl

/-- If isobaric data `D` are the multiset of the rank-one classes of a Hecke family `μ`,
their complex-place parameter lists are those of the family. -/
theorem hasComplexPlaceParameter_iff_of_eq_map {n : ℕ} {μ : Fin n → HeckeCharacter F}
    {D : IsobaricData F}
    (hD : Finset.univ.val.map (fun i => cuspidalClass (μ i)) = D) (v : CP)
    (ds : List ComplexCharacterData) :
    D.HasComplexPlaceParameter v ds ↔
      HeckeCharacter.FamilyHasComplexPlaceParameter μ v ds := by
  classical
  choose d hd using fun i => ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter (μ i) v
  rw [HeckeCharacterParameter.familyHasComplexPlaceParameter_iff hd]
  -- One parameter list for each class; on the rank-one classes it is `[d i]`.
  let P : PositiveRankCuspidalClass F → List ComplexCharacterData := fun x =>
    if h : ∃ es, x.HasComplexPlaceParameter v es then h.choose else []
  have hP : ∀ i, P (cuspidalClass (μ i)) = [d i] := by
    intro i
    have h : ∃ es, (cuspidalClass (μ i)).HasComplexPlaceParameter v es :=
      ⟨[d i], cuspidal_hasComplexPlaceParameter (hd i)⟩
    simp only [P, h, ↓reduceDIte]
    exact (cuspidalClass_hasComplexPlaceParameter_iff (hd i) _).mp h.choose_spec
  have hM : ((List.ofFn d : List ComplexCharacterData) : Multiset ComplexCharacterData) =
      D.bind fun x => (P x : Multiset ComplexCharacterData) := by
    rw [← hD, ← coe_flatten_ofFn_comp (fun i => cuspidalClass (μ i)) P]
    simp only [hP, List.flatten_ofFn_singleton]
  constructor
  · rintro ⟨b, τ, hτ, e, he, hp⟩
    have heP : e = fun j => P (τ j) := by
      funext j
      have hj : τ j ∈ D := hτ ▸ Multiset.mem_map_of_mem τ (Finset.mem_univ_val j)
      rw [← hD] at hj
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hj
      have hej := he j
      rw [← hi] at hej ⊢
      rw [hP i]
      exact (cuspidalClass_hasComplexPlaceParameter_iff (hd i) _).mp hej
    refine hp.trans (Multiset.coe_eq_coe.mp ?_)
    rw [hM, ← hτ, heP, coe_flatten_ofFn_comp τ P]
  · intro hp
    refine ⟨n, fun i => cuspidalClass (μ i), hD, fun i => [d i],
      fun i => cuspidal_hasComplexPlaceParameter (hd i), ?_⟩
    rw [List.flatten_ofFn_singleton]
    exact hp

/-- At a Hecke-family Euler endpoint, an attached enumeration of the constituents has the
Euler polynomials of the finite sum of the rank-one systems of the family, outside a finite
set. The comparison uses the canonical uniformizer at each finite place outside the
endpoint's exceptional set. -/
theorem HasHeckeFamily.exists_sameEulerPolynomials_rankOne {n : ℕ} {D : IsobaricData F}
    {μ : Fin n → HeckeCharacter F} (h : D.HasHeckeFamily.{uF, uV} μ) :
    ∃ (k : ℕ) (σ : Fin k → PositiveRankCuspidalClass F) (_ : Finset.univ.val.map σ = D)
      (t : ∀ j, SpectralSystem (FinitePlace F) (σ j).rank),
      (∀ j, PositiveRankCuspidalClass.HasSpectralSystem.{uF, uV} (σ j) (t j)) ∧
        (SpectralSystem.finiteSum t).SameEulerPolynomials
          (SpectralSystem.finiteSum fun i => cuspidalSystem.{uF, uV} (μ i)) := by
  obtain ⟨-, s, ⟨k, σ, hσ, t, ht, hts⟩, S, hS, -, hE⟩ := h
  refine ⟨k, σ, hσ, t, ht, hts.trans ?_⟩
  filter_upwards [S.eventually_cofinite_notMem] with v hvS
  intro hs hu
  refine (hE v hvS (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit
    (CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl)).trans ?_
  refine Eq.trans ?_ (SpectralSystem.finiteSum_eulerPolynomial _ v hu).symm
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cuspidalSystem_eulerPolynomial]

end IsobaricData

end Langlands.Automorphic

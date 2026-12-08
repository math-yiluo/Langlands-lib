import Langlands.Representation.Archimedean.ComplexStandardFiniteLength
import Langlands.Representation.Archimedean.GKStableMultiplicity
import Langlands.Representation.Archimedean.ComplexGKSubquotient
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientProof
import Langlands.Representation.Archimedean.ComplexStandardLanglandsQuotientProof
import Langlands.Representation.Archimedean.ComplexStandardCentralCharacter
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible

/-!
# Finite length of complex standard modules

`complexStandardFiniteLength` proves `ComplexStandardFiniteLengthStatement`: the stable
subspaces of the `U(n)`-finite functions of the complex standard module of a list `ds` of `n`
character data satisfy both chain conditions.

The proof measures stable subspaces by a sum of dimensions of spaces of `U(n)`-intertwiners
from finitely many finite-dimensional `U(n)`-representations
(`GKStableSubspaces.wellFounded_of_exists_intertwiner`). A strict inclusion `W < N` has an
irreducible admissible subquotient `Q` (`exists_irreducible_subquotient_lift`). By the
Langlands classification (`complexLanglandsQuotient`), `Q` is a quotient of the standard module
of a Langlands-ordered list `es`. The centre of `U(𝔤𝔩_n(ℂ))` in each of the two blocks acts on
`Q` as on the standard module of `ds`. With `VermaShifted.upperCharacter_eq_iff`, this forces
the `z` and conjugate-`z` exponent lists of `es` to be permutations of those of `ds`. Hence `es`
lies in a finite set (`ComplexStandardFiniteLength.exponentClass_finite`). For each of these
finitely many lists, take the finite-dimensional `U(n)`-representation on the orbit span of a
vector outside the largest proper stable subspace
(`ComplexStandardFiniteLength.exists_orbitSpan_intertwiner`); this representation may be
reducible. Its inclusion followed by the Langlands quotient map is a nonzero
`U(n)`-intertwiner into `Q`. It lifts to an intertwiner into `N` that does not land in `W`.

See `ComplexStandardFiniteLengthProof.md`.
-/

noncomputable section

open Module
open scoped Matrix TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean Langlands.Automorphic.ComplexPlaceParameter
open VermaGL ComplexStandardCentralCharacter

namespace ComplexStandardFiniteLength

/-! ### Lists with prescribed exponent lists -/

/-- Character data are determined by their `z` and conjugate-`z` exponents. -/
theorem eq_of_exponents {d e : ComplexCharacterData} (h1 : d.zExponent = e.zExponent)
    (h2 : d.zBarExponent = e.zBarExponent) : d = e := by
  simp only [ComplexCharacterData.zExponent, ComplexCharacterData.zBarExponent] at h1 h2
  have hw : d.weight = e.weight := by
    have h : (d.weight : ℂ) = e.weight := by linear_combination h1 - h2
    exact_mod_cast h
  have he : d.exponent = e.exponent := by linear_combination (h1 + h2) / 2
  obtain ⟨χ, w, s, hχ⟩ := d
  obtain ⟨χ', w', s', hχ'⟩ := e
  simp only at hw he
  subst hw he
  have hc : χ = χ' := ContinuousMonoidHom.ext fun z => Units.ext ((hχ z).trans (hχ' z).symm)
  subst hc
  rfl

/-- The lists of character data whose `z` exponents and conjugate-`z` exponents are
rearrangements of those of `ds`. -/
def exponentClass (ds : List ComplexCharacterData) : Set (List ComplexCharacterData) :=
  {es | (es.map ComplexCharacterData.zExponent).Perm (ds.map ComplexCharacterData.zExponent) ∧
    (es.map ComplexCharacterData.zBarExponent).Perm (ds.map ComplexCharacterData.zBarExponent)}

/-- There are only finitely many lists in `exponentClass ds`. -/
theorem exponentClass_finite (ds : List ComplexCharacterData) : (exponentClass ds).Finite := by
  classical
  let F : List ComplexCharacterData → List ℂ × List ℂ := fun es =>
    (es.map ComplexCharacterData.zExponent, es.map ComplexCharacterData.zBarExponent)
  have hF : Function.Injective F := by
    intro es es' h
    simp only [F, Prod.mk.injEq] at h
    have hpair : es.map (fun d => (d.zExponent, d.zBarExponent)) =
        es'.map (fun d => (d.zExponent, d.zBarExponent)) := by
      rw [← List.zip_map', ← List.zip_map', h.1, h.2]
    exact (List.map_injective_iff.2 fun d e hde =>
      eq_of_exponents (congrArg Prod.fst hde) (congrArg Prod.snd hde)) hpair
  have hs := (ds.map ComplexCharacterData.zExponent).permutations.finite_toSet.prod
    (ds.map ComplexCharacterData.zBarExponent).permutations.finite_toSet
  refine (hs.preimage hF.injOn).subset ?_
  intro es hes
  exact ⟨List.mem_permutations.2 hes.1, List.mem_permutations.2 hes.2⟩

/-! ### Central characters -/

/-- The exponent list of block `k` (`z` exponents for `k = 0`, conjugate-`z` exponents for
`k = 1`). -/
def blockList (ds : List ComplexCharacterData) (k : Fin 2) : List ℂ :=
  ds.map (if k = 0 then ComplexCharacterData.zExponent else ComplexCharacterData.zBarExponent)

/-- The weight `μ` with `μ + ρ` equal to the list `l` (entries past the length of `l` are
read as `0`). -/
def shiftedWeight (n : ℕ) (l : List ℂ) : Fin n → ℂ := fun i => l.getD i 0 - rho n i

theorem ofFn_shiftedWeight {n : ℕ} {l : List ℂ} (hl : l.length = n) :
    List.ofFn (fun i => shiftedWeight n l i + rho n i) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [shiftedWeight, List.getElem?_eq_getElem h2]

/-- The centre of `U(𝔤𝔩_n(ℂ))` in block `k` acts on the complex standard module of `ds` by the
upper character of the weight whose `ρ`-shift is the exponent list of block `k`. -/
theorem envelopingAction_center {n : ℕ} (ds : List ComplexCharacterData) (hlen : ds.length = n)
    (k : Fin 2) (z : VermaGL.center n) :
    envelopingAction (complexStandardLie n ds) (blockEnveloping n k (z : glU n)) =
      algebraMap ℂ _ (VermaShifted.upperCharacter n (shiftedWeight n (blockList ds k)) z) :=
  envelopingAction_blockEnveloping n ds hlen k _ (by
    rw [ofFn_shiftedWeight (by simp [blockList, hlen])]
    exact List.Perm.refl _) z

/-- If the elements of `U(𝔤)` that act by scalars on the complex standard module of `ds` act by
the same scalars on `Q`, and the complex standard module of `es` has a nonzero intertwiner to
`Q`, then `es` lies in `exponentClass ds`. -/
theorem mem_exponentClass_of_intertwine {n : ℕ} {ds es : List ComplexCharacterData}
    (hds : ds.length = n) (hes : es.length = n) {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (πQ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ Q)
    (hcent : ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)) (c : ℂ),
      (∀ v, envelopingAction (complexStandardLie n ds) u v = c • v) →
        ∀ q, envelopingAction πQ u q = c • q)
    (A : kFiniteFunctions (complexStandardModule n es) (unitaryCompact ℂ n) →ₗ[ℂ] Q)
    (hA0 : A ≠ 0) (hAπ : ∀ Y f, A (complexStandardLie n es Y f) = πQ Y (A f)) :
    es ∈ exponentClass ds := by
  obtain ⟨f, hf⟩ : ∃ f, A f ≠ 0 := by
    by_contra h
    push Not at h
    exact hA0 (LinearMap.ext h)
  have hblock : ∀ k : Fin 2, (blockList es k).Perm (blockList ds k) := by
    intro k
    have hchar : VermaShifted.upperCharacter n (shiftedWeight n (blockList es k)) =
        VermaShifted.upperCharacter n (shiftedWeight n (blockList ds k)) := by
      refine AlgHom.ext fun z => ?_
      have h1 := hcent (blockEnveloping n k (z : glU n))
        (VermaShifted.upperCharacter n (shiftedWeight n (blockList ds k)) z)
        (fun v => by rw [envelopingAction_center ds hds k z]; rfl) (A f)
      have h2 := envelopingAction_intertwine (complexStandardLie n es) πQ A hAπ
        (blockEnveloping n k (z : glU n)) f
      rw [envelopingAction_center es hes k z, Module.algebraMap_end_apply, map_smul, h1] at h2
      exact smul_left_injective ℂ hf h2
    rw [VermaShifted.upperCharacter_eq_iff, ofFn_shiftedWeight (by simp [blockList, hes]),
      ofFn_shiftedWeight (by simp [blockList, hds])] at hchar
    exact hchar
  have h0 := hblock 0
  have h1 := hblock 1
  simp only [blockList] at h0
  simp only [blockList, Fin.one_eq_zero_iff] at h1
  exact ⟨h0, by simpa using h1⟩

/-! ### A finite-dimensional `U(n)`-representation detecting the Langlands quotient -/

/-- For a list `es` of `n` character data in the Langlands order, there is a matrix
representation `τ` of `U(n)` with an intertwiner `j` into the complex standard module of `es`
that does not take all its values in the largest proper stable subspace. The proof takes for
`τ` the action of `U(n)` on the orbit span of a vector outside that subspace, in a basis; this
representation need not be irreducible. -/
theorem exists_orbitSpan_intertwiner (n : ℕ) (es : List ComplexCharacterData) (hlen : es.length = n)
    (hord : IsComplexLanglandsOrdered es) :
    ∃ (d : ℕ) (τ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix (Fin d) (Fin d) ℂ)
      (j : (Fin d → ℂ) →ₗ[ℂ] kFiniteFunctions (complexStandardModule n es) (unitaryCompact ℂ n)),
      j ∈ gkIntertwiners (complexStandardRep n es) d τ ∧
      ∃ R : Submodule ℂ (kFiniteFunctions (complexStandardModule n es) (unitaryCompact ℂ n)),
        IsGKSubmodule (complexStandardRep n es) (complexStandardLie n es) R ∧ R ≠ ⊤ ∧
        (∀ W, IsGKSubmodule (complexStandardRep n es) (complexStandardLie n es) W → W ≠ ⊤ →
          W ≤ R) ∧ ∃ x, j x ∉ R := by
  obtain ⟨R, hR, hRtop, hRmax⟩ := complexStandardLanglandsQuotient n es hlen hord
  obtain ⟨v, hv⟩ : ∃ v, v ∉ R := by
    by_contra h
    push Not at h
    exact hRtop (eq_top_iff.2 fun v _ => h v)
  let E := FiniteVectors.orbitSpan (complexStandardRep n es) v
  have hEfin : Module.Finite ℂ E := (isComplexGKModule_complexStandardModule n es).1 v
  have hE : ∀ (k : Matrix.unitaryGroup (Fin n) ℂ), ∀ w ∈ E, complexStandardRep n es k w ∈ E :=
    fun k w hw =>
      (FiniteVectors.orbitSubrepresentation (complexStandardRep n es) v).apply_mem_toSubmodule
        k hw
  have : Module.Free ℂ E := Module.Free.of_divisionRing ℂ E
  let b := Module.finBasis ℂ E
  refine ⟨_, GKModuleDensity.matrixRep E hE b, GKModuleDensity.inclusion E b,
    fun k x => GKModuleDensity.inclusion_mem E hE b k x, R, hR, hRtop, hRmax,
    b.equivFun ⟨v, FiniteVectors.self_mem_orbitSpan _ v⟩, ?_⟩
  simpa [GKModuleDensity.inclusion] using hv

end ComplexStandardFiniteLength

open ComplexStandardFiniteLength

/-- **Finite length of complex standard modules.** The `U(n)`-finite functions of the complex
standard module of a list of `n` character data satisfy both chain conditions on subspaces
stable under `U(n)` and `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`. -/
theorem complexStandardFiniteLength : ComplexStandardFiniteLengthStatement := by
  intro n ds hds
  classical
  let S' : Set (List ComplexCharacterData) :=
    {es | es ∈ exponentClass ds ∧ es.length = n ∧ IsComplexLanglandsOrdered es}
  have hS' : Finite S' := ((exponentClass_finite ds).subset fun es h => h.1).to_subtype
  choose d τ j hj R hR hRtop hRmax x hx using
    fun i : S' => exists_orbitSpan_intertwiner n i.1 i.2.2.1 i.2.2.2
  refine GKStableSubspaces.wellFounded_of_exists_intertwiner d τ
    (fun i => Module.Finite.of_injective _
      (PrincipalSeries.gkIntertwinerValueAtOne_injective _ le_rfl (d i) (τ i))) ?_
  rintro ⟨W, hW⟩ ⟨N, hN⟩ hWN
  obtain ⟨Q, _, _, ρQ, πQ, hgkQ, hirr, hadmQ, hcent, hlift⟩ :=
    exists_irreducible_subquotient_lift (isComplexGKModule_complexStandardModule n ds)
      (PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ n (complexPositionCharacter ds))
      hW hN hWN
  obtain ⟨es, hes, hord, A, hA0, hA⟩ := complexLanglandsQuotient n Q ρQ πQ hgkQ hirr hadmQ
  have hmem : es ∈ exponentClass ds :=
    mem_exponentClass_of_intertwine hds hes πQ hcent A hA0 hA.map_complexStandardLie
  let i : S' := ⟨es, hmem, hes, hord⟩
  have hRker : R i = LinearMap.ker A :=
    eq_ker_of_largest_proper hA.map_complexStandardRep hA.map_complexStandardLie hirr hA0
      (hR i) (hRtop i) (hRmax i)
  obtain ⟨T, hT, hTN, hTW⟩ := hlift (d i) (τ i) (A ∘ₗ j i)
    (fun k y => by
      simp only [LinearMap.comp_apply]
      rw [hj i k y, hA.map_complexStandardRep])
    (fun h0 => hx i (by
      rw [hRker, LinearMap.mem_ker]
      exact LinearMap.congr_fun h0 (x i)))
  exact ⟨i, T, hT, hTN, hTW⟩

end Langlands.Archimedean

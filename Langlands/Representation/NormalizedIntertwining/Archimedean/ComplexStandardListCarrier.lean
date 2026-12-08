import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars
import Langlands.Combinatorics.SingletonLists

/-!
# Induction of complex principal series standard list models

For complex standard blocks, the scalar induced function space is the principal series
with the concatenated character list and the corresponding determinant twists.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open LeviTensor Langlands.FiniteConcatenation

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (B : BlockShape N)

/-- The family of smooth complex standard models given by one list of characters per block. -/
def complexStandardListBlocks (x : ∀ i, Fin (B.size i) → ComplexCharacterData) : Blocks ℂ B :=
  fun i => complexStandardBlock (B.size i) (List.ofFn (x i)) (B.positive i) List.length_ofFn

/-- The twisted character list in order of the diagonal coordinates of the coarse shape. -/
def complexTwistedFlatten (x : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (s : Fin B.length → ℂ) : List ComplexCharacterData :=
  List.ofFn fun p : Fin N =>
    let q := B.indexEquiv.symm p
    characterOfParams (x q.1 q.2).weight ((x q.1 q.2).exponent + s q.1)

/-- The ambient list is the concatenation of the separately twisted character lists. -/
theorem complexTwistedFlatten_eq_flatten (x : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (s : Fin B.length → ℂ) :
    complexTwistedFlatten B x s = (List.ofFn fun i => complexTwistedList (x i) (fun _ => s i)).flatten := by
  unfold complexTwistedFlatten
  exact (List.ofFn_congr B.sum_eq.symm _).trans
    (ofFn_finSigmaFinEquiv B.size
      (fun i j => characterOfParams (x i j).weight ((x i j).exponent + s i)))

private theorem complexPositionCharacter_ofFn_apply {m : ℕ} (x : Fin m → ComplexCharacterData)
    (p : Fin m) (z : ℂˣ) :
    complexPositionCharacter (List.ofFn x) p z = (x p).character z := by
  rw [ComplexPermutation.complexPositionCharacter_eq_get _ _
    (by rw [List.length_ofFn]; exact p.2)]
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta]

/-- The Borel character at an ambient position agrees with the twisted block character. -/
theorem complexPositionCharacter_complexTwistedFlatten
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (s : Fin B.length → ℂ)
    (i : Fin B.length) (p : Fin (B.size i)) (z : ℂˣ) :
    complexPositionCharacter (complexTwistedFlatten B x s) (B.indexEquiv ⟨i, p⟩) z =
      complexPositionCharacter (List.ofFn (x i)) p z *
        ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^ s i := by
  rw [complexTwistedFlatten, complexPositionCharacter_ofFn_apply,
    complexPositionCharacter_ofFn_apply, Equiv.symm_apply_apply, character_complexTwist]

/-- K-finite induction of the complex standard block functions is the K-finite principal
series of the concatenation, as a scalar function space. -/
theorem inducedKFinite_complexStandardListBlocks
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (s : Fin B.length → ℂ) :
    inducedKFinite (complexStandardListBlocks B x) s =
      kFiniteFunctions (complexStandardModule N (complexTwistedFlatten B x s)) (unitaryCompact ℂ N) := by
  let ds := complexTwistedFlatten B x s
  let δ := complexStandardListBlocks B x
  let V := complexStandardModule N ds
  let U (i : Fin B.length) := kFiniteFunctions (complexStandardModule (B.size i) (List.ofFn (x i)))
    (unitaryCompact ℂ (B.size i))
  let κ := complexCompactFactor N
  have hU (i) (v) (hv : v ∈ U i) := hv.1.1
  have hχ := complexPositionCharacter_complexTwistedFlatten B x s
  have hχ₁ (i : Fin B.length) (p : Fin (B.size i)) :=
    ComplexSwapJacquet.complexPositionCharacter_one (List.ofFn (x i)) p
  apply le_antisymm
  · intro f hf
    let D : TransferData ℂ B s U := inducedTransferData s δ hU (fun _ => LinearMap.id)
      (fun _ _ hv => hv) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← D.transfer_eq_self_of_maps_id (fun _ => rfl) κ hf]
    exact D.transfer_mem_kFiniteFunctions κ hf
      (D.transfer_mem_principalSeries κ (χb := fun i => complexPositionCharacter (List.ofFn (x i)))
        hχ (fun i v hv => hv.1) hf)
  · intro f hf
    let D : TransferData ℂ B s (fun i => (δ i).KFinite) :=
      restrictionTransferData s (χ := complexPositionCharacter ds)
        (χb := fun i => complexPositionCharacter (List.ofFn (x i))) hχ hχ₁
        (kFiniteFunctions V (unitaryCompact ℂ N)) (fun _ hh => hh.1)
        (fun _ hh => hh.2)
        (fun _ hh _ hk => rightTranslation_mem_kFiniteFunctions_complexStandardModule _ _ hh hk)
        (fun _ hh X => rightDerivative_mem_kFiniteFunctions_complexStandardModule _ _ hh X)
        U (fun i f hh => ⟨blockRestriction_mem_principalSeries hχ hχ₁ hh.1 i,
          (mem_kFiniteVectors_iff _ _ _).mpr
            (finiteDimensional_blockRestriction_translates s i ((mem_kFiniteVectors_iff _ _ _).mp hh.2))⟩)
        hU hU (fun _ => LinearMap.id) (fun _ _ hv => hv)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← D.transfer_eq_self_of_maps_id (fun _ => rfl) κ hf]
    exact D.transfer_mem_inducedKFinite κ hf

private theorem complexStandardListBlocks_singletons (h : ∀ i, B.size i = 1)
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (i : Fin B.length) :
    List.ofFn (x i) = [x i ⟨0, B.positive i⟩] := by
  rw [List.ofFn_congr (h i)]
  rfl

/-- For size-one complex blocks, the concatenated list is the ordinary twisted character list. -/
theorem complexTwistedFlatten_of_size_one (h : ∀ i, B.size i = 1)
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (s : Fin B.length → ℂ) :
    complexTwistedFlatten B x s = complexTwistedList (fun i => x i ⟨0, B.positive i⟩) s := by
  rw [complexTwistedFlatten_eq_flatten]
  refine Eq.trans ?_ (List.flatten_ofFn_singleton
    (fun i => characterOfParams (x i ⟨0, B.positive i⟩).weight
      ((x i ⟨0, B.positive i⟩).exponent + s i)))
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact complexStandardListBlocks_singletons B h
    (fun i p => characterOfParams (x i p).weight ((x i p).exponent + s i)) i

/-- Refine each complex general linear block into its individual character positions. -/
abbrev complexCharacterRefinement : BlockRefinement B := fun i => BlockShape.singletons (B.size i)

/-- In the refined shape each inducing block is the standard model of its one character. -/
def complexRefinedStandardBlocks (x : ∀ i, Fin (B.size i) → ComplexCharacterData) :
    Blocks ℂ (B.flatten (complexCharacterRefinement B)) :=
  complexStandardListBlocks _ fun k _ => flattenBlockEntries B (complexCharacterRefinement B) x k

/-- The coarse and fine standard models have equal carriers, also after permuting the
coarse blocks. -/
theorem complexStandard_refinementCarrierEqualities
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (σ : Equiv.Perm (Fin B.length)) :
    RefinementCarrierEqualities B (complexCharacterRefinement B) σ (complexStandardListBlocks B x)
      (complexRefinedStandardBlocks B x) (fun _ _ => 0) := by
  intro s
  let C := complexCharacterRefinement B
  let D := B.flatten C
  let τ := refinedPermutation B C σ
  let y := flattenBlockEntries B C x
  let t := refinedParameter B C (fun _ _ => 0) s
  have ht (k : Fin D.length) : t k = s ((B.flattenBlockEquiv C).symm k).1 := by
    simp only [t, refinedParameter, Complex.ofReal_zero, add_zero]
  change (inducedKFinite (complexStandardListBlocks B x) s =
      inducedKFinite (complexStandardListBlocks D (fun k _ => y k)) t) ∧
    (inducedKFinite (complexStandardListBlocks (permutedShape D τ) (fun k _ => y (τ⁻¹ k)))
        (permutedParameter τ t) =
      inducedKFinite (complexStandardListBlocks (permutedShape B σ) (fun i => x (σ⁻¹ i)))
        (permutedParameter σ s))
  constructor
  · rw [inducedKFinite_complexStandardListBlocks B, inducedKFinite_complexStandardListBlocks D,
      complexTwistedFlatten_of_size_one D (fun _ => rfl), complexTwistedFlatten_eq_flatten B]
    apply congrArg (fun ds => kFiniteFunctions (complexStandardModule N ds) (unitaryCompact ℂ N))
    have he := ofFn_flattenBlockEntries B C
      (fun i j => characterOfParams (x i j).weight ((x i j).exponent + s i))
    simp only [complexTwistedList, ht, y, flattenBlockEntries]
    exact he.symm
  · rw [inducedKFinite_complexStandardListBlocks (permutedShape D τ),
      inducedKFinite_complexStandardListBlocks (permutedShape B σ),
      complexTwistedFlatten_of_size_one (permutedShape D τ) (fun _ => rfl),
      complexTwistedFlatten_eq_flatten (permutedShape B σ)]
    apply congrArg (fun ds => kFiniteFunctions (complexStandardModule N ds) (unitaryCompact ℂ N))
    have he := ofFn_permuted_flattenBlockEntries B C σ
      (fun i j => characterOfParams (x i j).weight ((x i j).exponent + s i))
    simp only [complexTwistedList, permutedParameter, ht, y, τ, flattenBlockEntries]
    exact he

end Langlands.NormalizedIntertwining.Archimedean

import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviProductAveraging
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer

/-! # The finite-dimensional range of a compact test of a coefficient transfer -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean.LeviTensor

open Langlands.GeneralLinear Langlands.Archimedean Langlands.CompactRepresentativeWeights
open BlockUniformGrowth FiniteVectors

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {s : Fin B.length → ℂ}
  {V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}

local notation "K[" n "]" => Matrix.unitaryGroup (Fin n) F

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed finite-translation product weight, all tested slices of the coefficient
transfer lie in a fixed finite-dimensional subspace of the span of block image products.
The slice base point and the section can both vary. -/
theorem TransferData.exists_finiteDimensional_compactTest_range
    (T : TransferData F B s V) (κ : CompactFactor F N) (π : Blocks F B)
    (hU : ∀ i, T.U i = (π i).KFinite) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hi : ∀ i, Set.InjOn (T.L i) (T.U i : Set (GeneralLinear (B.size i) F → ℂ)))
    [∀ n, MeasurableSpace (K[n])] [∀ n, BorelSpace (K[n])]
    [OpensMeasurableSpace (LeviUnitary F B)]
    (ν : ∀ i, Measure (K[B.size i])) [∀ i, IsFiniteMeasure (ν i)]
    [∀ i, (ν i).IsMulLeftInvariant]
    (c : ∀ i, C(K[B.size i], ℂ)) (hc : ∀ i, IsFiniteVector leftRegular (c i)) :
    ∃ W : Submodule ℂ (B.Levi F → ℂ), FiniteDimensional ℂ W ∧
      W ≤ leviSpan (fun i => (T.U i).map (T.L i)) ∧
      ∀ f ∈ T.S, ∀ g, (fun m => leviCompactTest ν c (slice B s (T.transfer κ f) g) m 1) ∈ W := by
  let Im (i : Fin B.length) := (T.U i).map (T.L i)
  let E (i : Fin B.length) := (T.L i).comp (π i).KFinite.subtype
  have hmem (i) (v : (π i).KFinite) : v.val ∈ T.U i := by
    rw [hU i]
    exact v.2
  have hEinj (i) : Function.Injective (E i) := fun v w h =>
    Subtype.ext (hi i (hmem i v) (hmem i w) h)
  have hEs (i) (v : (π i).KFinite) := T.smooth_V i (E i v) (T.mem_L i _ (hmem i v))
  have hED (i) (X) (v : (π i).KFinite) :
      E i (blockDerivative (π i) X v) = rightDerivative (matrixModel F (B.size i)) X (E i v) := by
    simp only [E, LinearMap.comp_apply, Submodule.subtype_apply, blockDerivative_apply_coe]
    exact T.derivative_L i _ (hmem i v) X
  have hEK (i) (q : K[B.size i]) (v : (π i).KFinite) (m) :
      E i ((π i).gkRep q v) m = E i v (m * Unitary.toUnits q) :=
    congrFun (T.translate_L i v.val (hmem i v) (Unitary.toUnits q) q.2) m
  have hblock (i : Fin B.length) :
      ∃ W : Submodule ℂ (GeneralLinear (B.size i) F → ℂ), FiniteDimensional ℂ W ∧ W ≤ Im i ∧
        ∀ v ∈ Im i, ∀ a, (fun m => ∫ q, c i q * v (m * Unitary.toUnits q * a) ∂(ν i)) ∈ W := by
    obtain ⟨r, p, b, hb⟩ := (π i).exists_finiteCompactInterpolation (ν i) (hπ i) (c i) (hc i)
      (E i) (hEinj i) (hEs i) (hED i) (hEK i)
    let W := Submodule.span ℂ (Set.range fun j => E i (b j))
    refine ⟨W, FiniteDimensional.span_of_finite ℂ (Set.finite_range _), ?_, ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_map_of_mem (hmem i (b j))
    · rintro _ ⟨v, hv, rfl⟩ a
      let u : (π i).KFinite := ⟨v, hU i ▸ hv⟩
      have heq : (fun m => ∫ q, c i q * T.L i v (m * Unitary.toUnits q * a) ∂(ν i)) =
          ∑ j : Fin r, compactWeightedTranslate (ν i) (c i)
            (fun q => p j * Unitary.toUnits q) (E i u) a • E i (b j) := by
        funext m
        change (∫ q, c i q * E i u (m * Unitary.toUnits q * a) ∂(ν i)) = _
        have h := hb (E i) (hEs i) (hED i) (hEK i) u m
        have ha := congrFun h a
        simpa only [compactWeightedTranslate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm (E i (b _) _)] using ha
      rw [heq]
      exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  choose W hW hWI hWA using hblock
  let : ∀ i, FiniteDimensional ℂ (W i) := hW
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i]) := fun _ => compactSpace_unitaryMatrices
  refine ⟨leviSpan W, finiteDimensional_leviSpan W, leviSpan_mono hWI, ?_⟩
  intro f hf g
  let a := κ.leviPart B g
  let z := inducingCharacter B s a
  let φ := tensorOp T.L (slice B s f (κ.part g))
  have hφ : φ ∈ leviSpan Im := tensorOp_mem (fun _ _ hv => Submodule.mem_map_of_mem hv)
    (T.slice_mem_of_mem_compact hf (κ.part_mem g))
  have hIm (i) (u) (hu : u ∈ Im i) : Continuous u := by
    obtain ⟨v, hv, rfl⟩ := hu
    exact (T.smooth_V i _ (T.mem_L i v hv)).continuous
  have hav := integral_prodWeight_mem_leviSpan ν c (fun _ q => Unitary.toUnits q)
    (fun _ => continuous_unitary_toUnits) a hIm (fun i u hu => hWA i u hu (a i)) hφ
  have heq : (fun m => leviCompactTest ν c (slice B s (T.transfer κ f) g) m 1) =
      z • prodWeightAverage ν c (fun _ q => Unitary.toUnits q) a φ := by
    funext m
    rw [T.transfer_slice_eq κ hf g]
    simp only [leviCompactTest, prodWeightAverage, mul_one, Pi.smul_apply, smul_eq_mul,
      show inducingCharacter B s (κ.leviPart B g) = z from rfl,
      mul_left_comm (compactProductWeight c _), integral_const_mul]
    rfl
  rw [heq]
  exact (leviSpan W).smul_mem _ hav

end Langlands.NormalizedIntertwining.Archimedean.LeviTensor

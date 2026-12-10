import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation

/-! Induction of singleton real standard blocks as an equality of function spaces. -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {B : BlockShape N}

/-- The actual smooth blocks associated to singleton real standard modules. -/
def realStandardSingletonBlocks (B : BlockShape N) (x : Fin B.length → RealBlock) : Blocks ℝ B :=
  fun i => realStandardBlock (B.size i) [x i]

private theorem tensorOp_id_on_leviSpan {U : ∀ i : Fin B.length,
    Submodule ℂ (Langlands.GeneralLinear (B.size i) ℝ → ℂ)} {φ : B.Levi ℝ → ℂ}
    (hφ : φ ∈ leviSpan U) : tensorOp (fun _ => LinearMap.id) φ = φ := by
  refine leviSpan_induction (p := fun ψ => tensorOp (fun _ => LinearMap.id) ψ = ψ)
    (fun w _ => ?_) (map_zero _) (fun u v hu hv => ?_) (fun a v hv => ?_) hφ
  · rw [tensorOp_prodFun]
    rfl
  · rw [map_add, hu, hv]
  · rw [map_smul, hv]

private theorem transfer_eq_self {s : Fin B.length → ℂ}
    {V : ∀ i, Submodule ℂ (Langlands.GeneralLinear (B.size i) ℝ → ℂ)}
    (D : TransferData ℝ B s V) (hD : ∀ i, D.L i = LinearMap.id)
    (κ : CompactFactor ℝ N) {f : Langlands.GeneralLinear N ℝ → ℂ} (hf : f ∈ D.S) :
    D.transfer κ f = f := by
  funext g
  rw [TransferData.transfer_apply, show D.L = (fun _ => LinearMap.id) from funext hD,
    tensorOp_id_on_leviSpan (D.slice_mem_of_mem_compact hf (κ.part_mem g)),
    apply_eq_slice_part s κ (D.invariant f hf) g]

/-- When the ranks match the block sizes, the compact-finite normalized induction of the
singleton standard blocks equals the `O(N)`-finite submodule of the real standard module
of the twisted list, as a complex submodule of scalar functions on `GL_N(ℝ)`. -/
theorem inducedKFinite_realStandardSingletonBlocks (x : Fin B.length → RealBlock)
    (hx : ∀ i, (x i).rank = B.size i) (s : Fin B.length → ℂ) :
    inducedKFinite (realStandardSingletonBlocks B x) s =
      kFiniteFunctions (realStandardModule N (realTwistedList x s)) (unitaryCompact ℝ N) := by
  let δ := realStandardSingletonBlocks B x
  let V := realStandardModule N (realTwistedList x s)
  let U (i : Fin B.length) := kFiniteFunctions (realStandardModule (B.size i) [x i])
    (unitaryCompact ℝ (B.size i))
  let κ := realCompactFactor N
  have hU (i) (v) (hv : v ∈ U i) := contMDiff_of_mem_realStandardModule hv.1
  apply le_antisymm
  · intro f hf
    let D : TransferData ℝ B s U := inducedTransferData s δ hU (fun _ => LinearMap.id)
      (fun _ _ hv => hv) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    have he := transfer_eq_self D (fun _ => rfl) κ hf
    rw [← he]
    exact D.transfer_mem_kFiniteFunctions κ hf (transfer_mem_realStandardModule x s hx D κ hf)
  · intro f hf
    let D : TransferData ℝ B s (fun i => (δ i).KFinite) :=
      restrictionTransferData s (χ := realPositionCharacter (realTwistedList x s))
        (χb := fun j => realPositionCharacter [x j]) (realPositionCharacter_twistedList x s hx)
        (fun j a => RealLeviSlices.realPositionCharacter_one _ _)
        (kFiniteFunctions V (unitaryCompact ℝ N)) (fun _ hh => hh.1.1)
        (fun _ hh => hh.2)
        (fun _ hh k hk => rightTranslation_mem_kFiniteFunctions V _
          (fun k _ f h => rightTranslation_mem_realStandardModule_of_mem h k) hh hk)
        (fun _ hh X => ⟨rightDerivative_mem_realStandardModule_of_mem hh.1 X,
          rightDerivative_mem_kFiniteFunctions_realStandardModule _ _ hh X |>.2⟩)
        U (fun i f hh => blockRestriction_mem_kFiniteFunctions x s hx hh i)
        hU hU (fun _ => LinearMap.id) (fun _ _ hv => hv)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    have he := transfer_eq_self D (fun _ => rfl) κ hf
    rw [← he]
    exact D.transfer_mem_inducedKFinite κ hf

end Langlands.NormalizedIntertwining.Archimedean

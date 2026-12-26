import Langlands.Stabilization.Local.Weighted.Expansions.SourceFibre

/-! # A single filter for the semisimple support of a coefficient -/

open Filter
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm

universe u v w z t

/-- For clopen cutoffs over a zero-dimensional Hausdorff parameter space and a
finite set `S` of parameter values, the distributions supported over `S` are
those factoring through the local quotient at the supremum filter of the fibres. -/
private theorem clopen_fibre {A : Tests.{u,v}} {X T : Type*} [TopologicalSpace T]
    [ZeroDimensionalSpace T] [T2Space T] (P : ClopenTests A X T) {S : Set T} (h : S.Finite) :
    P.supported S = geometricAt A (supportFilter P.index S) := by
  rw [P.supported_eq_annihilator h, geometricAt]
  congr 1
  ext f
  simp only [ClopenTests.away, Submodule.mem_iInf]
  change (∀ c ∈ S, ∀ᶠ i in classFilter P.index c, A.eval i f = 0) ↔
    ∀ᶠ i in supportFilter P.index S, A.eval i f = 0
  simp only [supportFilter, Filter.eventually_iSup]

/-- With the diagonal rows every geometric distribution at `p` is already stable:
a test killed by every diagonal row vanishes at every regular index. -/
theorem diagonal_fibre (A : Tests.{u,v}) (p : Filter A.Index) :
    stableFibre p (diagonalRows A) = geometricAt A p := by
  apply inf_eq_left.mpr
  intro δ hδ
  apply (Submodule.mem_dualAnnihilator δ).mpr
  intro f hf
  apply (Submodule.mem_dualAnnihilator δ).mp hδ
  apply Eventually.of_forall
  intro i
  simp only [stableKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hf
  have he := hf i
  simpa only [stableRow, diagonalRows, Finsupp.linearCombination_single, one_smul] using he

/-- Proof of `SourceFibreStatement` in its full universe generality. -/
theorem sourceFibre : SourceFibreStatement.{u,v,w,z,t} := by
  constructor
  · intro F _ _ _ _ T _ _ _ S hS
    constructor
    · intro M O P h R ho
      exact (sourceOver_eq M P h R ho).trans (clopen_fibre _ hS)
    · intro Y O P h R ho
      rw [diagonal_fibre]
      exact (stableOver_eq Y P h R ho).trans (clopen_fibre _ hS)
  · intro A D D' h T _ _ r U _ _ U' _ _ e x f
    subst D'
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul u q =>
      obtain ⟨d, rfl⟩ := (testAnnihilator (D.subtype.flip.comp r)).mkQ_surjective q
      change d.val (r f) • e u = e (d.val (r f) • u)
      rw [map_smul]

end Langlands.Stabilization.Local.Weighted.Expansions

import Langlands.Geometry.Building.GeneralLinearTree.Assembly
import Langlands.Geometry.Building.LatticeTree

/-! # The tree of `GL_2` for KP building data

This file proves the two propositions of `Langlands.Geometry.Building.GeneralLinearTreeStatement`
for every nonarchimedean local field `F` and every building datum `D` of `G = GL_2` over `F`
satisfying the one-group axioms:

* `generalLinearTwoTree`: the chamber-vertex graph of the reduced building is a tree in which
  every vertex has `q + 1` neighbours, and every chamber is incident to exactly two vertices,
  which are adjacent (`GeneralLinearTwoTreeStatement`);
* `generalLinearTwoLatticeClass`: the vertices are in `G(F)`-equivariant bijection with the
  homothety classes of `𝒪[F]`-lattices in `F²`, adjacency is `𝔪 L ⊊ L' ⊊ L`, and the parahoric
  of a vertex is the stabilizer of any representative lattice
  (`GeneralLinearTwoLatticeClassStatement`).

`latticeTreeInput F` assembles the lattice facts of `Langlands.Geometry.Building.LatticeTree`
into the structure `GeneralLinearTree.LatticeTreeInput F`; with a chart from
`GeneralLinearTree.nonempty_treeChart`, the theorems `GeneralLinearTree.treeStatement_of_input`
and `GeneralLinearTree.latticeClassStatement_of_input` give the two propositions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open BruhatTits.IntegralModels GeneralLinearParahoric

namespace GeneralLinearTree

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem uniformizerInt_coe_eq :
    (LatticeTree.uniformizerInt F : F) = (SplitTorusValuation.uniformizerUnit F : F) := by
  rw [LatticeTree.uniformizerInt_coe, SplitTorusValuation.uniformizerUnit_val]

/-- The lattice facts of `Langlands.Geometry.Building.LatticeTree`, with `std = 𝒪[F]²`. -/
def latticeTreeInput : LatticeTreeInput F where
  std := LatticeTree.stdLattice F
  exists_smul_std := LatticeTree.exists_smul_stdLattice
  smul_std_eq_iff k := by
    rw [LatticeTree.smul_stdLattice_eq_iff, mem_integralPoints_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hu.symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, hu.symm⟩
  mk_eq_of_stabilizer_eq _ _ h := LatticeTree.mk_eq_mk_iff_stabilizer_eq.2 h
  maximalIdeal_smul_std_lt :=
    (maximalIdeal_smul_lt_glImage_diagPow_lt (fun _ => LatticeTree.mem_stdLattice)
      (LatticeTree.uniformizerInt_irreducible F) (uniformizerInt_coe_eq F)).1
  smul_std_lt :=
    (maximalIdeal_smul_lt_glImage_diagPow_lt (fun _ => LatticeTree.mem_stdLattice)
      (LatticeTree.uniformizerInt_irreducible F) (uniformizerInt_coe_eq F)).2
  exists_smul_std_pair _ _ h1 h2 := LatticeTree.exists_smul_eq_of_lt h1 h2
    (LatticeTree.uniformizerInt_irreducible F)
    (coe_toMatrixGL_diagPow_one (uniformizerInt_coe_eq F))
  graph := LatticeTree.latticeGraph F
  graph_adj _ _ := LatticeTree.latticeGraph_adj
  isTree := LatticeTree.latticeGraph_isTree
  encard_neighborSet := LatticeTree.encard_neighborSet

end GeneralLinearTree

/-- **The tree of `GL_2`.** -/
theorem generalLinearTwoTree : GeneralLinearTwoTreeStatement.{u} := by
  intro F _ _ _ _ D hD
  obtain ⟨T⟩ := GeneralLinearTree.nonempty_treeChart D hD
  exact GeneralLinearTree.treeStatement_of_input (GeneralLinearTree.latticeTreeInput F) T hD

/-- **The vertices of the tree of `GL_2` are the homothety classes of lattices.** -/
theorem generalLinearTwoLatticeClass : GeneralLinearTwoLatticeClassStatement.{u} := by
  intro F _ _ _ _ D hD
  obtain ⟨T⟩ := GeneralLinearTree.nonempty_treeChart D hD
  exact GeneralLinearTree.latticeClassStatement_of_input (GeneralLinearTree.latticeTreeInput F) T
    hD

end Langlands.Geometry.Building

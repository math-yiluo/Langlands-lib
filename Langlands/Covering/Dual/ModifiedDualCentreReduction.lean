import Langlands.Covering.Dual.ModifiedDualCentre
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterStatement
import Langlands.GroupScheme.Reductive.Semisimple

/-! # The centre model is the scheme-theoretic centre of the pinned dual group

Granting `SplitRootKernelCenterStatement` (the centre of a split connected reductive group over
a field is the common kernel of its roots in a split maximal torus), the closed subgroup
`modifiedDualCentreHom` of `modifiedDualGroup` represents the whole scheme-theoretic centre of the
pinned dual group: it is closed, and its points over every test scheme are exactly the central
points. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Covering.BrylinskiDeligne
open Langlands.GroupScheme

namespace Langlands.Covering.Dual

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
  (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]
variable (k : Type u) [Field k] (b : P.Base)

/-- Every root of the pinned dual group at its split maximal torus is the root of
`modifiedDualPinning` at some index. -/
theorem exists_modifiedDualPinning_root_eq {α : characterLattice
      (modifiedDualPinning P Q n hn hQ b k).torus}
    (hα : α ∈ roots (modifiedDualPinning P Q n hn hQ b k).inclusion) :
    ∃ j, (modifiedDualPinning P Q n hn hQ b k).rootDatum.root j = α := by
  rw [← (modifiedDualPinning P Q n hn hQ b k).isRootDatum.2.1] at hα
  exact hα

/-- Every root of `modifiedDualPinning` is a root of the pinned dual group at its split maximal
torus. -/
theorem modifiedDualPinning_root_mem_roots (j : ι) :
    (modifiedDualPinning P Q n hn hQ b k).rootDatum.root j ∈
      roots (modifiedDualPinning P Q n hn hQ b k).inclusion := by
  rw [← (modifiedDualPinning P Q n hn hQ b k).isRootDatum.2.1]
  exact ⟨j, rfl⟩

open scoped CategoryTheory.MonObj in
/-- Granting `SplitRootKernelCenterStatement`, the diagonalizable group
`D(Y_{Q,n} / Y^{sc}_{Q,n})`, with its map to the pinned dual group through the split maximal
torus, represents the scheme-theoretic centre of the pinned dual group. -/
theorem isSchemeTheoreticCenter_modifiedDualCentreHom
    (h : SplitRootKernelCenterStatement.{u}) :
    IsSchemeTheoreticCenter (modifiedDualCentreHom P Q n hn hQ k b) := by
  refine ⟨isClosedSubgroup_modifiedDualCentreHom P Q n hn hQ k b, ?_⟩
  let p := modifiedDualPinning P Q n hn hQ b k
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro g
  rw [h k _ p.torus p.inclusion p.isConnectedReductive p.isSplitTorus p.isMaximalTorus U g,
    SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom, ?_, ?_⟩
    · rw [Category.assoc]
      rfl
    · intro α hα
      obtain ⟨j, rfl⟩ := exists_modifiedDualPinning_root_eq P Q n hn hQ k b hα
      exact (exists_modifiedDualCentreToTorus_iff_root P Q n hn hQ k U b _).1 ⟨x, rfl⟩ j
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨x, hx⟩ := (exists_modifiedDualCentreToTorus_iff_root P Q n hn hQ k U b t).2
      fun j => ht _ (modifiedDualPinning_root_mem_roots P Q n hn hQ k b j)
    refine ⟨x, ?_⟩
    rw [← hx]
    change x ≫ (modifiedDualCentreToTorus P Q n hn hQ k).hom.hom ≫ p.inclusion.hom.hom = _
    rw [Category.assoc]

/-- Granting `SplitRootKernelCenterStatement`, the centre model is central in the pinned dual
group. -/
theorem isCentral_modifiedDualCentreHom (h : SplitRootKernelCenterStatement.{u}) :
    IsCentral (modifiedDualCentreHom P Q n hn hQ k b) :=
  (isSchemeTheoreticCenter_modifiedDualCentreHom P Q n hn hQ k b h).isCentral

end Langlands.Covering.Dual

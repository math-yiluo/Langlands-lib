import Langlands.AbelianScheme.ComplexPeriodTorsion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.PathConnected

/-! # Local period bases in complex abelian families -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

variable {S : Over ComplexBase} (A : AbelianScheme S.left)

/-- The actual abelian scheme obtained by taking a complex fiber. -/
abbrev complexAbelianFiber (p : RationalPoint ℂ S) : AbelianScheme ComplexBase :=
  (baseChange p.left).obj A

/-- The total scheme of the abelian family considered over `Spec ℂ`. -/
abbrev complexAbelianTotal : Over ComplexBase :=
  Over.mk (A.X.hom ≫ S.hom)

/-- A point of a complex fiber projected to the actual total space. -/
def complexAbelianFiberPoint (p : RationalPoint ℂ S)
    (x : ComplexPoints (complexAbelianFiber A p)) :
    RationalPoint ℂ (complexAbelianTotal A) :=
  Over.homMk (x.toMul.left ≫ pullback.fst A.X.hom p.left) (by
    change (x.toMul.left ≫ pullback.fst A.X.hom p.left) ≫ A.X.hom ≫ S.hom =
      𝟙 ComplexBase
    have hx : x.toMul.left ≫ pullback.snd A.X.hom p.left = 𝟙 ComplexBase := Over.w x.toMul
    calc
      _ = (x.toMul.left ≫ pullback.snd A.X.hom p.left) ≫ p.left ≫ S.hom := by
        simp only [Category.assoc, ← pullback.condition_assoc]
      _ = _ := by
        rw [hx]
        exact (Category.id_comp (p.left ≫ S.hom)).trans (Over.w p))

variable {B : AbelianScheme ComplexBase} (u : ComplexExponential B)

/-- Multiplication by `i` in the real extension of an integral period basis. -/
def complexStructureInPeriodBasis {r : ℕ} (b : Module.Basis (Fin r) ℤ u.periodLattice) :
    Matrix (Fin r) (Fin r) ℝ :=
  let e := (b.ofZLatticeBasis ℝ u.periodLattice).equivFun
  fun i j => e (Complex.I • e.symm (Pi.single j 1)) i

variable (system : ComplexExponentialSystem)

/-- One local integral period basis for the fibers of the actual abelian family.
The same basis describes the real complex structures, the transported
endomorphisms and the torsion points of every positive order. -/
structure ComplexPeriodNeighborhood (p : RationalPoint ℂ S) where
  neighborhood : Set (RationalPoint ℂ S)
  isOpen : @IsOpen _ (rationalSchemeTopology ℂ S) neighborhood
  isPathConnected : @IsPathConnected _ (rationalSchemeTopology ℂ S) neighborhood
  mem : p ∈ neighborhood
  rank : ℕ
  periodBasis (q : neighborhood) :
    Module.Basis (Fin rank) ℤ (system.obj (complexAbelianFiber A q.val)).periodLattice
  continuous_complexStructure :
    letI := rationalSchemeTopology ℂ S
    Continuous (fun q : neighborhood =>
      complexStructureInPeriodBasis (system.obj (complexAbelianFiber A q.val)) (periodBasis q))
  continuous_endomorphism (f : A ⟶ A) :
    letI := rationalSchemeTopology ℂ S
    Continuous (fun (q : neighborhood) =>
      (fun i j => (periodBasis q).repr
        (system.periodMap ((baseChange q.val.left).map f) (periodBasis q j)) i) :
        neighborhood → Matrix (Fin rank) (Fin rank) ℤ)
  continuous_torsion (n : ℕ) (hn : 0 < n) (i : Fin rank) :
    letI := rationalSchemeTopology ℂ S
    letI := rationalSchemeTopology ℂ (complexAbelianTotal A)
    Continuous (fun q : neighborhood =>
      let Aq := complexAbelianFiber A q.val
      let tq := (system.obj Aq).periodTorsionMap n hn (periodBasis q i)
      complexAbelianFiberPoint A q.val
        (GroupScheme.Tate.toSection Aq.toGrp complexTest n tq))

/-- Local variation of the periods of an abelian scheme on the canonical
complex point topology. The period lattices belong to the supplied
normalized complex exponential system. -/
def ComplexPeriodFamiliesStatement : Prop :=
  ∀ (system : ComplexExponentialSystem) (S : Over ComplexBase)
    [Smooth S.hom] [IsSeparated S.hom] [QuasiCompact S.hom]
    (A : AbelianScheme S.left) (p : RationalPoint ℂ S),
    Nonempty (ComplexPeriodNeighborhood A system p)

end Langlands.AbelianScheme

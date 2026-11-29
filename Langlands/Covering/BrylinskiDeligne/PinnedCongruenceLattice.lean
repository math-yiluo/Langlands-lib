import Langlands.Covering.BrylinskiDeligne.CongruenceLattice
import Langlands.Covering.BrylinskiDeligne.QuadraticForm
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # The degree congruence lattice of a split pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Covering.BrylinskiDeligne

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (Q : QuadraticForm ℤ (cocharacterLattice p.torus)) (n : ℕ)

/-- The degree congruence lattice defined by the polarization of `Q` on the actual
cocharacters of the pinned torus. -/
def cocharacterCongruenceLattice : Submodule ℤ (cocharacterLattice p.torus) :=
  congruenceLattice Q.polarBilin n

@[simp] theorem mem_cocharacterCongruenceLattice {y : cocharacterLattice p.torus} :
    y ∈ cocharacterCongruenceLattice p Q n ↔
      ∀ z : cocharacterLattice p.torus, (n : ℤ) ∣ Q.polarBilin y z :=
  Iff.rfl

/-- The inclusion of the degree congruence lattice into the full cocharacter lattice. -/
abbrev cocharacterCongruenceInclusion :
    cocharacterCongruenceLattice p Q n →ₗ[ℤ] cocharacterLattice p.torus :=
  (cocharacterCongruenceLattice p Q n).subtype

theorem cocharacterCongruenceInclusion_injective :
    Function.Injective (cocharacterCongruenceInclusion p Q n) :=
  (cocharacterCongruenceLattice p Q n).subtype_injective

private theorem pinnedCocharacterLattice_free : Module.Free ℤ (cocharacterLattice p.torus) := by
  let := p.isSplitTorus.finite_cocharacterLattice
  let := p.isSplitTorus.torsionFree_cocharacterLattice
  exact Module.free_of_finite_type_torsion_free'

instance cocharacterCongruenceLattice_finite : Module.Finite ℤ (cocharacterCongruenceLattice p Q n) := by
  let := p.isSplitTorus.finite_cocharacterLattice
  exact congruenceLattice_finite Q.polarBilin n

instance cocharacterCongruenceLattice_free : Module.Free ℤ (cocharacterCongruenceLattice p Q n) := by
  let := p.isSplitTorus.finite_cocharacterLattice
  let := pinnedCocharacterLattice_free p
  exact congruenceLattice_free Q.polarBilin n

theorem cocharacterCongruenceLattice_finrank (hn : 0 < n) :
    Module.finrank ℤ (cocharacterCongruenceLattice p Q n) =
      Module.finrank ℤ (cocharacterLattice p.torus) := by
  let := p.isSplitTorus.finite_cocharacterLattice
  let := pinnedCocharacterLattice_free p
  exact congruenceLattice_finrank Q.polarBilin n hn

theorem cocharacterCongruenceLattice_finiteQuotient (hn : 0 < n) :
    Finite (cocharacterLattice p.torus ⧸ cocharacterCongruenceLattice p Q n) := by
  let := p.isSplitTorus.finite_cocharacterLattice
  let := pinnedCocharacterLattice_free p
  exact congruenceLattice_finiteQuotient Q.polarBilin n hn

variable (hB : ∀ (w : p.rootDatum.weylGroup.op) (y z : cocharacterLattice p.torus),
  Q.polarBilin (p.rootDatum.weylGroupCorootRep w y) (p.rootDatum.weylGroupCorootRep w z) =
    Q.polarBilin y z)

/-- The cocharacter Weyl representation restricted to the degree congruence lattice. -/
def cocharacterCongruenceWeylRep :
    Representation ℤ p.rootDatum.weylGroup.op (cocharacterCongruenceLattice p Q n) :=
  p.rootDatum.weylGroupCorootRep.subrepresentation _ (by
    intro w y hy
    let ρ := p.rootDatum.weylGroupCorootRep
    let e := LinearEquiv.ofBijective (ρ w) (ρ.apply_bijective w)
    change e y ∈ cocharacterCongruenceLattice p Q n
    exact (apply_mem_congruenceLattice_iff Q.polarBilin n e (hB w) y).2 hy)

@[simp] theorem cocharacterCongruenceInclusion_weylRep
    (w : p.rootDatum.weylGroup.op) (y : cocharacterCongruenceLattice p Q n) :
    cocharacterCongruenceInclusion p Q n (cocharacterCongruenceWeylRep p Q n hB w y) =
      p.rootDatum.weylGroupCorootRep w (cocharacterCongruenceInclusion p Q n y) :=
  rfl

/-- The restricted Weyl action for a bundled Weyl-invariant quadratic form. -/
abbrev WeylInvariantQuadraticForm.congruenceWeylRep {p : SplitPinning G}
    (q : WeylInvariantQuadraticForm p) (n : ℕ) :
    Representation ℤ p.rootDatum.weylGroup.op (cocharacterCongruenceLattice p q.form n) :=
  cocharacterCongruenceWeylRep p q.form n q.weyl_invariant.polarization_invariant

end Langlands.Covering.BrylinskiDeligne

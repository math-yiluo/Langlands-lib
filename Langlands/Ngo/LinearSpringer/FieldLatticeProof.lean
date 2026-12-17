import Langlands.Ngo.LinearSpringer.FieldLattice
import Langlands.Ngo.LinearSpringer.GrassmannianLatticeProof

/-! # From matrix cosets to the field points of the lattice functor -/

universe u

namespace Langlands.Ngo.LinearSpringer

open Langlands.GroupScheme

variable {K : Type u} [Field K] {n : ℕ}

/-- Over the discrete valuation ring `K[[t]]` a lattice is automatically free. -/
theorem disc_isLattice_iff (L : Loop.DiscSubmodule n K) :
    Loop.IsLattice L ↔ Submodule.IsLattice (LaurentSeries K) L := by
  constructor
  · intro h
    exact ⟨Module.Finite.iff_fg.mp h.finite, h.full⟩
  · intro h
    have : Module.Free (PowerSeries K) L := Submodule.IsLattice.free (LaurentSeries K) L
    exact ⟨Module.Finite.iff_fg.mpr h.fg, inferInstance, h.span_eq_top⟩

theorem fieldLattice : FieldLatticeStatement.{u} := by
  intro K _ n
  obtain ⟨heq, hmem, hex⟩ := grassmannianLattice K n
  let f : Grassmannian K n → Loop.Lattice n K :=
    Quotient.lift (fun g => ⟨latticeOf g, (disc_isLattice_iff _).mpr (hmem g)⟩)
      (fun g h hgh => Subtype.ext ((heq g h).mpr (Quotient.sound hgh)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro g h hgh
      exact (heq g h).mp (congrArg Subtype.val hgh)
    · intro L
      obtain ⟨g, hg⟩ := hex L.val ((disc_isLattice_iff _).mp L.property)
      exact ⟨g, Subtype.ext hg⟩
  exact ⟨disc_isLattice_iff, Equiv.ofBijective f hf, fun _ => rfl⟩

end Langlands.Ngo.LinearSpringer

import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetFixer

/-! # Lattice transport by a carrying element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart

/-- A carrying element moves each coordinate lattice at `v` onto the one at `w`. -/
theorem Carries.smul_mem_lattice_iff {C : Chart R P} {v w : ToralPoint D ℚ}
    {g : rationalPoints C.G} (hg : C.Carries v w g) (f : C.Coordinates) (d : ℚ)
    (X : RationalLie.Space C.G) : g • X ∈ f.lattice w d ↔ X ∈ f.lattice v d := by
  rw [← f.splitBound_iff, extend_smul, ← f.splitBound_iff]
  exact hg.bounds d _

/-- A carrying element moves each strict coordinate lattice at `v` onto the one at `w`. -/
theorem Carries.smul_mem_strict_iff {C : Chart R P} {v w : ToralPoint D ℚ}
    {g : rationalPoints C.G} (hg : C.Carries v w g) (f : C.Coordinates) (d : ℚ)
    (X : RationalLie.Space C.G) : g • X ∈ f.strict w d ↔ X ∈ f.strict v d := by
  constructor
  · intro h
    obtain ⟨δ, hδ, h'⟩ := f.exists_lattice_of_mem_strict h
    exact f.lattice_add_le_strict hδ ((hg.smul_mem_lattice_iff f (d + δ) X).mp h')
  · intro h
    obtain ⟨δ, hδ, h'⟩ := f.exists_lattice_of_mem_strict h
    exact f.lattice_add_le_strict hδ ((hg.smul_mem_lattice_iff f (d + δ) X).mpr h')

end Chart
end Langlands.Endoscopy.Weighted.Facet

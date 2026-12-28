import Langlands.Endoscopy.Weighted.FacetFixerSteps
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetModelPieces

/-! # The index of a nearby full fixer from a residual action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v w : ToralPoint D ℚ} {e : ℕ}

/-- The simultaneous stabilizer in the residual group at `v` of the support
conditions testing the lattices at `w` on the grid of denominator `e`. -/
def Residual.stepStabilizer (M : Residual t v) (e : ℕ) (w : ToralPoint D ℚ) : Subgroup M.H where
  carrier := {g | ∀ d s : ℚ, (∀ (a : Option R) (z : ℚ), OnGrid e z →
      (cuts R a (w, d) ≤ z → cuts R a (v, s) ≤ z) ∧
      (cuts R a (v, s) < z → cuts R a (w, d) ≤ z)) →
    ∀ X : t.grade v s, g • X ∈ t.allowed w d v s ↔ X ∈ t.allowed w d v s}
  one_mem' := fun _ _ _ _ => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh d s hc X
    rw [mul_smul]
    exact (hg d s hc _).trans (hh d s hc X)
  inv_mem' := by
    intro g hg d s hc X
    simpa only [smul_inv_smul] using (hg d s hc (g⁻¹ • X)).symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {f : C.Coordinates} {M : Residual t v} {b : Words W} {N : ℕ}

namespace Chart.Coordinates.Reduction

private theorem lattice_iff (f : C.Coordinates) {g : rationalPoints C.G} (hg : g ∈ C.fixer v)
    (d : ℚ) (X : RationalLie.Space C.G) : g • X ∈ f.lattice v d ↔ X ∈ f.lattice v d := by
  rw [← f.splitBound_iff, ← f.splitBound_iff, C.extend_smul]
  exact ((C.fixes_iff v g).mp hg).2 d _

private theorem reduce_action (U : f.Reduction M) (hC : C.Realizes t) (hv : t.Position v)
    (g : C.fixer v) (s : ℚ) (X : f.lattice v s) :
    f.reduce v s t (hC.leading_range s hv f).le ⟨g.val • X.val, f.smul_mem_lattice g.property X.property⟩ =
      U.red g • f.reduce v s t (hC.leading_range s hv f).le X :=
  U.equivariant s g X ⟨_, f.smul_mem_lattice g.property X.property⟩ rfl
    ((hC.leading_range s hv f).le ⟨X, rfl⟩)
    ((hC.leading_range s hv f).le ⟨⟨_, f.smul_mem_lattice g.property X.property⟩, rfl⟩)

/-- The inverse image of the residual stabilizer is the intersection with
`C.fixer w` inside the full fixer at `v`. -/
theorem comap_stepStabilizer (U : f.Reduction M) (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b) (hC : C.Realizes t)
    (hv : t.Position v) (hw : t.Position w) (he : 0 < e) (hg : f.Gridded e)
    (h : NoCrossing R e v w) :
    (M.stepStabilizer e w).comap U.red = (C.fixer w).subgroupOf (C.fixer v) := by
  ext g
  constructor
  · intro hr
    change U.red g ∈ M.stepStabilizer e w at hr
    change C.Fixes w g.val
    refine (FixesRational.fixesRational hp hn hb hC hw g.val).mpr
      ⟨((C.fixes_iff v g.val).mp g.property).1, fun d X => ?_⟩
    rw [f.splitBound_iff, f.splitBound_iff]
    obtain ⟨s, hc⟩ := h.exists_cut he d
    obtain ⟨hle, hdet⟩ := hg.detect hc (hC.leading_range s hv f).le
    by_cases hX : X ∈ f.lattice v s
    · let Y : f.lattice v s := ⟨X, hX⟩
      have hy := hdet ⟨_, f.smul_mem_lattice g.property Y.property⟩
      rw [U.reduce_action hC hv g s Y, hr d s hc, ← hdet Y] at hy
      exact hy
    · exact iff_of_false (fun h' => hX ((lattice_iff f g.property s X).mp (hle h')))
        (fun h' => hX (hle h'))
  · intro hwg
    change g.val ∈ C.fixer w at hwg
    change U.red g ∈ M.stepStabilizer e w
    intro d s hc Z
    obtain ⟨X, rfl⟩ := f.reduce_surjective v s t (hC.leading_range s hv f) Z
    have hdet := (hg.detect hc (hC.leading_range s hv f).le).2
    rw [← U.reduce_action hC hv g s X, ← hdet, ← hdet]
    exact lattice_iff f hwg d X.val

/-- Compute `[K_v : K_v ∩ K_w]` by a single index in the common finite group. -/
theorem relIndex_eq_stepStabilizer (U : f.Reduction M) (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b) (hC : C.Realizes t)
    (hv : t.Position v) (hw : t.Position w) (he : 0 < e) (hg : f.Gridded e)
    (h : NoCrossing R e v w) :
    (C.fixer w).relIndex (C.fixer v) = (M.stepStabilizer e w).index := by
  rw [Subgroup.relIndex, ← U.comap_stepStabilizer hp hn hb hC hv hw he hg h,
    Subgroup.index_comap_of_surjective _ U.onto]

end Chart.Coordinates.Reduction
end Langlands.Endoscopy.Weighted.Facet

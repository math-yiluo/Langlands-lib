import Langlands.Stabilization.Geometric.Descent.UnipotentLift
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.RationalUnipotentOrbit

/-! # Unipotent lifts from rational representatives -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.RationalOrbit

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
    (a : RationalOrbit ζ S) {K : Levels (H.component a.i).G}
    (hU : RationalUnipotentOrbitStatement.{u}) (hK : HyperspecialOutside S K)
    (hu : (H.component a.i).Unipotent a.x)

include hU hK hu in
theorem unipotentAt :
    D.orbital a.orbitalClass ∈ D.ΓunipAt (H.indices S a.i) ∧
    (∀ v : S, ((H.localGroup v.val).component (H.indices S a.i v)).Unipotent
      (a.heightPoint.val v)) ∧
    ∀ y : H.ComponentPoints S (H.indices S a.i),
      (∀ v : S, ((H.localGroup v.val).component (H.indices S a.i v)).Unipotent (y v)) →
      (⟨H.indices S a.i, y⟩ : H.Points S) ∈ a.orbitalClass.val → IsConj y a.heightPoint.val := by
  have h := (hU D a K hK).2.2 1 (by simpa only [map_one, inv_one, one_mul] using hu)
  simp only [map_one, inv_one, one_mul] at h
  refine ⟨?_, h.2.2.2.2.1, ?_⟩
  · change (D.semisimple (D.orbital a.orbitalClass)).val = _
    rw [a.semisimple_orbital D]
    change Z.orbit (Z.domain S) (H.indices S a.i) (H.rationalAt S a.i a.s) = _
    rw [← h.1, map_one]
  · intro y hy hm
    obtain ⟨g, hg⟩ := (h.2.2.2.2.2 y hy).mp hm
    exact IsConj.symm (isConj_iff.mpr ⟨g.val, hg.symm⟩)

variable {m : OrbitalLift.QuotientMeasure a.heightPoint} {r : ℂˣ}
    (hm : a.HasOrbitalRatio D m r)

/-- Localize a rational unipotent representative with its chosen orbital measure. -/
def unipotentLift (hU : RationalUnipotentOrbitStatement.{u}) (hK : HyperspecialOutside S K)
    (hu : (H.component a.i).Unipotent a.x) (hm : a.HasOrbitalRatio D m r) :
    UnipotentLift D (H.indices S a.i) where
  point := a.heightPoint
  unipotent := (a.unipotentAt D hU hK hu).2.1
  orbit := a.orbitalClass
  identity := (a.unipotentAt D hU hK hu).1
  measure := m
  ratio := r
  normalized := hm

theorem detectsConjugacy : (a.unipotentLift D hU hK hu hm).DetectsConjugacy :=
  (a.unipotentAt D hU hK hu).2.2

end Langlands.Stabilization.Geometric.Descent.RationalOrbit

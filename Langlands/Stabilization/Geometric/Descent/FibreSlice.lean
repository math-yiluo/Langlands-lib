import Langlands.Stabilization.Geometric.Descent.FibreRepresentatives
import Langlands.Stabilization.Geometric.Descent.JordanLabels
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection

/-! # Ordinary Jordan slices from the local quotient class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {Z : GlobalCentralTorus H} {ζ : Z.Character}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)

theorem semisimple_of_mem_class {W : GlobalCentralTorus G} {ω : W.Character}
    {c : ω.SS S} {a : G.Points S} (ha : a ∈ c.val) (v : S) :
    ((G.localGroup v.val).component (a.1 v)).Semisimple (a.2 v) := by
  obtain ⟨j, x, hx, hs, _⟩ := c.property
  rw [hx] at ha
  obtain ⟨z, g, rfl⟩ := ha
  let L := W.localTorus v.val
  have hc := (hs v).of_isConj
    (show IsConj (x.val v) (MulAut.conj g.val x.val v) from isConj_iff.mpr ⟨g.val v, rfl⟩)
  exact (L.semisimple_embed (j v) (z v)).mul_of_commute hc
    (commute_of_mem_center (L.central (j v) _ (z v)) _)

include hS

theorem projectClass_eq_iff_mem_heightOrbit (q : GlobalCentralExtension G Q)
    (p : G.Points S) (j : G.Indices S) (x : G.ComponentPoints S j) :
    projectClass q p = projectClass q ⟨j, x⟩ ↔
      p ∈ q.globalKernel.orbit (q.globalKernel.domain S) j x := by
  refine ⟨fun he => ?_, projectClass_of_mem_orbit q⟩
  obtain ⟨z, g, rfl⟩ := (projectClass_eq_iff_mem_orbit q p j x).mp he
  obtain ⟨a, ha⟩ := (q.globalKernel.heightCorrection hS).conjugator j x
    (MulAut.conj g.val x) (fun v => isConj_iff.mpr ⟨g.val v, rfl⟩)
  exact ⟨z, a, by rw [ha]⟩

theorem projectClass_eq_quotientClass_iff (c : χ.SS S) (p : G.Points S) :
    projectClass q p = quotientClass q c ↔ p ∈ c.val := by
  obtain ⟨j, x, hx, _⟩ := c.property
  have hm : (⟨j, x.val⟩ : G.Points S) ∈ c.val := by
    rw [hx]
    exact q.globalKernel.mem_orbit _ _ _
  rw [← projectClass_eq q c _ hm, hx]
  exact projectClass_eq_iff_mem_heightOrbit hS q p j x.val

theorem quotientClass_injective (χ : q.globalKernel.Character) :
    Function.Injective (quotientClass q (S := S) (ζ := χ)) := by
  intro c c' h
  apply Subtype.ext
  ext p
  rw [← projectClass_eq_quotientClass_iff hS c, ← projectClass_eq_quotientClass_iff hS c', h]

theorem orbit_eq_of_projectClass (c : χ.SS S) (x : G.ComponentPoints S j)
    (hx : quotientClass q c = projectClass q ⟨j, x⟩) :
    c.val = q.globalKernel.orbit (q.globalKernel.domain S) j x := by
  ext p
  rw [← projectClass_eq_quotientClass_iff hS, hx, projectClass_eq_iff_mem_heightOrbit hS]

theorem JordanSlice.mem_ordinaryLabels_iff {x : Q.ComponentPoints S (q.indicesAt S j)}
    {D : LocalDescendant q x k} (J : JordanSlice D χ ζ)
    (A : DistributionBasis χ S T) (e : A.Γ) :
    e.2 ∈ J.OrdinaryLabels A e.1 ↔
      quotientClass q (A.semisimple e) = ⟨q.indicesAt S j, ConjClasses.mk x⟩ := by
  refine ⟨fun h => J.ordinary_quotientClass A e.1 ⟨e.2, h⟩, fun he => ?_⟩
  apply orbit_eq_of_projectClass hS (A.semisimple e) J.s.val
  change quotientClass q (A.semisimple e) =
    ⟨q.indicesAt S j, ConjClasses.mk (q.pointsAt S j J.s.val)⟩
  rw [J.projects, he]

namespace RationalFibre.BoundedRep

variable {c : χ.SS S} {d : RationalFibre q c} {K : ∀ i, Levels (G.component i).G}
    (p : BoundedRep K d)

def heightPoint : q.globalKernel.domain S (G.indices S p.i) :=
  ⟨G.rationalAt S p.i p.s,
    q.globalKernel.rationalAt_mem_domain hS ((G.boundedOutside_iff p.i).mpr p.bounded)⟩

theorem orbit_eq :
    c.val = q.globalKernel.orbit (q.globalKernel.domain S) (G.indices S p.i)
      (G.rationalAt S p.i p.s) :=
  orbit_eq_of_projectClass hS c _ p.localizes

theorem semisimple_at (v : S) :
    ((G.localGroup v.val).component (G.indices S p.i v)).Semisimple
      (G.rationalAt S p.i p.s v) := by
  have hm : (⟨G.indices S p.i, G.rationalAt S p.i p.s⟩ : G.Points S) ∈ c.val := by
    rw [p.orbit_eq hS]
    exact q.globalKernel.mem_orbit _ _ _
  exact semisimple_of_mem_class (c := c) hm v

end RationalFibre.BoundedRep

theorem RationalFibre.BoundedRep.mem_ordinaryLabels {e : A.Γ}
    {d : RationalFibre q (A.semisimple e)} {K : ∀ i, Levels (G.component i).G}
    (p : RationalFibre.BoundedRep K d)
    {D : LocalDescendant q (q.quotientAt S p.i p.s) k} (J : JordanSlice D χ ζ) :
    e.2 ∈ J.OrdinaryLabels A e.1 :=
  (J.mem_ordinaryLabels_iff hS A e).mpr p.localizes

end Langlands.Stabilization.Geometric.Descent

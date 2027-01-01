import Langlands.Stabilization.Descent.ParticularProjection
import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction
import Langlands.Topology.ComplexCharacterExtension

/-! # Restriction to the active coroot lattice in the projection of MW VII.5 -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Descent.ParticularAdjoint

open _root_.CategoryTheory Multiplicative Global StableParameters DescentRefinement
open Elliptic TwistedElliptic GeometricRoot EndoscopicTorus ParticularProjection
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open scoped _root_.CategoryTheory.MonObj

universe u v w r i

variable {F : Type} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L} (m : T.Target)

/-- Coroot lattice generated in the fixed cover torus by the active orbits. -/
def Lattice : Submodule ℤ (Adelic.X T.Usc) :=
  Submodule.span ℤ {x | ∃ a : T.OrbitRoot, a.active m ∧ a.prePair.2 = x}

/-- Complex points of the dual of this lattice. -/
abbrev Point := Multiplicative ↥(Lattice m) →* ℂˣ

/-- Weight of an active orbit, with the scale of the pre-endoscopic coroot. -/
def weight (a : T.OrbitRoot) (ha : a.active m) : Lattice m :=
  ⟨a.prePair.2, Submodule.subset_span ⟨a, ha, rfl⟩⟩

/-- The inclusion on lattices, in multiplicative notation. -/
def includeWeight : Multiplicative ↥(Lattice m) →* Multiplicative (Adelic.X T.R.T) :=
  (toTorusX.comp (Lattice m).subtype).toAddMonoidHom.toMultiplicative

/-- The quotient on dual points by restriction of characters. -/
def π : TorusDualPoints T.choice →* Point m where
  toFun t := t.comp (includeWeight m)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem π_surjective : Function.Surjective (π m) := by
  intro s
  refine Langlands.Topology.exists_complex_character_extension (includeWeight m) ?_ s
  intro x y h
  exact congrArg ofAdd (Subtype.ext (toTorusX_injective (T := T) h) : x.toAdd = y.toAdd)

theorem π_invariant (t : TorusDualPoints T.choice) : π m (T.dualTwist t) = π m t := by
  refine MonoidHom.ext fun x => ?_
  change t (ofAdd (T.twistX (toTorusX x.toAdd.val))) = t (ofAdd (toTorusX x.toAdd.val))
  congr 2
  change (x.toAdd.val ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) ≫ geomTorusMap T.twistT.hom =
    x.toAdd.val ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r
  rw [Category.assoc, Category.assoc, ← r_twist_geom, ← Category.assoc (geomTorusMap T.j),
    ← geomTorusMap_comp, T.j_twist]

theorem π_weight (t : TorusDualPoints T.choice) (a : T.OrbitRoot) (ha : a.active m) :
    π m t (ofAdd (weight m a ha)) =
      t (ofAdd ((a.toRoot.scale • a.toRoot.corootSum) ≫ geomTorusMap T.R.r)) := by
  change t (ofAdd ((a.toRoot.scale • a.normCoroot) ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r)) = _
  have h : a.normCoroot ≫ geomTorusMap T.j = a.toRoot.corootSum := a.norms.2
  rw [← Category.assoc, Preadditive.nsmul_comp, h]

variable {W : Type i} [Group W] (D : MatrixLGroup W)

/-- A faithful matrix realization of these dual torus coordinates in `D`. -/
structure Chart where
  embed : Point m →* ComplexGL D.n
  faithful : Function.Injective embed
  mem : ∀ s, embed s ∈ D.dual

variable {m D} [TopologicalSpace W]

/-- The ordinary indices are literal pairs of a torus point and a Weil
subgroup. A choice of defining data gives the other fields of each datum. -/
structure Table (A : Chart m D) where
  carrier : Set (Point m × Subgroup (ComplexGL D.n × W))
  datum : ↥carrier → StandardEndoscopicDatum D
  s_eq : ∀ h, (datum h).s = A.embed h.val.1
  group_eq : ∀ h, (datum h).group = h.val.2

namespace Table

variable {A : Chart m D} (B : Table A) {H : Type} (e : H ≃ ↥B.carrier)

/-- Read the torus coordinate of an ordinary index. -/
def point (h : H) : Point m := (e h).val.1

theorem unique (h k : H) (hs : (B.datum (e h)).s = (B.datum (e k)).s)
    (hg : (B.datum (e h)).group = (B.datum (e k)).group) : h = k := by
  rw [B.s_eq, B.s_eq] at hs
  rw [B.group_eq, B.group_eq] at hg
  exact e.injective (Subtype.ext (Prod.ext (A.faithful hs) hg))

variable [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
  {K : E.Torus} {p : Pair E.C} (tag : K.T → TorusDualPoints T.choice)
  (extn : K.Triple p → Subgroup (ComplexGL D.n × W))
  (hit : ∀ z, (π m (tag z.1), extn z) ∈ B.carrier)

/-- Define the index before choosing row equivalences in a comparison. -/
def project (z : K.Triple p) : H := e.symm ⟨(π m (tag z.1), extn z), hit z⟩

theorem point_project (z : K.Triple p) :
    B.point e (B.project e tag extn hit z) = π m (tag z.1) := by
  rw [point, project, Equiv.apply_symm_apply]

theorem group_project (z : K.Triple p) :
    (B.datum (e (B.project e tag extn hit z))).group = extn z := by
  rw [B.group_eq, project, Equiv.apply_symm_apply]

theorem weight_project (z : K.Triple p) (a : T.OrbitRoot) (ha : a.active m) :
    B.point e (B.project e tag extn hit z) (ofAdd (weight m a ha)) =
      tag z.1 (ofAdd ((a.toRoot.scale • a.toRoot.corootSum) ≫ geomTorusMap T.R.r)) := by
  rw [point_project, π_weight]

variable {D₀ : MatrixLGroup (E.S.input E.i).X.base.W} {A₀ : Chart m D₀}
  (B₀ : Table A₀) (C : DescentComparison.Data.{u,v,w,r} K p) (e₀ : C.Y.H ≃ ↥B₀.carrier)

/-- Labels on the given comparison, using the same torus chart for all indices. -/
def labels : Labels C T where
  D := D₀
  label h := B₀.datum (e₀ h)
  faithful := B₀.unique e₀
  quotient := A₀.embed.comp (π m)
  invariant t := congrArg A₀.embed (π_invariant m t)

theorem reads (extn₀ : K.Triple p → Subgroup (ComplexGL D₀.n × (E.S.input E.i).X.base.W))
    (hit₀ : ∀ z, (π m (tag z.1), extn₀ z) ∈ B₀.carrier)
    (hπ : C.π = B₀.project e₀ tag extn₀ hit₀) :
    (B₀.labels C e₀).Reads tag := by
  intro z
  change (B₀.datum (e₀ (C.π z))).s = A₀.embed (π m (tag z.1))
  rw [B₀.s_eq, hπ]
  exact congrArg A₀.embed (B₀.point_project e₀ tag extn₀ hit₀ z)

theorem weight_of_reads (hr : (B₀.labels C e₀).Reads tag)
    (z : K.Triple p) (a : T.OrbitRoot) (ha : a.active m) :
    B₀.point e₀ (C.π z) (ofAdd (weight m a ha)) =
      tag z.1 (ofAdd ((a.toRoot.scale • a.toRoot.corootSum) ≫ geomTorusMap T.R.r)) := by
  have hs : (B₀.datum (e₀ (C.π z))).s = A₀.embed (π m (tag z.1)) := hr z
  rw [B₀.s_eq] at hs
  have hp : B₀.point e₀ (C.π z) = π m (tag z.1) := A₀.faithful hs
  rw [hp, π_weight]

end Table

end Langlands.Stabilization.Descent.ParticularAdjoint

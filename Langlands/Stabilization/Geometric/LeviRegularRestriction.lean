import Langlands.Stabilization.Geometric.LeviBasisRatio
import Langlands.Stabilization.Geometric.LeviFullOrbit
import Langlands.Stabilization.Geometric.OrbitalNormalizations

/-! # Stable orbital sums of height restrictions from full Levi classes -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {T : GeometricTests ζ V}
    {B : DistributionBasis ζ V T}

theorem DistributionBasis.RegularNormalization.hasIntegral (N : B.RegularNormalization)
    (δ : ζ.RegularStableClass V) (c : ↥δ.orbits) : B.HasOrbitalIntegral c.val := by
  obtain ⟨a, ha⟩ := N.orbitalRatio δ
  exact ⟨_, _, _, a, ha c⟩

namespace LeviMeasuredPlaces

variable (D : LeviMeasuredPlaces.{u,w} ζ K)

/-- At each place, the chosen family contains all strongly regular points. -/
def CoversRegular : Prop :=
  ∀ (i : V) (j : (M.localGroup i.val).Index) (y : ((M.localGroup i.val).component j).points),
    ((M.localGroup i.val).component j).StronglyRegular y →
    ∃ q, (⟨(D.argument i q).j, (D.argument i q).y⟩ :
      (M.localGroup i.val).toMultipleGroup.points) = ⟨j,y⟩

/-- A tuple specifying a measured point of an ordinary orbital class. -/
structure TupleOf (c : ζ.OrbitalClass V) where
  q : ∀ i, (D.places.tests i).Index
  domain : D.tuple q ∈ W.domain V (D.components q)
  belongs : (⟨D.components q, D.tuple q⟩ : M.Points V) ∈ c.val

theorem tupleOf_exists (h : D.CoversRegular) (δ : ζ.RegularStableClass V)
    (c : ↥δ.orbits) : Nonempty (D.TupleOf c.val) := by
  obtain ⟨_, j, y, _, he, _⟩ := c.val.property
  have hy : (⟨j, y.val⟩ : M.Points V) ∈ c.val.val := by
    rw [he]
    exact ⟨1, 1, by simp⟩
  have hr := δ.regular c.val c.property _ hy
  choose q hq using fun i => h i (j i) (y.val i) (hr i).1
  let pack : (∀ i : V, (M.localGroup i.val).toMultipleGroup.points) → M.Points V :=
    fun z => ⟨fun i => (z i).1, fun i => (z i).2⟩
  have eq : (⟨D.components q, D.tuple q⟩ : M.Points V) = ⟨j, y.val⟩ :=
    congrArg pack (funext hq)
  refine ⟨q, ?_, eq.symm ▸ hy⟩
  exact (congrArg (fun z : M.Points V => z.2 ∈ W.domain V z.1) eq).mpr y.property

variable {D} (N : B.RegularNormalization)
    (L : ∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), D.TupleOf c.val)
    (frame : HaarFrame.{u})

def TupleOf.coordinate {c : ζ.OrbitalClass V} (a : D.TupleOf c)
    (h : B.HasOrbitalIntegral c) (frame : HaarFrame.{u}) : (D.fullTests frame).Q →ₗ[ℂ] ℂ :=
  (D.productRatio a.q a.domain h a.belongs : ℂ)⁻¹ • (D.fullTests frame).eval a.q

/-- A linear map on the full quotient indexed by the global regular stable
classes. Each coefficient uses the ratio for its own measured tuple. -/
def stableRestriction : (D.fullTests frame).Q →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => ∑ c : ↥δ.orbits, (L δ c).coordinate (N.hasIntegral δ c) frame

variable (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (e : l.Center Z W)

theorem coordinate_restrict {c : ζ.OrbitalClass V} (a : D.TupleOf c)
    (h : B.HasOrbitalIntegral c) (f : D.places.functions l s)
    (hf : f.val ∘ forgetHeight W V ∈ T.space) :
    a.coordinate h frame (D.fullClass l s hp T.arch e frame f) =
      B.invariant (B.orbital c) ⟨_, hf⟩ := by
  have hv := congrFun (D.fullClass_values l s hp T.arch e frame f) a.q
  exact (congrArg ((D.productRatio a.q a.domain h a.belongs : ℂ)⁻¹ * ·) hv).trans
    (D.coordinate a.q a.domain h a.belongs l s f hf)

theorem stableRestriction_apply (f : D.places.functions l s)
    (hf : f.val ∘ forgetHeight W V ∈ T.space) (δ : ζ.RegularStableClass V) :
    stableRestriction N L frame (D.fullClass l s hp T.arch e frame f) δ =
      B.regularStableSum δ ⟨_, hf⟩ := by
  rw [stableRestriction, LinearMap.pi_apply, LinearMap.sum_apply,
    DistributionBasis.regularStableSum, LinearMap.sum_apply, ← Finset.sum_attach δ.orbits]
  exact Finset.sum_congr rfl fun c _ =>
    coordinate_restrict frame l s hp e (L δ c) (N.hasIntegral δ c) f hf

theorem stablyNull_iff (f : D.places.functions l s)
    (hf : f.val ∘ forgetHeight W V ∈ T.space) :
    (⟨_, hf⟩ : T.space) ∈ B.stablyNull ↔
      D.fullClass l s hp T.arch e frame f ∈ LinearMap.ker (stableRestriction N L frame) := by
  rw [N.kernel, DistributionBasis.mem_regularStableKernel, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun δ => by rw [stableRestriction_apply N L frame l s hp e f hf, Pi.zero_apply]

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric

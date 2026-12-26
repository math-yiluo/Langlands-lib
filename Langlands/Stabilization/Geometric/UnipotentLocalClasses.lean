import Langlands.Stabilization.Geometric.UnipotentSystemSeries
import Langlands.Stabilization.Geometric.Descent.UnipotentIndices
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Stabilization.Geometric.UnipotentOutsideProof

/-! # From finite local classes to representatives and rational labels -/

noncomputable section
open Langlands.Global Langlands.GroupScheme Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

namespace Component

variable {k : Type u} [Field k] [CharZero k] (D : Component k)

/-- Conjugacy classes containing a unipotent point over the given field. -/
def unipotentClasses : Set (ConjClasses D.points) :=
  ConjClasses.mk '' {x | D.Unipotent x}

/-- One unipotent representative per class. -/
def unipotentRep (c : ↥D.unipotentClasses) : D.points := c.property.choose

theorem unipotentRep_spec (c : ↥D.unipotentClasses) :
    D.Unipotent (D.unipotentRep c) ∧ ConjClasses.mk (D.unipotentRep c) = c.val :=
  c.property.choose_spec

theorem reps_cover (h : D.unipotentClasses.Finite) :
    ∃ R : Finset D.points, (∀ x ∈ R, D.Unipotent x) ∧
      ∀ x, D.Unipotent x → ∃ y ∈ R, IsConj y x := by
  let := h.to_subtype
  refine ⟨(finite_range D.unipotentRep).toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨c,rfl⟩ := (Finite.mem_toFinset _).mp hx
    exact (D.unipotentRep_spec c).1
  · intro x hx
    let c : ↥D.unipotentClasses := ⟨_, x, hx, rfl⟩
    exact ⟨_, (Finite.mem_toFinset _).mpr (mem_range_self c),
      ConjClasses.mk_eq_mk_iff_isConj.mp (D.unipotentRep_spec c).2⟩

end Component

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {V : Finset (Place F)}

/-- At a finite place every class may be represented in the same prescribed open subgroup. -/
theorem Component.reps_in_open (q : FinitePlace F) (D : Component (AtPlace F (.inr q)))
    (h : D.unipotentClasses.Finite) : letI := D.pointTopology
    ∀ K : Subgroup D.points, IsOpen (K : Set D.points) →
      ∃ R : Finset D.points, (∀ x ∈ R, D.Unipotent x ∧ x ∈ K) ∧
        ∀ x, D.Unipotent x → ∃ y ∈ R, IsConj y x := by
  let := D.pointTopology
  intro K hK
  obtain ⟨R,hu,hR⟩ := D.reps_cover h
  have h (x : R) : ∃ y : D.points, (D.Unipotent y ∧ y ∈ K) ∧ IsConj y x.val := by
    obtain ⟨n,_,hn,hk⟩ := (unipotentOutside.2 (F := F)).1 q D R hR x.val (hu _ x.property) K hK
    exact ⟨_, ⟨(hu _ x.property).pow n,hk⟩,hn.symm⟩
  choose y hy he using h
  refine ⟨(finite_range y).toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (Finite.mem_toFinset _).mp hx
    exact hy a
  · intro x hx
    obtain ⟨a,ha,hax⟩ := hR x hx
    exact ⟨_, (Finite.mem_toFinset _).mpr (mem_range_self (⟨a,ha⟩ : R)),
      (he ⟨a,ha⟩).trans hax⟩

namespace GlobalKGroup

/-- Local class finiteness component by component at all completions. -/
def FiniteLocalUnipotent (G : GlobalKGroup F) : Prop :=
  ∀ (v : Place F) i, ((G.localGroup v).component i).unipotentClasses.Finite

namespace FiniteLocalUnipotent

variable (h : G.FiniteLocalUnipotent)

def representatives (V : Finset (Place F)) : G.UnipotentRepresentatives V where
  reps v i := (Component.reps_cover _ (h v.val i)).choose
  covers v i := (Component.reps_cover _ (h v.val i)).choose_spec.2

include h in
theorem rationalLabels (V : Finset (Place F)) : (G.rationalUnipotentLabels V).Finite := by
  have := G.finite
  have hs := finite_iUnion (fun i => (UnipotentIndices.finite (h.representatives V) i).image
    (Sigma.mk (β := fun j => ConjClasses (G.ComponentPoints V (G.indices V j))) i))
  refine hs.subset ?_
  rintro ⟨i,c⟩ hc
  exact mem_iUnion.mpr ⟨i,c,(UnipotentIndices.mem_iff c).mpr hc,rfl⟩

include h in
theorem elliptic {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ V}
    (D : DistributionBasis ζ V T) : D.ΓellUnip.Finite :=
  D.finite_elliptic_of_representatives unipotentOrbit (h.representatives V)

end FiniteLocalUnipotent
end GlobalKGroup

namespace CoefficientSystem.Resolved

open UnipotentSeries

variable {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)

/-- Take the singleton label finiteness in the raw family from the local classes. -/
def rawOfLocal (K : ∀ {A}, A ∈ X.cases → ∀ i, Levels (A.G.component i).G)
    (a : ∀ {A}, A ∈ X.cases → RawInvariant A.ζ A.V)
    (source : ∀ {A} (ha : A ∈ X.cases), RawSource A.C (K ha) (a ha))
    (h : ∀ {A}, A ∈ X.cases → A.G.FiniteLocalUnipotent) : X.RawFamilies where
  K := K
  a := a
  source := source
  finite ha v := (h ha).rationalLabels {v}

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric

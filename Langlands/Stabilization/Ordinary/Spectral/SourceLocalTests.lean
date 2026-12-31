import Langlands.Stabilization.Ordinary.Spectral.SourceFactor
import Langlands.Stabilization.Geometric.LeviFiniteLevel
import Langlands.Endoscopy.Global.LocalTests

/-! # Identifying central source tests with finite transfer components -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Classical Pointwise Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Component.pointTopology twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral.SourceFactor

universe r l
variable {F : Type} [Field F] [NumberField F] {p : FinitePlace F}
  {A : LocalTestData (.inr p : Place F)} {i : A.I} {L : SourceFactor.{r,l}}

/-- Identify points and the image of the central group, respecting its
character. The central homomorphism need not be injective. -/
structure Identification (L : SourceFactor.{r,l}) (A : LocalTestData (.inr p : Place F))
    (i : A.I) where
  points : (A.C i).points ≃ₜ* rationalPoints L.X.G
  center : A.Z →* L.C.Z
  onto : Function.Surjective center
  embed : ∀ z, points (A.embed i z) = (center z).val
  character : ∀ z, (A.χ z).val = (L.C.ζ (center z) : ℂ)

namespace Identification

variable (e : L.Identification A i)

private theorem pull_mem (f : L.C.compactTests) :
    (fun x => f.val.val (e.points x)) ∈ A.componentTests i := by
  obtain ⟨K, hk⟩ := f.val.property.1
  obtain ⟨he, C, hc, hs⟩ := mem_centralCompact.mp f.property
  refine ⟨(Langlands.HarishChandraSchwartz.IsBiInvariant.isLocallyConstant hk).comp_continuous
    e.points.continuous, ?_, e.points.symm '' C, hc.image e.points.symm.continuous, ?_⟩
  · intro z x
    simp only [map_mul, e.embed, Units.val_inv_eq_inv_val, e.character]
    exact he _ _
  · intro x hx
    obtain ⟨z, hz, y, hy, hzy⟩ := hs (subset_closure (show e.points x ∈ Function.support f.val.val from hx))
    obtain ⟨a, ha⟩ := e.onto (⟨z, hz⟩ : L.C.Z)⁻¹
    refine ⟨a, y, hy, e.points.injective ?_⟩
    rw [e.points.apply_symm_apply, map_mul, e.embed, ha, ← hzy, Subgroup.coe_inv, inv_mul_cancel_left]

/-- Pullback of compact-modulo-centre tests to one transfer component. -/
def pull : L.C.compactTests →ₗ[ℂ] A.componentTests i where
  toFun f := ⟨_, e.pull_mem f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (f : L.C.compactTests) (x : (A.C i).points) :
    (e.pull f).val x = f.val.val (e.points x) := rfl

private theorem push_exists (f : A.componentTests i) :
    ∃ g ∈ L.C.compactTests, g.val = fun x => f.val (e.points.symm x) := by
  let g := fun x => f.val (e.points.symm x)
  obtain ⟨hl, he, C, hc, hs⟩ := f.property
  change IsLocallyConstant f.val at hl
  have hg : IsLocallyConstant g := hl.comp_continuous e.points.symm.continuous
  have hζ : IsEquivariant L.C.Z L.C.ζ g := by
    intro z x
    obtain ⟨a, rfl⟩ := e.onto z
    unfold g
    rw [← e.embed, map_mul, e.points.symm_apply_apply, he, Units.val_inv_eq_inv_val, e.character]
  have hcomp : HasCompactSupportModulo L.C.Z g := by
    refine ⟨e.points '' C, hc.image e.points.continuous, ?_⟩
    have hcl : IsClosed (Function.support g) := (hg.isClopen_fiber 0).isOpen.isClosed_compl
    rw [tsupport, hcl.closure_eq]
    intro x hx
    obtain ⟨z, hz⟩ := hs (e.points.symm x) hx
    refine ⟨(e.center z).val⁻¹, L.C.Z.inv_mem (e.center z).property, _, ⟨_, hz, rfl⟩, ?_⟩
    simp only [map_mul, e.embed, e.points.apply_symm_apply, inv_mul_cancel_left]
  exact exists_mem_centralCompact _ _ L.C.compact
    (level_of_central_support (sourceCentre_central L.C) ⟨L.C.ζ, L.C.smooth⟩ hg hζ hcomp) hζ hcomp

theorem bijective : Function.Bijective e.pull := by
  constructor
  · intro f g h
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    obtain ⟨y, rfl⟩ := e.points.surjective x
    exact congrFun (congrArg Subtype.val h) y
  · intro f
    obtain ⟨g, hg, he⟩ := e.push_exists f
    refine ⟨⟨g, hg⟩, Subtype.ext (funext fun x => ?_)⟩
    simp only [pull_apply, he, e.points.symm_apply_apply]

def equiv : L.C.compactTests ≃ₗ[ℂ] A.componentTests i := LinearEquiv.ofBijective e.pull e.bijective

theorem symm_apply (f : A.componentTests i) (x : (A.C i).points) :
    (e.equiv.symm f).val.val (e.points x) = f.val x :=
  congrFun (congrArg Subtype.val (e.equiv.apply_symm_apply f)) x

attribute [local instance] sourceSupportedGroup

def restricted : L.Test →ₗ[ℂ] A.componentTests i := e.pull.comp L.space.subtype

theorem mem_range_restricted (f : A.componentTests i) :
    f ∈ LinearMap.range e.restricted ↔ e.equiv.symm f ∈ L.space := by
  constructor
  · rintro ⟨g, rfl⟩
    change e.equiv.symm (e.equiv g.val) ∈ L.space
    rw [e.equiv.symm_apply_apply]
    exact g.property
  · exact fun h => ⟨⟨e.equiv.symm f, h⟩, e.equiv.apply_symm_apply f⟩

theorem restricted_surjective (h : L.s = Set.univ) : Function.Surjective e.restricted := by
  intro f
  refine ⟨⟨e.equiv.symm f, mem_sourceSupported.mpr fun k hk => ?_⟩, e.equiv.apply_symm_apply f⟩
  exact (hk (h.symm ▸ Set.mem_univ k)).elim

/-- Extend the pulled-back test by zero on other components. -/
def single : L.Test →ₗ[ℂ] A.Test :=
  (LinearMap.single ℂ (fun j => ↥(A.componentTests j)) i).comp e.restricted

theorem single_apply (f : L.Test) : e.single f i = e.restricted f :=
  Pi.single_eq_same _ _

theorem single_range [Subsingleton A.I] (f : A.Test) :
    f ∈ LinearMap.range e.single ↔ e.equiv.symm (f i) ∈ L.space := by
  rw [← e.mem_range_restricted]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (e.single_apply g).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, funext fun j => ?_⟩
    obtain rfl := Subsingleton.elim j i
    exact (e.single_apply g).trans hg

theorem single_surjective [Subsingleton A.I] (h : L.s = Set.univ) :
    Function.Surjective e.single := by
  intro f
  exact (e.single_range f).mpr ((e.mem_range_restricted _).mp (e.restricted_surjective h _))

end Identification
end Langlands.Stabilization.Ordinary.Spectral.SourceFactor

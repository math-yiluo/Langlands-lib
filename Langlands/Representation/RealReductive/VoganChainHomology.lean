import Langlands.Representation.RealReductive.VoganCycleDetection

/-! # Homology modules of a nonnegative chain complex of pair modules -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleChainComplex
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (E : ModuleChainComplex.{u,v,w} P) (n : ℕ)

/-- Differential out of the given term, extended by zero in degree zero. -/
def outgoing : (m : ℕ) → (E.term m).arrows (E.term (m-1))
  | 0 => 0
  | m+1 => ⟨E.d m,E.hd m⟩

theorem ker_outgoing : LinearMap.ker (E.outgoing n).val = E.cycles n := by
  cases n with
  | zero => exact LinearMap.ker_zero
  | succ => rfl

abbrev cycleModule := kerModule (arrows.intertwines (E.outgoing n))

abbrev inclusion : (E.cycleModule n).Space →ₗ[ℂ] (E.term n).Space :=
  (LinearMap.ker (E.outgoing n).val).subtype

theorem inclusion_intertwines : (E.cycleModule n).Intertwines (E.term n) (E.inclusion n) :=
  kerModule_inclusion _

theorem inclusion_mem (x : (E.cycleModule n).Space) : E.inclusion n x ∈ E.cycles n :=
  (E.ker_outgoing n).le x.property

def cycleBoundaries : Submodule ℂ (E.cycleModule n).Space :=
  (LinearMap.range (E.d n)).comap (E.inclusion n)

theorem cycleBoundaries_group (k : K) : E.cycleBoundaries n ≤
    (E.cycleBoundaries n).comap ((E.cycleModule n).groupAction k) := by
  rintro x ⟨y,hy⟩
  exact ⟨(E.term (n+1)).groupAction k y,((E.hd n).1 k y).trans (congrArg _ hy)⟩

theorem cycleBoundaries_lie (a : L) : E.cycleBoundaries n ≤
    (E.cycleBoundaries n).comap ((E.cycleModule n).lieAction a) := by
  rintro x ⟨y,hy⟩
  exact ⟨(E.term (n+1)).lieAction a y,((E.hd n).2 a y).trans (congrArg _ hy)⟩

/-- Homology with the actions induced from the term in degree `n`. -/
def homology : ModuleRep.{u,v,w} P where
  Space := (E.cycleModule n).Space ⧸ E.cycleBoundaries n
  groupAction := (E.cycleModule n).groupAction.quotient _ (E.cycleBoundaries_group n)
  lieAction := quotientLieAction (E.cycleModule n).lieAction _ (E.cycleBoundaries_lie n)
  isGKModule := isGKModule_quotient P (E.cycleModule n).isGKModule _
    (E.cycleBoundaries_group n) (E.cycleBoundaries_lie n)

def toHomology : (E.cycleModule n).Space →ₗ[ℂ] (E.homology n).Space := (E.cycleBoundaries n).mkQ

theorem toHomology_intertwines : (E.cycleModule n).Intertwines (E.homology n) (E.toHomology n) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem toHomology_surjective : Function.Surjective (E.toHomology n) :=
  (E.cycleBoundaries n).mkQ_surjective

theorem toHomology_eq_zero (x : (E.cycleModule n).Space) : E.toHomology n x = 0 ↔
    E.inclusion n x ∈ LinearMap.range (E.d n) := by
  have h : LinearMap.ker (E.toHomology n) = E.cycleBoundaries n := (E.cycleBoundaries n).ker_mkQ
  rw [← LinearMap.mem_ker,h]
  rfl

variable {E n} {C : ModuleRep.{u,v,z} P} (f : (E.term n).arrows C) (hf : f.val.comp (E.d n) = 0)

/-- Restriction of a cocycle to cycles, factored through homology. -/
def onHomology (hf : f.val.comp (E.d n) = 0) : (E.homology n).arrows C := by
  have h : E.cycleBoundaries n ≤ LinearMap.ker (f.val.comp (E.inclusion n)) := by
    rintro x ⟨y,hy⟩
    rw [LinearMap.mem_ker,LinearMap.comp_apply,← hy]
    exact LinearMap.congr_fun hf y
  refine ⟨(E.cycleBoundaries n).liftQ _ h,?_,?_⟩
  · intro k y
    obtain ⟨x,rfl⟩ := E.toHomology_surjective n y
    exact (arrows.intertwines f).1 k (E.inclusion n x)
  · intro a y
    obtain ⟨x,rfl⟩ := E.toHomology_surjective n y
    exact (arrows.intertwines f).2 a (E.inclusion n x)

theorem onHomology_apply (x : (E.cycleModule n).Space) :
    (onHomology f hf).val (E.toHomology n x) = f.val (E.inclusion n x) := rfl

theorem onHomology_ne_zero (hp : E.LiftsDifferentials)
    (hz : ∀ m < n, ∃ z : E.ChainEnd, f.val.comp (z.op n).val = f.val ∧
      ∀ x ∈ E.cycles m, (z.op m).val x ∈ LinearMap.range (E.d m))
    (hn : ¬ E.PreBoundary C n f) : onHomology f hf ≠ 0 := by
  obtain ⟨x,hx,he⟩ := exists_cycle_of_not_boundary f hp hz hn
  let y : (E.cycleModule n).Space := ⟨x,(E.ker_outgoing n).ge hx⟩
  intro h
  exact he (LinearMap.congr_fun (congrArg Subtype.val h) (E.toHomology n y))

end Langlands.Archimedean.HarishChandraPair.ModuleChainComplex

import Langlands.Representation.RealReductive.VoganCompactBottom
import Langlands.Representation.RealReductive.VoganNilDeterminantShift
import Langlands.Representation.RealReductive.VoganChainHomology

/-! # Compact type projections on cycles of a parabolic complex -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType

private theorem extend_compact {V : Type t} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ R.maximalCompact V} {X : ModuleRep.{v,u,w} R.harishChandraPair}
    {μ : VoganCompactType.{u,v,z} R} (i : ρ.IntertwiningMap X.groupAction)
    (hi : Function.Injective i) (p : ρ.IntertwiningMap μ.module.groupAction) :
    ∃ q : X.groupAction.IntertwiningMap μ.module.groupAction, ∀ x, q (i x) = p x := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : IsSemisimpleModule (_root_.MonoidAlgebra ℂ R.maximalCompact) X.groupAction.asModule :=
    KFiniteDual.isSemisimpleModule X.isGKModule.1 X.isGKModule.2.1
  let a := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
  let b := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p
  obtain ⟨c,hc⟩ := IsSemisimpleModule.extension_property a (show Function.Injective a from hi) b
  exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm c,
    fun x => LinearMap.congr_fun hc x⟩

theorem exists_surjective_intertwiner_of_occursIn {X : ModuleRep.{v,u,w} R.harishChandraPair}
    {μ : VoganCompactType.{u,v,z} R} (h : μ.OccursIn X) :
    ∃ p : X.groupAction.IntertwiningMap μ.module.groupAction, Function.Surjective p := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp⟩ := extend_compact (μ := μ) (X := X) i (injective_intertwiner hi)
    (Representation.IntertwiningMap.id _)
  exact ⟨p,fun x => ⟨i x,hp x⟩⟩

end VoganCompactType

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R) (E : ModuleChainComplex.{v,u,w} Q.parabolicPair)
  (n : ℕ) (μ : VoganCompactType.{u,v,z} Q.levi.group)

/-- A projection to a compact type after removing the nilradical determinant.
It vanishes on boundaries and is onto when restricted to cycles. -/
structure CompactCycleMap where
  proj : (Q.untwistedLevi (E.term n)).groupAction.IntertwiningMap μ.module.groupAction
  boundary : ∀ x, proj (E.d n x) = 0
  onto : ∀ y, ∃ x ∈ E.cycles n, proj x = y

private def untwistedCompactMap {V W : ModuleRep.{v,u,w} Q.parabolicPair}
    {f : V.Space →ₗ[ℂ] W.Space} (hf : V.Intertwines W f) :
    (Q.untwistedLevi V).groupAction.IntertwiningMap (Q.untwistedLevi W).groupAction := by
  refine f.intertwiningMap_of_isIntertwiningMap _ _ ?_
  intro k x
  change V.Space at x
  refine (congrArg f (Q.untwistedLevi_group V k x)).trans (Eq.trans ?_
    (Q.untwistedLevi_group W k (f x)).symm)
  rw [map_smul,hf.1]
  rfl

set_option maxHeartbeats 650000 in
theorem compactCycleMap_of_projection
    (p : (Q.untwistedLevi (E.homology n)).groupAction.IntertwiningMap μ.module.groupAction)
    (hp : Function.Surjective p) : Nonempty (Q.CompactCycleMap E n μ) := by
  let T := Q.untwistedLevi (E.term n)
  let i := Q.untwistedCompactMap (E.inclusion_intertwines n)
  let j := Q.untwistedCompactMap (E.toHomology_intertwines n)
  obtain ⟨q,hq⟩ := VoganCompactType.extend_compact (μ := μ) (X := T) i
    (LinearMap.ker (E.outgoing n).val).injective_subtype (p.comp j)
  have hq' (x : (E.cycleModule n).Space) : q (E.inclusion n x) = p (E.toHomology n x) := hq x
  refine ⟨⟨q,?_,?_⟩⟩
  · intro x
    have h : E.d n x ∈ LinearMap.ker (E.outgoing n).val := by
      rw [E.ker_outgoing]
      cases n with
      | zero => exact Submodule.mem_top
      | succ m => exact LinearMap.congr_fun (E.dd m) x
    let y : (E.cycleModule n).Space := ⟨E.d n x,h⟩
    have hy : E.toHomology n y = 0 := (E.toHomology_eq_zero n y).mpr ⟨x,rfl⟩
    exact (hq' y).trans ((congrArg p hy).trans (map_zero p))
  · intro y
    obtain ⟨a,ha⟩ := hp y
    obtain ⟨x,hx⟩ := E.toHomology_surjective n a
    exact ⟨_,E.inclusion_mem n x,(hq' x).trans ((congrArg p hx).trans ha)⟩

end VoganThetaParabolic
end Langlands.RealReductive

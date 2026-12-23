import Langlands.Representation.RealReductive.VoganPairTransport
import Langlands.Representation.RealReductive.VoganCompactCartanCurve

/-! # Recognizing the pair of a Cartan grading -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganCartan
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (C : VoganCartan R) (D : RealReductiveGroup A H)
  {L : Type u} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair D.maximalCompact L}

/-- Data for a pair embedded in the ambient pair with compact group the
compact Cartan. The last condition lifts curves, without prescribing a velocity. -/
structure CartanSource (i : P.RelativePairHom R.harishChandraPair) where
  compact : C.CompactMatch D
  group_eq : ∀ k, C.toMaximalCompact (compact.equiv k) = i.groupHom k
  geometric : i.IsGeometric
  inj : Function.Injective i.lieHom
  compact_mem : ∀ x ∈ P.kAlgebra, i.lieHom x ∈ C.complexLie
  tangent_mem : ∀ c x, P.IsTangent c x → x ∈ P.kAlgebra
  lift : ∀ c y, D.IsPairTangent c y → ∃ x, P.IsTangent c x

namespace CartanSource
variable {C D} {i : P.RelativePairHom R.harishChandraPair} (F : C.CartanSource D i)

include F in
theorem lift_velocity {c : ℝ → D.maximalCompact} {x : R.complexLieAlgebra}
    (hx : x ∈ C.complexLie) (ht : R.IsPairTangent (fun t => i.groupHom (c t)) x) :
    ∃ y, P.IsTangent c y ∧ i.lieHom y = x := by
  obtain ⟨z,hz⟩ := F.compact.lift (c := c) hx (by simp only [F.group_eq]; exact ht)
  obtain ⟨y,hy⟩ := F.lift c z hz
  exact ⟨y,hy,unique_velocity (c := fun t => i.groupHom (c t)) (F.geometric.2 c y hy) ht⟩

include F in
theorem compact_iff (x : L) : x ∈ P.kAlgebra ↔
    i.lieHom x ∈ C.complexLie ∧ i.lieHom x ∈ R.kAlgebra := by
  refine ⟨fun hx => ⟨F.compact_mem x hx,i.map_kAlgebra x hx⟩,fun hx => ?_⟩
  let S := P.kAlgebra.toSubmodule.map i.lieHom.toLinearMap
  have hS : C.complexLie ⊓ R.kAlgebra.toSubmodule ≤ S := by
    apply C.compact_le_of_real
    intro X
    let c : ℝ → C.compactSubgroup := fun t => ⟨R.exp (t • X.val),
      C.exp_mem_subgroup (C.lie.smul_mem t X.2.1),R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t X.2.2)⟩
    have he : (fun t => i.groupHom (F.compact.equiv.symm (c t))) =
        R.maximalCompactOneParameter X.2.2 := by
      funext t
      rw [← F.group_eq,F.compact.equiv.apply_symm_apply]
      rfl
    obtain ⟨y,hy,he'⟩ := F.lift_velocity (c := fun t => F.compact.equiv.symm (c t))
      (C.ofReal ⟨X,X.2.1⟩).property (by rw [he]; exact R.isPairTangent_maximalCompactOneParameter X.2.2)
    exact ⟨y,F.tangent_mem _ _ hy,he'⟩
  obtain ⟨y,hy,he⟩ := hS (show i.lieHom x ∈ C.complexLie ⊓ R.kAlgebra.toSubmodule from hx)
  exact F.inj he ▸ hy

variable {B N : Set (Module.Dual ℂ C.complexLie)} (h : C.Cut B N)
  (hr : LinearMap.range i.lieHom.toLinearMap = C.rootSum B)

/-- The Lie map in coordinates of the nonnegative subalgebra. -/
def lieEquiv : L ≃ₗ⁅ℂ⁆ h.lie := by
  let f : L →ₗ⁅ℂ⁆ h.lie :=
    { toLinearMap := i.lieHom.toLinearMap.codRestrict (C.rootSum B) (fun x => by
        rw [← hr]; exact ⟨x,rfl⟩)
      map_lie' := by intro x y; exact Subtype.ext (i.lieHom.map_lie x y) }
  refine LieEquiv.ofBijective f ⟨fun x y e => F.inj (congrArg Subtype.val e),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hr.ge (show y.val ∈ C.rootSum B from y.property)
  exact ⟨x,Subtype.ext hx⟩

theorem lieEquiv_val (x : L) : (F.lieEquiv h hr x).val = i.lieHom x := rfl

theorem lieEquiv_symm_val (y : h.lie) : i.lieHom ((F.lieEquiv h hr).symm y) = y.val :=
  congrArg Subtype.val ((F.lieEquiv h hr).apply_symm_apply y)

def toCut : P.RelativePairHom h.pair where
  groupHom := F.compact.equiv.toMonoidHom
  lieHom := F.lieEquiv h hr
  map_kAlgebra x hx := (F.compact_iff x).mp hx
  map_ad k x := by
    apply Subtype.ext
    change i.lieHom (P.ad k x) = R.pairAdjoint (C.toMaximalCompact (F.compact.equiv k)) (i.lieHom x)
    rw [F.group_eq]
    exact i.map_ad _ _

def fromCut : h.pair.RelativePairHom P where
  groupHom := F.compact.equiv.symm.toMonoidHom
  lieHom := (F.lieEquiv h hr).symm
  map_kAlgebra y hy := by
    apply (F.compact_iff _).mpr
    change i.lieHom ((F.lieEquiv h hr).symm y) ∈ C.complexLie ∧
      i.lieHom ((F.lieEquiv h hr).symm y) ∈ R.kAlgebra
    rw [F.lieEquiv_symm_val]
    exact hy
  map_ad k y := by
    apply F.inj
    change i.lieHom ((F.lieEquiv h hr).symm (h.pair.ad k y)) =
      i.lieHom (P.ad (F.compact.equiv.symm k) ((F.lieEquiv h hr).symm y))
    rw [i.map_ad,F.lieEquiv_symm_val,F.lieEquiv_symm_val,← F.group_eq,F.compact.equiv.apply_symm_apply]
    rfl

theorem toCut_geometric : (F.toCut h hr).IsGeometric := by
  refine ⟨F.compact.continuous_equiv,fun c x hx => ⟨F.compact_mem _ (F.tangent_mem _ _ hx),?_⟩⟩
  change R.IsPairTangent (fun t => C.toMaximalCompact (F.compact.equiv (c t))) (i.lieHom x)
  simp only [F.group_eq]
  exact F.geometric.2 _ _ hx

theorem fromCut_geometric : (F.fromCut h hr).IsGeometric := by
  refine ⟨F.compact.continuous_symm,fun c y hy => ?_⟩
  obtain ⟨x,hx,he⟩ := F.lift_velocity (c := fun t => F.compact.equiv.symm (c t))
    ((h.tangent_iff c y).mp hy).1 (by
      simp only [← F.group_eq,F.compact.equiv.apply_symm_apply]
      exact hy.2)
  have e : x = (F.lieEquiv h hr).symm y := F.inj (he.trans (F.lieEquiv_symm_val h hr y).symm)
  exact e ▸ hx

/-- A Cartan source with the prescribed Lie image realizes the grading pair. -/
def transport : PairTransport i h.ambient where
  forward := F.toCut h hr
  backward := F.fromCut h hr
  geom := F.toCut_geometric h hr
  invGeom := F.fromCut_geometric h hr
  group_left := F.compact.equiv.symm_apply_apply
  group_right := F.compact.equiv.apply_symm_apply
  lie_left := (F.lieEquiv h hr).symm_apply_apply
  lie_right := (F.lieEquiv h hr).apply_symm_apply
  group_over := F.group_eq
  lie_over := F.lieEquiv_val h hr

/-- A single coefficient identification suffices to compare derived values
in both directions. -/
theorem derived_iff {V : ModuleRep.{v,u,w} P} {W : ModuleRep.{v,u,w} h.pair}
    {M : ModuleRep.{v,u,z} R.harishChandraPair} {n : ℕ}
    (e : V.IsEquivalentAlong W F.compact.equiv.toMonoidHom (F.lieEquiv h hr)) :
    IsDerivedRightAdjointValue i n V M ↔ IsDerivedRightAdjointValue h.ambient n W M := by
  refine ⟨fun hv => (F.transport h hr).symm.derived hv ?_,
    fun hw => (F.transport h hr).derived hw e⟩
  obtain ⟨a,ha,ha'⟩ := e
  refine ⟨a.symm,?_,?_⟩
  · intro k x
    apply a.injective
    change a (a.symm (W.groupAction k x)) = a (V.groupAction (F.compact.equiv.symm k) (a.symm x))
    have hg : a (V.groupAction (F.compact.equiv.symm k) (a.symm x)) =
        W.groupAction (F.compact.equiv (F.compact.equiv.symm k)) (a (a.symm x)) := ha _ _
    rw [hg,F.compact.equiv.apply_symm_apply,a.apply_symm_apply,a.apply_symm_apply]
  · intro y x
    apply a.injective
    change a (a.symm (W.lieAction y x)) = a (V.lieAction ((F.lieEquiv h hr).symm y) (a.symm x))
    have hl : a (V.lieAction ((F.lieEquiv h hr).symm y) (a.symm x)) =
        W.lieAction (F.lieEquiv h hr ((F.lieEquiv h hr).symm y)) (a (a.symm x)) := ha' _ _
    rw [hl,(F.lieEquiv h hr).apply_symm_apply,a.apply_symm_apply,a.apply_symm_apply]

end CartanSource
end Langlands.RealReductive.VoganCartan

import Langlands.Endoscopy.GenericIntertwining.ClassicalLevel
import Langlands.Endoscopy.GenericIntertwining.FlatInductionProof
import Langlands.Representation.Plancherel.DynamicOppositeCanonicalScalar
import Langlands.Representation.Aubert.General.DynamicNestedParabolicTransitivityStatement
import Langlands.GroupScheme.Rational.DynamicNestedParabolicDecompositionProof
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting

/-! # Restricting a special compact in normalized induction by stages -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

universe u

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}

local notation "Γ" => RationalPoint k G.X

open Aubert.General Plancherel.DynamicOppositeCanonicalScalar

local notation "Y" => (CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of k))) ⟶ G)
local notation "X₀" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (hG : IsConnectedReductive G)

include hG in
/-- The outer parabolic with its continuous dynamic projection. -/
theorem outer (ψ : Y) : OuterParabolic (parabolic ψ) (levi ψ) (radical ψ) where
  split := decomposition ψ
  closedLevi := levi_isClosed ψ
  closedRadical := radical_isClosed ψ
  continuous := projection_continuous ψ
  unimodular := isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ (compact_containment hG ψ)

/-- Use the intersection with the outer Levi for the inner induction. -/
def stages (h : Dynamic.IsCompatibleNestedPair χ ψ) : Refinement (outer hG ψ) :=
  let H := dynamicNestedParabolicDecomposition k G hG χ ψ h
  { P := parabolic χ
    M := levi χ
    N := radical χ
    split := decomposition χ
    closed := radical_isClosed χ
    unimodular := isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ (compact_containment hG χ)
    parabolic_le := h.1 X₀
    levi_le := h.2.1 X₀
    innerSplit := dynamic_nested_isSemidirectDecomposition_in_levi χ ψ H X₀
    radical := (H X₀).2.2.2.2.2.1 }

namespace CompactModel

variable (C : CompactModel i)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
/-- For a cocharacter on the chosen torus the Levi projection preserves the level. -/
theorem projection_mem (hψ : OnTorus i ψ) (a : parabolic ψ) (ha : a.val ∈ C.K) :
    ((decomposition ψ).projection a).val ∈ C.K := by
  obtain ⟨t, rfl⟩ := hψ
  obtain ⟨d, hd, hP⟩ := C.level.parabolics
  have h := BruhatTits.SpecialCompact.mul_mem_iff_of_weylRepresentatives
    C.level.reductive C.level.torus hd C.level.representatives hP t
    ((decomposition (CommGroupScheme.groupHom t ≫ i)).projection a).property ((decomposition (CommGroupScheme.groupHom t ≫ i)).projection_inv_mul_mem a)
  exact (h.mp (by rw [mul_inv_cancel_left]; exact ha)).1

/-- Project `l = p k` inside the outer parabolic. The unipotent correction of
`p` is still in the smaller parabolic and the projection of `k` stays in the level. -/
theorem innerModel (h : Dynamic.IsCompatibleNestedPair χ ψ) (hψ : OnTorus i ψ) :
    (stages C.level.reductive h).InnerModel C.K.toSubgroup (C.K.toSubgroup.subgroupOf (levi ψ)) := by
  refine ⟨fun _ ha => ha, fun l => ?_⟩
  obtain ⟨p, a, he⟩ := C.iwasawa χ l
  let q : parabolic ψ := ⟨p.val, h.1 X₀ p.property⟩
  have ha : a.val ∈ parabolic ψ := by
    have hm := (parabolic ψ).mul_mem ((parabolic ψ).inv_mem q.property)
      ((decomposition ψ).levi_le l.property)
    rw [he, show q.val = p.val from rfl, inv_mul_cancel_left] at hm
    exact hm
  let b : parabolic ψ := ⟨a.val, ha⟩
  have hU : radical ψ ≤ parabolic χ :=
    (NestedParabolic.unipotent_le (stages C.level.reductive h).radical).trans
      (decomposition χ).unipotent_le
  have hp : ((decomposition ψ).projection q).val ∈ parabolic χ := by
    have hm := (parabolic χ).mul_mem (show q.val ∈ parabolic χ from p.property)
      ((parabolic χ).inv_mem (hU ((decomposition ψ).projection_inv_mul_mem q)))
    rwa [mul_inv_rev, mul_inv_cancel_left, inv_inv] at hm
  refine ⟨⟨(decomposition ψ).projection q, hp⟩,
    ⟨(decomposition ψ).projection b, C.projection_mem hψ b a.property⟩, ?_⟩
  have he' : (⟨l.val, (decomposition ψ).levi_le l.property⟩ : parabolic ψ) = q * b :=
    Subtype.ext he
  exact ((decomposition ψ).projection_levi l).symm.trans
    ((congrArg (decomposition ψ).projection he').trans (map_mul _ _ _))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A flat extension through any specified parameter along an exponential line. -/
theorem flat (π : ℂ → Representation ℂ (datum χ).M V) (a : (datum χ).M → ℝ)
    (hπ : ∀ s m, π s m = Complex.exp (s * a m) • π 0 m)
    (ha : Continuous a) (hm : ∀ m m', a (m * m') = a m + a m')
    (z : ℂ) (f : (datum χ).sections (π z)) :
    ∃ F, Flat (datum χ) C.K.toSubgroup π F ∧ F z = f :=
  (datum χ).exists_flat_of_line (parabolic_isClosed χ) (projection_continuous χ)
    C.compact C.K.isOpen (C.iwasawa χ) π a hπ ha hm z f

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl

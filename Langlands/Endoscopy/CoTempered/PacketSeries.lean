import Langlands.Endoscopy.CoTempered.PairedCoordinates

/-! # From the packet parabolic to a family of inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification GenericIntertwining Aubert.General Plancherel
open scoped NNReal

universe g r
variable {G M : Type g} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
  (P : ParabolicModel G M)

/-- Actual subgroups obtained from the section and projection of the packet model. -/
def levi : Subgroup G := P.lift.range.map P.P.subtype
def radical : Subgroup G := P.project.ker.map P.P.subtype

theorem split : IsSemidirectDecomposition P.P (levi P) (radical P) := by
  refine ⟨Subgroup.map_subtype_le _, Subgroup.map_subtype_le _, ?_, ?_⟩
  · rw [Subgroup.le_normalizer_iff]
    rintro h hh _ ⟨y, hy, rfl⟩
    exact ⟨(⟨h,hh⟩ : P.P) * y * (⟨h,hh⟩ : P.P)⁻¹, by
      change P.project ((⟨h,hh⟩ : P.P) * y * (⟨h,hh⟩ : P.P)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, (show P.project y = 1 from hy), mul_one,
        mul_inv_cancel], rfl⟩
  · have eq (H : Subgroup P.P) : (H.map P.P.subtype).subgroupOf P.P = H :=
      Subgroup.map_subtype_inj.mp (Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le _))
    rw [levi, radical, eq, eq]
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      rintro _ ⟨m, rfl⟩ hm
      have h : P.project (P.lift m) = 1 := hm
      rw [P.section_eq] at h
      rw [h, map_one]
    · apply Set.eq_univ_iff_forall.mpr
      intro y
      exact ⟨P.lift (P.project y), ⟨_, rfl⟩, (P.lift (P.project y))⁻¹ * y, by
        change P.project _ = 1
        rw [map_mul, map_inv, P.section_eq, inv_mul_cancel], mul_inv_cancel_left _ _⟩

def sectionMap : M →* levi P :=
  (P.P.subtype.comp P.lift).codRestrict (levi P) fun m => ⟨P.lift m, ⟨m, rfl⟩, rfl⟩

def fromLevi : levi P →* M := P.project.comp (Subgroup.inclusion (split P).levi_le)

@[simp] theorem from_section (m : M) : fromLevi P (sectionMap P m) = m := P.section_eq m

@[simp] theorem section_from (m : levi P) : sectionMap P (fromLevi P m) = m := by
  obtain ⟨g, y, ⟨a, rfl⟩, rfl⟩ := m
  change sectionMap P (P.project (P.lift a)) = sectionMap P a
  rw [P.section_eq]

def coordinates : levi P ≃ₜ* M where
  toFun := fromLevi P
  invFun := sectionMap P
  left_inv := section_from P
  right_inv := from_section P
  map_mul' := (fromLevi P).map_mul
  continuous_toFun := P.contProject.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp P.contLift).subtype_mk _

theorem projection (p : P.P) : (split P).projection p = sectionMap P (P.project p) := by
  apply ((split P).projection_eq_iff _ _).mpr
  exact ⟨(P.lift (P.project p))⁻¹ * p, by
    change P.project ((P.lift (P.project p))⁻¹ * p) = 1
    rw [map_mul, map_inv, P.section_eq, inv_mul_cancel], rfl⟩

variable [T2Space M]

def parabolic : Parabolic G where
  P := P.P
  M := levi P
  N := radical P
  split := split P
  closed := P.closed.isClosedMap_subtype_val _ (isClosed_eq P.contProject continuous_const)

def lift (w : P.Lift) : Lift (parabolic P) (parabolic P) where
  rep := w.rep
  carries := by
    intro g
    constructor
    · rintro ⟨_, ⟨m,rfl⟩, rfl⟩
      exact ⟨_, ⟨w.act m, rfl⟩, w.acts m⟩
    · rintro ⟨_, ⟨m,rfl⟩, eq⟩
      refine ⟨_, ⟨w.act.symm m,rfl⟩, ?_⟩
      have h := w.acts (w.act.symm m)
      rw [w.act.apply_symm_apply] at h
      exact mul_left_cancel (mul_right_cancel (h.symm.trans eq))

omit [T2Space M] in
theorem continuous_projection : Continuous (split P).projection := by
  have e : (split P).projection = (sectionMap P).comp P.project :=
    MonoidHom.ext (projection P)
  rw [e]
  exact (coordinates P).symm.continuous.comp P.contProject

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}

/-- Geometric and unramified data in the original product coordinates.
The packet representation is the untwisted point of the family. -/
structure Parameters (K : OpenSubgroup G) where
  compact : IsCompact (K : Set G)
  iwasawa : ∀ g : G, ∃ p : P.P, ∃ k : K, g = (p : G) * (k : G)
  half : P.half = (parabolic P).half
  rank : ℕ
  ν : Fin rank → (M →* ℝ≥0ˣ)
  continuous : ∀ i, Continuous (ν i)
  χ : ℂ → unramifiedCharacters ν
  zero : χ 0 = 1

variable (π : SmoothRep.{0,g,r} ℂ M) (D : Parameters P K)

def series : Series.{g,r,0} ℂ K where
  D := parabolic P
  closed := P.closed
  projection := continuous_projection P
  compact := D.compact
  iwasawa := D.iwasawa
  A := SmoothRep.of (π.representation.comp (coordinates P).toMonoidHom)
    (isSmooth_comp _ (coordinates P).continuous π.isSmooth)
  rank := D.rank
  ν i := (D.ν i).comp (coordinates P).toMonoidHom
  continuous i := (D.continuous i).comp (coordinates P).continuous
  χ s := unramifiedCharactersHomeomorph (coordinates P).symm D.ν (D.χ s)

theorem reindex : P = (series P π D).model.reindex (coordinates P) := by
  have h : P.project = (coordinates P).toMonoidHom.comp (split P).projection := by
    ext p
    change P.project p = fromLevi P ((split P).projection p)
    rw [projection, from_section]
  have e := D.half
  change (⟨P.P, P.closed, P.project, P.lift, P.section_eq, P.contProject, P.contLift, P.half⟩ :
    ParabolicModel G M) = ⟨P.P, P.closed, (coordinates P).toMonoidHom.comp (split P).projection,
    P.lift, _, _, _, (parabolic P).half⟩
  congr 1

def atZero : ((series P π D).family 0).Equiv
    (π.representation.comp (coordinates P).toMonoidHom) := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ π) ?_
  intro m
  ext v
  change ((D.χ 0).val (coordinates P m) : ℂ) • (π.representation (coordinates P m) v) =
    π.representation (coordinates P m) v
  rw [D.zero]
  exact one_smul ℂ _

/-- Both identifications use the same ambient Weyl representative and the
identity on the original space of inducing vectors. -/
def identification (w : P.Lift) :
    LeviCoordinates ((series P π D).family 0) ((series P π D).modelLift (lift P w))
      π.representation w :=
  LeviCoordinates.ofReindex (coordinates P) (atZero P π D) (reindex P π D) rfl

section Maximal
open Parameter
universe u v w i o
variable {W : Type u} [Group W] [TopologicalSpace W] {k : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} k} {x : Key k} {H X : LocalGroup.{g}}
  [NonarchimedeanGroup H.X] {τ : LocalGroup.Irr.{g,r} X}
  (A : PairedExtension.Model B x H X τ) {U : OpenSubgroup H.X}
  (E : Parameters A.P U) (c : (B.packet x).Support)

/-- The maximal family belongs to the fixed GL representation and the
selected residual class. -/
abbrev maximal : Series.{g,r,0} ℂ U :=
  series A.P (SmoothRep.of (PairedExtension.levi B x τ c) (A.adm c).1) E

abbrev maximalLift : Lift (maximal A E c).D (maximal A E c).D := lift A.P A.w

def maximalCoordinates :
    LeviCoordinates ((maximal A E c).family 0) ((maximal A E c).modelLift (maximalLift A E c))
      (PairedExtension.levi B x τ c) A.w :=
  identification A.P (SmoothRep.of (PairedExtension.levi B x τ c) (A.adm c).1) E A.w

set_option maxHeartbeats 1200000 in
theorem maximal_selfMap (f : ((maximal A E c).induced 0).Sec) :
    (maximalCoordinates A E c).source
      ((maximal A E c).extension (maximalLift A E c) (maximalCoordinates A E c) (A.op c)
        ((maximal A E c).normalized (maximalLift A E c) (maximalCoordinates A E c) (A.op c) f)) =
    A.paired c ((maximalCoordinates A E c).source f) :=
  (maximal A E c).selfMap (maximalLift A E c) (maximalCoordinates A E c) (A.op c) f

end Maximal
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries

import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetHeightCosets

/-! # Refinement of the grade kernel by an enclosing grade

The module states `KernelSpecialLiftStatement`: along an inclusion of compacts,
every permutation of an enclosing grade induced by an element of the grade
kernel is also induced by an element of the grade kernel fixing the base
position. It proves `KernelRefinementStatement` (module `FacetHeightLawInputs`)
from it (`kernelRefinement_of_specialLift`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- **Lifts of enclosing permutations to the special compact.** In one field,
for an inclusion `i : U.Inclusion U₀` of compacts at a position `v` and a depth
`d`, every element `x` of the compact of `U` acting trivially on all grades of
the position has a partner `y` in that compact which fixes the base position
`v₀` and induces the same permutations as `x` on all grades of the position and
on the enclosing grade `t₀.grade v d`. -/
def KernelSpecialLiftStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U₀ : Y₀.At Z₀}
      (i : U.Inclusion U₀) (x : U.compact.K), U.gradePerm x = 1 →
      ∃ y : U.compact.K, Y.C.Fixes v₀ y.val ∧ i.jointPerm d y = i.jointPerm d x

namespace Inherited.At

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
  {Z : Residual t v} {Z₀ : Residual t₀ v}

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

variable (U : Y.At Z)

theorem gradeKernel_le : U.gradeKernel ≤ U.compact.K := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

theorem mem_gradeKernel_iff (g : U.compact.K) : g.val ∈ U.gradeKernel ↔ U.gradePerm g = 1 := by
  constructor
  · rintro ⟨h, hh, he⟩
    rwa [show h = g from Subtype.ext he] at hh
  · exact fun hg => ⟨g, hg, rfl⟩

/-- The kernel of the reduction lies in the grade kernel. -/
theorem positive_le_gradeKernel : U.compact.positive ≤ U.gradeKernel := by
  rintro _ ⟨g, hg, rfl⟩
  refine (U.mem_gradeKernel_iff g).mpr ?_
  funext d
  change MulAction.toPermHom Z.H (t.grade v d) (U.compact.red g) = 1
  rw [MonoidHom.mem_ker.mp hg, map_one]

theorem isOpen_gradeKernel : IsOpen (U.gradeKernel : Set (rationalPoints Y.C.G)) :=
  Subgroup.isOpen_mono U.positive_le_gradeKernel U.compact.kerOpen

theorem isCompact_gradeKernel : IsCompact (U.gradeKernel : Set (rationalPoints Y.C.G)) :=
  U.compact.isCompact.of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ U.isOpen_gradeKernel) U.gradeKernel_le

namespace Inclusion

variable {U} {U₀ : Y₀.At Z₀} (i : U.Inclusion U₀) (d : ℚ)

/-- The permutation of the enclosing grade induced by the grade kernel. -/
def kernelAction : U.gradeKernel →* Equiv.Perm (t₀.grade v d) :=
  (i.action d).comp (Subgroup.inclusion U.gradeKernel_le)

theorem locallyConstant_kernelAction : IsLocallyConstant (i.kernelAction d) :=
  (i.locallyConstant_action d).comp_continuous (continuous_inclusion U.gradeKernel_le)

theorem jointPerm_eq_one_iff (g : U.compact.K) :
    i.jointPerm d g = 1 ↔ U.gradePerm g = 1 ∧ i.action d g = 1 :=
  Prod.mk_eq_one

/-- The joint kernel is the kernel of the enclosing action on the grade kernel. -/
theorem kernelAction_ker_map :
    (i.kernelAction d).ker.map U.gradeKernel.subtype = i.jointKernel d := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hxa⟩ := a.property
    refine ⟨x, ?_, hxa⟩
    have hxa' : Subgroup.inclusion U.gradeKernel_le a = x := Subtype.ext hxa.symm
    refine MonoidHom.mem_ker.mpr ((i.jointPerm_eq_one_iff d x).mpr ⟨hx, ?_⟩)
    rw [← hxa']
    exact MonoidHom.mem_ker.mp ha
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hg, ha⟩ := (i.jointPerm_eq_one_iff d x).mp (MonoidHom.mem_ker.mp hx)
    refine ⟨⟨x.val, (U.mem_gradeKernel_iff x).mpr hg⟩, ?_, rfl⟩
    refine MonoidHom.mem_ker.mpr ?_
    change i.action d (Subgroup.inclusion U.gradeKernel_le ⟨x.val, _⟩) = 1
    rw [show Subgroup.inclusion U.gradeKernel_le ⟨x.val, (U.mem_gradeKernel_iff x).mpr hg⟩ = x
      from Subtype.ext rfl]
    exact ha

end Inclusion
end Inherited.At

/-- `KernelRefinementStatement` follows from `KernelSpecialLiftStatement`: the
law of the height on cosets of the joint kernel is its law on cosets of the
grade kernel, because the height is right invariant under the fixer of the base
position. -/
theorem kernelRefinement_of_specialLift (h : KernelSpecialLiftStatement.{i,x,y,r,u,w}) :
    KernelRefinementStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t t₀ v₀ v d N
    hp hn he h₀ hv he₀ h₀₀ hv₀ Y Y₀ Z Z₀ U U₀ i J g H
  have hl : CosetAverage.Lifts (i.kernelAction d) Y.base.model.integralPoints := by
    intro a
    let x : U.compact.K := Subgroup.inclusion (Inherited.At.gradeKernel_le U) a
    have hx : U.gradePerm x = 1 := (U.mem_gradeKernel_iff x).mp a.property
    obtain ⟨y, hy₀, hy⟩ := h hp hn he h₀ hv he₀ h₀₀ hv₀ (d := d) i x hx
    have hyg : U.gradePerm y = U.gradePerm x := congrArg Prod.fst hy
    have hya : i.action d y = i.action d x := congrArg Prod.snd hy
    refine ⟨⟨y.val, (U.mem_gradeKernel_iff y).mpr (hyg.trans hx)⟩,
      (Y.base.points y.val).mpr hy₀, ?_⟩
    change i.action d (Subgroup.inclusion _ ⟨y.val, _⟩) = i.action d x
    rw [show Subgroup.inclusion (Inherited.At.gradeKernel_le U)
      ⟨y.val, (U.mem_gradeKernel_iff y).mpr (hyg.trans hx)⟩ = y from Subtype.ext rfl]
    exact hya
  have hk := J.heightMass_kernel U.gradeKernel U.isOpen_gradeKernel U.isCompact_gradeKernel
    (i.kernelAction d) (i.locallyConstant_kernelAction d) hl g H
  rw [i.kernelAction_ker_map d] at hk
  exact hk

end Langlands.Endoscopy.Weighted.Facet

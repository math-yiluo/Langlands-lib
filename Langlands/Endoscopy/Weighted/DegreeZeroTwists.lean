import Langlands.Endoscopy.Weighted.FrobeniusTwistAverage
import Langlands.Endoscopy.Weighted.ToralNeutralDegree
import Langlands.Endoscopy.Weighted.PairedTraceCenters

/-! # Frobenius twists of a group acting in degree zero -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] (m : Γ →* D.datum.Aut)

namespace ToralMonodromy
open Representation

theorem project_relations : (LinearMap.ker (project m)).toAddSubgroup = centerRelations D m ∅ := by
  have hk : LinearMap.ker (project m) = Coinvariants.ker (LocalDuality.cocharacterAction m) := by
    ext y
    exact Coinvariants.mk_eq_zero _
  rw [hk]
  apply le_antisymm
  · apply show Coinvariants.ker _ ≤ (centerRelations D m ∅).toIntSubmodule from
      Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g,y⟩,rfl⟩
    exact (centerRelations D m ∅).neg_mem_iff.mp (by
      change -((m g).coweightEquiv.symm y - y) ∈ centerRelations D m ∅
      rw [neg_sub]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨g,y,rfl⟩))
  · apply show _ ≤ Coinvariants.ker (LocalDuality.cocharacterAction m) from
      sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨g,y,rfl⟩
      rw [← neg_sub]
      exact Submodule.neg_mem _ (Coinvariants.mem_ker_of_eq (ρ := LocalDuality.cocharacterAction m)
        g y _ rfl)
    · rintro _ ⟨i,hi,_⟩
      exact hi.elim

variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W]
    {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)

/-- The order of the degree kernel equals the paired component factor. -/
theorem card_degree_kernel (h : centerRelations D m ∅ = E.equations) :
    Nat.card (LinearMap.ker (degree m)) = E.order := by
  rw [← relIndex_dualNeutral_fixed, fixed_eq_annihilator, project_relations, h,
    dualNeutral_latticeAnnihilator, E.saturation, E.component_index]

end ToralMonodromy

namespace TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open Langlands.GroupTheory Langlands.ProfiniteCohomology
open scoped CategoryTheory.MonObj Classical
universe u
variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom]
local notation "σ₀" => geometricFrobeniusOnPoints k G.toGrp
local notation "cl" => Langlands.GroupTheory.twistClass (σ₀)
local notation "p" => ToralMonodromy.project m
local notation "d" => ToralMonodromy.degree m

/-- A component calculation on geometric points in terms of the integral
cocharacter coinvariants, for an action preserving degree zero. -/
structure DegreePresentation (τ : D.datum.Aut) where
  coordinate : geometricPoints k G →* Multiplicative (ToralMonodromy.Classes m)
  neutral : coordinate.ker = (neutralInclusion k G).range
  image (v : ToralMonodromy.Classes m) : Multiplicative.ofAdd v ∈ coordinate.range ↔
    ToralMonodromy.degree m v = 0
  frobenius (x : geometricPoints k G) (y : D.Y) :
    (coordinate x).toAdd = ToralMonodromy.project m y →
    (coordinate (σ₀ x)).toAdd = ToralMonodromy.project m (τ.coweightEquiv.symm y)

namespace DegreePresentation
variable {m k G} {τ : D.datum.Aut} (T : DegreePresentation m k G τ)
    (ht : ∀ y : D.Y, y - τ.coweightEquiv.symm y ∈ centerRelations D m ∅)

include ht in
theorem fixed (x : geometricPoints k G) : T.coordinate (σ₀ x) = T.coordinate x := by
  obtain ⟨y, hy⟩ := ToralMonodromy.project_surjective m (T.coordinate x).toAdd
  apply Multiplicative.toAdd.injective
  rw [T.frobenius x y hy.symm, ← hy]
  have h := ht y
  rw [← ToralMonodromy.project_relations] at h
  change (p) (y - τ.coweightEquiv.symm y) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

include ht in
theorem change_range : (twistChange (σ₀)).range = T.coordinate.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker]
    change T.coordinate (x * (σ₀ x)⁻¹) = 1
    rw [map_mul, map_inv, T.fixed ht, mul_inv_cancel]
  · rw [T.neutral]
    intro x hx
    have h : componentProjection k G x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    obtain ⟨g, _, hg⟩ := (neutralPoint k G).2.2.2.1 x h
    exact ⟨g,hg⟩

/-- Degree coordinates on geometric points, with codomain restricted to degree zero. -/
def zeroCoordinate : geometricPoints k G →* Multiplicative (LinearMap.ker (d)) where
  toFun x := Multiplicative.ofAdd ⟨(T.coordinate x).toAdd, (T.image _).mp ⟨x,rfl⟩⟩
  map_one' := Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd
    T.coordinate.map_one))
  map_mul' x y := Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd
    (T.coordinate.map_mul x y)))

theorem zeroCoordinate_surjective : Function.Surjective T.zeroCoordinate := by
  intro z
  obtain ⟨x,hx⟩ := (T.image z.toAdd.val).mpr z.toAdd.property
  exact ⟨x, Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd hx))⟩

theorem zeroCoordinate_ker : T.zeroCoordinate.ker = T.coordinate.ker := by
  ext x
  exact ⟨fun h => Multiplicative.toAdd.injective (congrArg (fun a => (Multiplicative.toAdd a).val)
    (MonoidHom.mem_ker.mp h)), fun h => Multiplicative.toAdd.injective
      (Subtype.ext (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp h)))⟩

/-- Geometric Frobenius classes are indexed by the kernel of integral degree. -/
def index (ht : ∀ y : D.Y, y - τ.coweightEquiv.symm y ∈ centerRelations D m ∅) :
    Classes k G ≃* Multiplicative (LinearMap.ker (d)) :=
  (QuotientGroup.quotientMulEquivOfEq ((T.change_range ht).trans T.zeroCoordinate_ker.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ T.zeroCoordinate_surjective)

include ht in
theorem index_apply (x : geometricPoints k G) : T.index ht ((cl) x) = T.zeroCoordinate x := rfl

variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W]
    {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)

include T ht in
theorem card (h : centerRelations D m ∅ = E.equations) : Nat.card (Classes k G) = E.order := by
  exact (Nat.card_congr (T.index ht).toEquiv).trans ((Nat.card_congr Multiplicative.toAdd).trans
    (ToralMonodromy.card_degree_kernel m E h))

include T ht in
theorem card_pointH1 [QuasiCompact G.X.hom] [IsSmoothRep (pointModule k G)]
    (h : centerRelations D m ∅ = E.equations) : Nat.card (pointH1 k G) = E.order := by
  obtain ⟨e, _⟩ := classes_equiv k G
  exact (Nat.card_congr e.toEquiv).trans (T.card ht E h)

end DegreePresentation
end TwistAverage
end Langlands.Endoscopy.Weighted

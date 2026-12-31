import Langlands.Endoscopy.Classification.LocalAubertTwistProjection
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.Representation.LocallyConstant.CompactSupport

/-! Compact open tests for the two comparisons in a projected ordered row. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
universe u v w i g r o a l t b d

namespace Orbital
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characteristic functions of compact clopen subsets of the allowed locus. -/
def indicators (U : Set X) : Set (SchwartzBruhat X) :=
  {f | ∃ V : Set X, ∃ h : IsClopen V, ∃ c : IsCompact V, V ⊆ U ∧ f = characteristic h c}

theorem span_indicators {U : Set X} (f : SchwartzBruhat X)
    (h : Function.support (f : X → ℂ) ⊆ U) :
    f ∈ Submodule.span ℂ (indicators U) := by
  have fin : (Set.range (f : X → ℂ)).Finite :=
    CompactAction.LocallyConstantModule.CompactSupport.range_finite
      (R := ℂ) (X := X) (V := ℂ) ⟨⟨f, f.locallyConstant⟩, f.hasCompactSupport⟩
  let S := fin.toFinset.erase 0
  have nz (z : ↥S) : z.val ≠ 0 := (Finset.mem_erase.mp z.property).1
  have cl (z : ↥S) : IsClopen {x | f x = z.val} :=
    ⟨f.locallyConstant.isClosed_fiber _, f.locallyConstant.isOpen_fiber _⟩
  let e (z : ↥S) := characteristic (cl z) (isCompact_fiber f (nz z))
  have decomp : f = ∑ z : ↥S, z.val • e z := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    by_cases hx : f x = 0
    · rw [hx]
      symm
      apply Finset.sum_eq_zero
      intro z _
      change z.val * e z x = 0
      rw [show e z x = 0 from Set.indicator_of_notMem
        (show x ∉ {x | f x = z.val} from fun he => nz z (he.symm.trans hx)) _, mul_zero]
    · let y : ↥S := ⟨f x, Finset.mem_erase.mpr ⟨hx, fin.mem_toFinset.mpr ⟨x,rfl⟩⟩⟩
      rw [Finset.sum_eq_single y]
      · change f x = f x * e y x
        rw [show e y x = 1 from Set.indicator_of_mem (show x ∈ {x | f x = y.val} from rfl) _,
          mul_one]
      · intro z _ hzy
        change z.val * e z x = 0
        rw [show e z x = 0 from Set.indicator_of_notMem
          (show x ∉ {x | f x = z.val} from fun he => hzy (Subtype.ext he.symm)) _, mul_zero]
      · simp
  rw [decomp]
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨_, cl z, isCompact_fiber f (nz z), ?_, rfl⟩
  intro x hx
  exact h (show f x ≠ 0 from fun he => nz z (hx.symm.trans he))

theorem span_all_indicators :
    Submodule.span ℂ (indicators (Set.univ : Set X)) = ⊤ :=
  top_unique fun f _ => span_indicators f (Set.subset_univ _)

theorem distributions_on_rectangles (L : Distribution (X × Y))
    (P : Distribution X) (N : Distribution Y)
    (h : ∀ p ∈ indicators Set.univ, ∀ n ∈ indicators Set.univ,
      L (SchwartzBruhat.tensor p n) = P p * N n)
    (p : SchwartzBruhat X) (n : SchwartzBruhat Y) :
    L (SchwartzBruhat.tensor p n) = P p * N n := by
  have hp : p ∈ Submodule.span ℂ (indicators Set.univ) := span_indicators _ (Set.subset_univ _)
  have hn : n ∈ Submodule.span ℂ (indicators Set.univ) := span_indicators _ (Set.subset_univ _)
  change L (SchwartzBruhat.tensorBilinear p n) = _
  induction hp using Submodule.span_induction with
  | mem p hp =>
    induction hn using Submodule.span_induction with
    | mem n hn => exact h p hp n hn
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, map_add, a, b, map_add, mul_add]
    | smul _ _ _ a => rw [map_smul, map_smul, a, map_smul]; exact mul_left_comm _ _ _
  | zero => simp
  | add _ _ _ _ a b =>
    rw [map_add, LinearMap.add_apply, map_add, a, b, map_add, add_mul]
  | smul _ _ _ a =>
    rw [map_smul, LinearMap.smul_apply, map_smul, a, map_smul]; exact (mul_assoc _ _ _).symm

variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {L P N : LocalGroup.{g}}
    (C : Ordered k L P N)
    (π : (C.m.N.rows C.m.E → ℂ) →ₗ[ℂ] ℂ)

/-- One linear evaluation of all the normalized source rows. -/
def Ordered.sourceEvaluation : Distribution L.X where
  toFun f := π fun j => (C.m.A.matching C.m.X.d C.m.conv C.m.reps).row j (C.source f)
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext j
    exact map_add ((C.m.A.matching C.m.X.d C.m.conv C.m.reps).row j) (C.source f) (C.source g)
  map_smul' z f := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext j
    exact map_smul ((C.m.A.matching C.m.X.d C.m.conv C.m.reps).row j) z (C.source f)

/-- Evaluate the stable side with the very same linear map, in connected
product coordinates. -/
def Ordered.productEvaluation : Distribution ((connected P).X × (connected N).X) where
  toFun h := π fun j => (C.m.S.tests C.m.conv).orbital j.val
    (Rational.test C.m.ordinary (pullback C.product.toHomeomorph h))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext j
    exact map_add ((C.m.S.tests C.m.conv).orbital j.val)
      (Rational.test C.m.ordinary (pullback C.product.toHomeomorph f))
      (Rational.test C.m.ordinary (pullback C.product.toHomeomorph g))
  map_smul' z f := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext j
    exact map_smul ((C.m.S.tests C.m.conv).orbital j.val) z
      (Rational.test C.m.ordinary (pullback C.product.toHomeomorph f))

end Orbital

open Orbital
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D T : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}

namespace Side.TwistRows.StableValues
variable {p q : B.Side x M} {Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D}
    {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    {Z : q.PrincipalChart.{u,v,w,i,g,r,o,a,b,b,d} D row} (V : Y.StableValues Z)

/-- It suffices to find compatible classes for compact open indicators on
the connected subgroup. -/
def onIndicators (O : I → Distribution (connected (B.group p.key)).X)
    (proj : Z.A.LocalProjection)
    (samples : ∀ h ∈ indicators Set.univ, ∃ y, Z.A.Conditions y ∧
      (∀ R : Y.source, R.val.stableForm h = (Y.ratio R : ℂ) * V.read R y) ∧
      ∀ δ, O δ h = Z.read δ y) : V.Generators where
  tests := indicators Set.univ
  span := span_all_indicators
  ordered := O
  projection := proj
  samples := samples

variable {V} (S : V.Generators)

private def transport {G H : B.C.G} (e : G = H)
    (O : Distribution (connected (B.Y.group H)).X) :
    Distribution (connected (B.Y.group G)).X := by
  subst H
  exact O

/-- The chosen evaluation read on the actual connected factor of the ordered chart. -/
def Generators.factorDistribution (δ : I) :
    Distribution (connected (B.Y.group p.factor.param.group)).X :=
  transport (B := B) (congrArg ECR.Parameter.group p.eq.symm) (S.ordered δ)

theorem Generators.factorDistribution_apply (δ : I)
    (h : B.S.ConnectedTest p.factor.param.group) :
    S.factorDistribution δ (restrict (B.Y.group p.factor.param.group) h.val) = S.value δ h := by
  have aux {G H : B.C.G} (e : G = H)
      (O : Distribution (connected (B.Y.group H)).X) (h : B.S.ConnectedTest G) :
      transport (B := B) e O (restrict (B.Y.group G) h.val) =
        O (restrict (B.Y.group H) (e ▸ h : B.S.ConnectedTest H).val) := by
    subst H
    rfl
  exact aux (congrArg ECR.Parameter.group p.eq.symm) (S.ordered δ) h

end Side.TwistRows.StableValues

namespace Orbital.Atlas.TwistProjection
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    {A : Atlas k T} {q : B.Choice T.transfer x s} {C : Charts k T q}

/-- Test the source only on its prescribed coset and the target only on
rectangles in the ordered product of the connected subgroups. -/
def ofIndicators (ep : B.TrivialEndpoint) (original : Charts k T (T.choice x s))
    (installed : original.atlas = A)
    (rows : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,b,d} A.table x s)
    {pos : q.pos.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).pos A.table}
    {neg : q.neg.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).neg A.table}
    {posValues : pos.StableValues rows.pos} {negValues : neg.StableValues rows.neg}
    (left : posValues.Generators) (right : negValues.Generators)
    (project : rows.O.Regular → (C.ord.m.N.rows C.ord.m.E → ℂ) →ₗ[ℂ] ℂ)
    (source : ∀ δ, ∀ f ∈ indicators {z | z * C.ord.rep⁻¹ ∈ (B.group x).identity},
      rows.rows f δ = C.ord.sourceEvaluation (project δ) f)
    (target : ∀ δ, ∀ p ∈ indicators Set.univ, ∀ n ∈ indicators Set.univ,
      C.ord.productEvaluation (project δ) (SchwartzBruhat.tensor p n) =
        left.factorDistribution δ p * right.factorDistribution δ n) :
    A.TwistProjection.{u,v,w,i,g,r,o,a,l,t,b,d} C where
  original := original
  installed := installed
  rows := rows
  pos := pos
  neg := neg
  posValues := posValues
  negValues := negValues
  left := left
  right := right
  project := project
  source := by
    intro δ f hf
    let R := (LinearMap.proj δ).comp rows.rows
    have support := (C.support_iff ep f).mp hf
    apply LinearMap.eqOn_span (f := R) (g := C.ord.sourceEvaluation (project δ)) (source δ)
    exact span_indicators f (fun z hz => Classical.byContradiction fun h => hz (support z h))
  target := by
    intro δ h
    exact (distributions_on_rectangles (C.ord.productEvaluation (project δ))
      (left.factorDistribution δ) (right.factorDistribution δ) (target δ)
      (restrict (B.Y.group q.pos.factor.param.group) h.1.val)
      (restrict (B.Y.group q.neg.factor.param.group) h.2.val)).trans
        (congrArg₂ (· * ·) (left.factorDistribution_apply δ h.1)
          (right.factorDistribution_apply δ h.2))

end Orbital.Atlas.TwistProjection
end Langlands.Endoscopy.Classification.PacketTable

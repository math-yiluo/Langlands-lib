import Langlands.Endoscopy.Classification.ComponentEvaluation
import Langlands.Endoscopy.Classification.LateComponentTrace
import Langlands.Endoscopy.Classification.ReflectedRows
import Langlands.Endoscopy.Generic.TableRestrictionProof
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar

/-! # The full labels above a connected local factor -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis BaseChange Tempered Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o b

namespace LocalGroup
variable {L : LocalGroup.{g}}

/-- Containment on the open identity subgroup, before taking traces. -/
def Above (π : L.Irr.{g,r}) (a : L.onIdentity.Irr.{g,b}) : Prop :=
  ∃ j : (L.onIdentity.model a).representation.IntertwiningMap
      ((L.model π).representation.comp L.identity.toSubgroup.subtype), j ≠ 0

local instance compactIdentity (L : LocalGroup.{g}) : LocallyCompactSpace L.identity.toSubgroup :=
  L.identity.isOpen.locallyCompactSpace

local instance haarIdentity (L : LocalGroup.{g}) : L.onIdentity.haar.IsHaarMeasure :=
  BaseChange.isHaarMeasure_comap_subtypeVal _ L.identity.isOpen L.haar

theorem Reflection.measure (D : L.Reflection) (hr : L.haar.Regular) :
    MeasurePreserving D.c L.onIdentity.haar L.onIdentity.haar := by
  have : L.onIdentity.haar.Regular :=
    Measure.Regular.comap' L.haar L.identity.isOpen.isOpenEmbedding_subtypeVal
  exact RankinSelberg.measurePreserving_involutive_automorphism D.c D.involutive L.onIdentity.haar

private theorem theta_inside (π : L.Irr.{g,r}) (f : L.IdentityTest)
    (h : IsAdmissible ((L.model π).representation.comp L.identity.toSubgroup.subtype)) :
    L.theta π f.val = Character.distribution L.onIdentity.haar
      ((L.model π).representation.comp L.identity.toSubgroup.subtype) h (L.inside f) := by
  have he : SchwartzBruhat.extendZero L.identity.isOpen (L.inside f) = f.val := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ L.identity
    · rw [SchwartzBruhat.extendZero_apply_of_mem _ _ hy]; rfl
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hy, f.property y hy]
  let ρ := (L.model π).representation
  have h₀ := cosetRestriction L.identity.toSubgroup L.identity.isOpen L.haar L.onIdentity.haar
    rfl ρ π.property h 1 1 (L.inside f)
  rw [show (1 : Module.End ℂ (L.model π)) ∘ₗ ρ 1 = 1 by rw [map_one]; rfl,
    twistedDistribution_one, twistedDistribution_one] at h₀
  change Character.distribution L.haar ρ π.property (Hecke.TestFunction.leftTranslate 1
    (SchwartzBruhat.extendZero L.identity.isOpen (L.inside f))) = _ at h₀
  rw [Hecke.TestFunction.leftTranslate_one, he] at h₀
  exact h₀

/-- A finite set of distinct full labels, closed under the sign twist and
containing the same connected factor, gives twice the averaged trace. -/
theorem sum_above (D : L.Reflection) (hi : L.identity.toSubgroup.index = 2)
    (hr : L.haar.Regular) (a : L.onIdentity.Irr.{g,b}) (s : Finset L.Irr.{g,r})
    (hs : s.Nonempty) (ha : ∀ π ∈ s, Above π a)
    (closed : ∀ π ∈ s, ∃ τ ∈ s, ∃ e : Representation.Equiv
        ((L.model π).representation.comp L.identity.toSubgroup.subtype)
        ((L.model τ).representation.comp L.identity.toSubgroup.subtype),
      ∀ v, e ((L.model π).representation D.ε v) = -(L.model τ).representation D.ε (e v))
    (f : L.IdentityTest) :
    ∑ π ∈ s, L.theta π f.val = 2 * L.onIdentity.theta a (outerAverage D.c (L.inside f)) := by
  let N := L.identity.toSubgroup
  let ρ := fun π : ↥s => (L.model π.val).representation
  have hadm (π : ↥s) : IsAdmissible ((ρ π).comp N.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup
      (L.model π.val) π.val.property L.identity
  have irr (π : ↥s) : (ρ π).IsIrreducible := π.val.val.exists_eq.choose_spec.choose
  have distinct (π τ : ↥s) (e : Nonempty ((ρ π).Equiv (ρ τ))) : π = τ := by
    apply Subtype.ext
    apply Subtype.ext
    exact π.val.val.exists_eq.choose_spec.choose_spec.symm.trans
      (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv (irr π) (irr τ)).mpr e).trans
        τ.val.val.exists_eq.choose_spec.choose_spec)
  have cover (x : L.X) : x ∈ N ∨ ∃ y : N, x = D.ε * y := by
    by_cases hx : x ∈ N
    · exact .inl hx
    · exact .inr ⟨⟨D.ε * x, (Subgroup.mul_mem_iff_of_index_two hi).mpr
        (iff_of_false D.outside hx)⟩, by change x = D.ε * (D.ε * x); rw [← mul_assoc, D.square, one_mul]⟩
  have : Nonempty ↥s := hs.to_subtype
  rw [← Finset.sum_attach]
  refine Eq.trans (Finset.sum_congr rfl fun π _ => theta_inside π.val f (hadm π)) ?_
  refine (cliffordRestriction N L.onIdentity.haar D.ε D.c D.outside D.square cover D.commute
    (D.measure hr) (L.onIdentity.model a).representation a.property).2
    a.val.exists_eq.choose_spec.choose ρ hadm irr distinct (fun π => ha π.val π.property) ?_ (L.inside f)
  intro π
  obtain ⟨τ,hτ,e,he⟩ := closed _ π.property
  exact ⟨⟨τ,hτ⟩,e,he⟩

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- The determinant twist with its restriction intertwiners. -/
structure ExtensionFibre where
  d : B.S.DetTwist (B.P x).group
  anti : ∀ π : (B.group x).Irr.{g,r}, ∃ e : Representation.Equiv
      (((B.group x).model (d.twist π)).representation.comp (B.group x).identity.toSubgroup.subtype)
      (((B.group x).model π).representation.comp (B.group x).identity.toSubgroup.subtype),
    ∀ y : (B.group x).X, y ∉ (B.group x).identity → ∀ v,
      e (((B.group x).model (d.twist π)).representation y v) =
        -((B.group x).model π).representation y (e v)

namespace ExtensionFibre
variable {B x}

theorem exists_of_index (hi : (B.group x).identity.toSubgroup.index = 2)
    (hr : (B.group x).haar.Regular) : Nonempty (B.ExtensionFibre x) := by
  let L := B.group x
  let N := L.identity.toSubgroup
  let χ : L.X →* ℂˣ := {
    toFun := fun y => if y ∈ N then 1 else -1
    map_one' := by simp
    map_mul' := by
      intro y z
      have h : y * z ∈ N ↔ (y ∈ N ↔ z ∈ N) := Subgroup.mul_mem_iff_of_index_two hi
      by_cases hy : y ∈ N <;> by_cases hz : z ∈ N <;> simp [h, hy, hz] }
  have hχ (y : L.X) : (χ y : ℂ) = if y ∈ L.identity then 1 else -1 := by
    change ((if y ∈ N then 1 else -1 : ℂˣ) : ℂ) = if y ∈ N then 1 else -1
    split <;> simp
  obtain ⟨δ,hδ⟩ := (residualSpectrum B x hr).2.2 χ hχ
  refine ⟨δ,fun π => ?_⟩
  obtain ⟨e⟩ := hδ π
  have h (y : L.X) (v : L.model (δ.twist π)) :
      e ((L.model (δ.twist π)).representation y v) =
        (if y ∈ L.identity then (1 : ℂ) else -1) • (L.model π).representation y (e v) := by
    rw [← hχ]; exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' y) v
  refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_,fun y hy v => ?_⟩
  · intro y
    apply LinearMap.ext
    intro v
    have hh := h y v
    rw [ite_eq_left (show (y.val : L.X) ∈ L.identity from y.property), one_smul] at hh
    exact hh
  · have hh := h y v
    rw [ite_eq_right (show y ∉ L.identity from hy), neg_smul, one_smul] at hh
    exact hh

variable (T : B.ExtensionFibre x)

def labels (π : (B.group x).Irr.{g,r}) : Finset (B.group x).Irr.{g,r} := {π,T.d.twist π}

theorem stable {π τ : (B.group x).Irr.{g,r}} (h : τ ∈ T.labels π) : T.d.twist τ ∈ T.labels π := by
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at *
  rcases h with rfl | rfl
  · exact .inr rfl
  · exact .inl (T.d.involutive _)

variable {π : (B.group x).Irr.{g,r}} {a : (B.group x).onIdentity.Irr.{g,b}}

theorem above (h : LocalGroup.Above π a) : ∀ τ ∈ T.labels π, LocalGroup.Above τ a := by
  intro τ ht
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact h
  obtain ⟨j,hj⟩ := h
  obtain ⟨e,_⟩ := T.anti π
  refine ⟨e.symm.toIntertwiningMap.comp j, fun hz => hj ?_⟩
  ext v
  exact e.symm.toLinearEquiv.injective (by simpa using DFunLike.congr_fun hz v)

theorem identity (D : (B.group x).Reflection) (hi : (B.group x).identity.toSubgroup.index = 2)
    (hr : (B.group x).haar.Regular) (h : LocalGroup.Above π a) (f : (B.group x).IdentityTest) :
    ∑ τ ∈ T.labels π, (B.group x).theta τ f.val =
      2 * (B.group x).onIdentity.theta a (outerAverage D.c ((B.group x).inside f)) := by
  refine LocalGroup.sum_above D hi hr a _ ⟨π, by simp [labels]⟩ (T.above h) ?_ f
  intro τ ht
  refine ⟨T.d.twist τ,T.stable ht,?_⟩
  have ha := T.anti (T.d.twist τ)
  rw [T.d.involutive τ] at ha
  obtain ⟨e,he⟩ := ha
  exact ⟨e,he D.ε D.outside⟩

/-- Project an arbitrary test to the open identity subgroup. -/
def onIdentity (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (f : B.S.Test (B.P x).group) : (B.group x).IdentityTest := by
  refine ⟨B.partTest x 0 f, fun y hy => B.partTest_support x 0 f y ?_⟩
  change (if y ∈ (B.group x).identity then (0 : ZMod 2) else 1) ≠ 0
  rw [ite_eq_right hy]
  exact one_ne_zero

theorem outer_zero (π : (B.group x).Irr.{g,r}) (f : B.S.Test (B.P x).group)
    (hf : B.S.OnComponent 1 f) : ∑ τ ∈ T.labels π, B.S.theta (B.P x).group τ f = 0 := by
  let V := fun τ : ↥(T.labels π) => B.S.theta (B.P x).group τ.val f
  let σ : ↥(T.labels π) → ↥(T.labels π) := fun τ => ⟨T.d.twist τ.val,T.stable τ.property⟩
  have inv : Function.Involutive σ := fun τ => Subtype.ext (T.d.involutive τ.val)
  have hv (τ) : V (σ τ) = -V τ := by
    change B.S.theta (B.P x).group (T.d.twist τ.val) f = _
    rw [T.d.trace τ.val 1 _ hf, show parityCharacter 1 = -1 by simp [parityCharacter], neg_one_mul]
  have h : ∑ τ, V τ = -∑ τ, V τ := by
    calc
      _ = ∑ τ, V (σ τ) := (Equiv.sum_comp inv.toPerm V).symm
      _ = _ := by simp only [hv, Finset.sum_neg_distrib]
  rw [← Finset.sum_attach]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ τ, V τ = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)).resolve_left two_ne_zero

/-- The full orbit trace is evaluated on all tests. -/
theorem trace (D : (B.group x).Reflection) (hi : (B.group x).identity.toSubgroup.index = 2)
    (hr : (B.group x).haar.Regular) (h : LocalGroup.Above π a) (f : B.S.Test (B.P x).group) :
    ∑ τ ∈ T.labels π, B.S.theta (B.P x).group τ f = 2 * (B.group x).onIdentity.theta a
      (outerAverage D.c ((B.group x).inside (onIdentity B x f))) := by
  refine Eq.trans (Finset.sum_congr rfl (fun τ _ => B.partTest_trace x τ f)) ?_
  rw [Finset.sum_add_distrib, T.outer_zero π _ (B.partTest_support x 1 f), add_zero]
  exact T.identity D hi hr h (onIdentity B x f)

/-- There are no further full labels containing this connected constituent. -/
theorem mem_iff (D : (B.group x).Reflection) (hi : (B.group x).identity.toSubgroup.index = 2)
    (hr : (B.group x).haar.Regular) (h : LocalGroup.Above π a) (τ : (B.group x).Irr.{g,r}) :
    τ ∈ T.labels π ↔ LocalGroup.Above τ a := by
  refine ⟨T.above h τ,fun ht => ?_⟩
  let θ := B.S.theta (B.P x).group
  have eq : ∑ σ ∈ T.labels π, θ σ = ∑ σ ∈ T.labels τ, θ σ := by
    funext f
    simp only [Finset.sum_apply, θ, T.trace D hi hr h, T.trace D hi hr ht]
  have hh : LinearIndependent ℂ θ := (residualSpectrum B x hr).1
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp hh)
  have hθ (σ) : g (θ σ) = Finsupp.single σ 1 := by
    have hi' := DFunLike.congr_fun hg (Finsupp.single σ 1)
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using hi'
  have he := DFunLike.congr_fun (congrArg g eq) τ
  by_contra hn
  have hm : τ ∈ T.labels τ := by simp [labels]
  simp only [map_sum, hθ, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', hm, hn, ite_false, ite_true, zero_ne_one] at he

end ExtensionFibre
end PacketTable
end Langlands.Endoscopy.Classification

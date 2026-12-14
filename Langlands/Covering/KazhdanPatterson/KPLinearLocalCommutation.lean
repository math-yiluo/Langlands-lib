import Langlands.Covering.KazhdanPatterson.KPLinearCommutators
import Langlands.Global.AdelicCanonicalL2ContinuousRepresentative

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (n : ℕ)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
open Filter
open scoped commutatorElement
open Langlands.Global.RestrictionSplitCentre MeasureTheory

local notation "A" => AdelicGroupPoints K GLₙ
local notation "μ" => canonicalMeasure K GLₙ
local notation "L₂" => Lp ℂ 2 μ
local notation "X" => CanonicalQuotient K GLₙ
local notation "Γ" => canonicalRationalSubgroup K GLₙ
variable (hG : IsConnectedReductive GLₙ)
local notation "R" => canonicalL2BoundedRightAction hG

/-- The single-place commutators act trivially on the subspace at all but finitely many places. -/
def KPLocalCommutatorsTrivial (V : Submodule ℂ L₂) : Prop :=
  ∃ s : Finset (Place K), ∀ i : Place K, i ∉ s → ∀ a b : PlaceGroupPoints K GLₙ i,
    ∀ x ∈ V, R (ofPlace K GLₙ i ⁅a,b⁆) x = x

private theorem translate_eq_iff (w : L₂) (f : C(A, ℂ))
    (hi : ∀ c ∈ Γ, ∀ x : A, f (c * x) = f x) (hw : w =ᵐ[μ] fun q => f q.out) (g : A) :
    R g w = w ↔ ∀ x, f (x * g) = f x := by
  have ht : (R g w : X → ℂ) =ᵐ[μ] fun q => f (q.out * g) :=
    canonicalL2RightAction_ae_eq hG hi g hw
  constructor
  · intro h
    rw [h] at ht
    have he : (fun x => f (x * g)) = f := eq_of_ae_eq_out hG
      (f.continuous.comp (continuous_id.mul continuous_const)) f.continuous
      (fun c hc x => by rw [mul_assoc, hi c hc]) hi (ht.symm.trans hw)
    exact fun x => congrFun he x
  · intro h
    apply Lp.ext
    refine ht.trans (Filter.EventuallyEq.trans ?_ hw.symm)
    exact .of_forall fun q => h q.out

/-- Triviality of local commutators outside a finite set forces the full adelic action
on a closed invariant subspace to annihilate every commutator. -/
theorem KPLocalCommutatorsTrivial.global {V : Submodule ℂ L₂}
    (h : KPLocalCommutatorsTrivial K n hG V) (hc : IsClosed (V : Set L₂))
    (hi : ∀ g, ∀ v ∈ V, R g v ∈ V) (a b : A) (v : L₂) (hv : v ∈ V) :
    R ⁅a,b⁆ v = v := by
  obtain ⟨s, hs⟩ := h
  have he : IsClosed {z : L₂ | R ⁅a,b⁆ z = z} := isClosed_eq (R ⁅a,b⁆).continuous continuous_id
  apply closure_minimal (Set.Subset.refl _) he
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w, hw, hclose, f, hf, hwf⟩ := exists_canonicalL2ContinuousRepresentative_close
    hG V hc hi v hv (ε / 2) (half_pos hε)
  refine ⟨w, ?_, ?_⟩
  · apply (translate_eq_iff K n hG w f hf hwf _).mpr
    have ho : KPOutsideCommutatorInvariant K n s f := fun i his x y =>
      (translate_eq_iff K n hG w f hf hwf _).mp (hs i his x y w hw)
    refine ho.global f.continuous ?_ a b
    intro q
    apply hf
    exact (show AdelicGroupPoints.rationalSubgroup K GLₙ ≤ Γ from le_sup_right)
      (show rational K GLₙ q ∈ AdelicGroupPoints.rationalSubgroup K GLₙ from ⟨q, rfl⟩)
  · rw [dist_comm, dist_eq_norm]
    exact hclose.trans_lt (half_lt_self hε)

/-- The order of two right translations is immaterial on such a subspace. -/
theorem KPLocalCommutatorsTrivial.commute {V : Submodule ℂ L₂}
    (h : KPLocalCommutatorsTrivial K n hG V) (hc : IsClosed (V : Set L₂))
    (hi : ∀ g, ∀ v ∈ V, R g v ∈ V) (a b : A) (v : L₂) (hv : v ∈ V) :
    R a (R b v) = R b (R a v) := by
  have he := h.global K n hG hc hi a b _ (hi (b * a) v hv)
  have heq : R (a * b) v = R (b * a) v := by
    rw [show a * b = ⁅a,b⁆ * (b * a) by rw [commutatorElement_def]; group, map_mul]
    exact he
  rw [map_mul, map_mul] at heq
  exact heq

end Langlands.KazhdanPatterson

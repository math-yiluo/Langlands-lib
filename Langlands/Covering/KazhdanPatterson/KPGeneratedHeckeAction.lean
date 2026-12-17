import Langlands.Covering.KazhdanPatterson.KPContinuousHeckeAction
import Langlands.TraceFormula.IsotypicTrace.OccurrenceClosure

/-! # Passing smooth Hecke scalars to a Hilbert representation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Hecke

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The images of local intertwiners from `ρ` have dense linear span in `π`. -/
def IsKPGeneratedBy (π : Representation ℂ G H) (ρ : Representation ℂ G V) : Prop :=
  ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ J : ρ.IntertwiningMap π, ∀ x, J x ∈ Q) → Q = ⊤

variable {π : Representation ℂ G H} {ρ : Representation ℂ G V}

/-- One nonzero occurrence suffices when the local action and a commuting
family generate an irreducible group action. The source can be reducible. -/
theorem IsKPGeneratedBy.of_split {A : Type*} [Group A] (σ : A →* (H →L[ℂ] H))
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) →
      (∀ a, ∀ x ∈ Q, σ a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hsplit : ∀ a, ∃ (g : G) (T : H →ₗ[ℂ] H), (∀ h y, T (π h y) = π h (T y)) ∧
      ∀ y, σ a y = T (π g y))
    (J : ρ.IntertwiningMap π) (hJ : J ≠ 0) : IsKPGeneratedBy π ρ := by
  intro Q hc hQ
  let P : Submodule ℂ H := ⨅ a, Q.comap (σ a).toLinearMap
  have mem (x : H) : x ∈ P ↔ ∀ a, σ a x ∈ Q := Submodule.mem_iInf (fun a => Q.comap (σ a).toLinearMap)
  have cl : IsClosed (P : Set H) := by
    have eq : (P : Set H) = ⋂ a, (σ a) ⁻¹' (Q : Set H) :=
      Set.ext fun x => by
        rw [Set.mem_iInter]
        exact mem x
    rw [eq]
    exact isClosed_iInter fun a => hc.preimage (σ a).continuous
  have inv : ∀ a, ∀ x ∈ P, σ a x ∈ P := by
    intro a x hx
    apply (mem _).mpr
    intro b
    have hb := (mem x).mp hx (b * a)
    rw [map_mul] at hb
    exact hb
  have hr : ∀ x, J x ∈ P := by
    intro x
    apply (mem _).mpr
    intro a
    obtain ⟨g,T,hT,he⟩ := hsplit a
    let L : ρ.IntertwiningMap π := LinearMap.intertwiningMap_of_isIntertwiningMap ρ π
      (T.comp J.toLinearMap) fun h y => by
        change T (J (ρ h y)) = π h (T (J y))
        rw [J.isIntertwining, hT]
    rw [he, ← J.isIntertwining]
    exact hQ L (ρ g x)
  rcases hirr P cl inv with hp | hp
  · apply (hJ _).elim
    ext x
    exact (hp.le (hr x) : J x ∈ (⊥ : Submodule ℂ H))
  · apply top_unique
    intro x hx
    have hx' : x ∈ P := hp.ge hx
    simpa using (mem _).mp hx' 1

section Hecke

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [CompleteSpace H] {μ : Measure G} [μ.IsHaarMeasure]
  {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}

local notation "C" => HeckeAlgebra.Corner μ U hU
local notation "F" => HeckeAlgebra.Corner.toHeckeAlgebra μ U hU

/-- Scalar action on the smooth model determines the integral operator,
even when the model occurs with infinite multiplicity. -/
theorem IsKPGeneratedBy.operator (h : IsKPGeneratedBy π ρ)
    (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x,y⟫_ℂ) (hc : ∀ x, Continuous fun g => π g x)
    (hρ : IsSmooth ρ) (f : C) (z : ℂ)
    (hz : ∀ x : fixedVectors ρ U.toSubgroup, cornerAction μ ρ hρ U hU f x = z • x) :
    kpUnitaryCorner π hπ hc f = z • kpUnitaryCorner π hπ hc (1 : C) := by
  let D := kpUnitaryCorner π hπ hc f - z • kpUnitaryCorner π hπ hc (1 : C)
  suffices LinearMap.ker D.toLinearMap = ⊤ from sub_eq_zero.mp (ContinuousLinearMap.ext fun x =>
    show x ∈ LinearMap.ker D.toLinearMap from this.ge (Submodule.mem_top (x := x)))
  apply h _ D.isClosed_ker
  intro J x
  have he (a : C) : kpUnitaryCorner π hπ hc a (J x) = J (heckeAction μ ρ hρ (F a) x) :=
    (TraceFormula.IsotypicTrace.map_integratedAction
      (boundedAction π (norm_map_of_inner_map_map π hπ)) ρ μ hc hρ J.toLinearMap
      J.isIntertwining (HeckeAlgebra.toTestFunction μ (F a)) x).symm
  have hm : F f * F 1 = F f := by rw [← map_mul, mul_one]
  have hx : heckeAction μ ρ hρ (F 1) x ∈ fixedVectors ρ U.toSubgroup := by
    rw [HeckeAlgebra.Corner.toHeckeAlgebra_one]
    exact heckeAction_normalizedIndicator_mem μ ρ hρ U hU x
  have hf : heckeAction μ ρ hρ (F f) (heckeAction μ ρ hρ (F 1) x) =
      z • heckeAction μ ρ hρ (F 1) x := congrArg Subtype.val (hz ⟨_,hx⟩)
  change kpUnitaryCorner π hπ hc f (J x) - z • kpUnitaryCorner π hπ hc (1 : C) (J x) = 0
  rw [he, he, ← hm, map_mul, Module.End.mul_apply, hf, map_smul, sub_self]

theorem IsKPGeneratedBy.scalar (h : IsKPGeneratedBy π ρ)
    (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x,y⟫_ℂ) (hc : ∀ x, Continuous fun g => π g x)
    (hρ : IsSmooth ρ) (f : C) (z : ℂ)
    (hz : ∀ x : fixedVectors ρ U.toSubgroup, cornerAction μ ρ hρ U hU f x = z • x) :
    HasKPCornerScalar π f z := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change (cornerAction μ _ (isSmooth_smoothPart π) U hU f x).val.val = z • x.val.val
  rw [← kpUnitaryCorner_fixed π hπ hc, h.operator hπ hc hρ f z hz,
    smul_apply, kpUnitaryCorner_fixed, map_one]
  rfl

end Hecke
end Langlands.KazhdanPatterson

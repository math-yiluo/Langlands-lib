import Langlands.Representation.RealReductive.CayleyComponentCount
import Langlands.Representation.RealReductive.OrthogonalSumOrbitBound
import Langlands.Representation.RealReductive.ParabolicLeviReflectionProductCount

/-! # Comparing component sums by real classes of reflection products -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.connectedComponentNormal
universe u v w z i k l t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
local notation "M₀" => P.zeroLevi.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne P.zeroLeviSubgroup

variable {I : Type k} {ι : Type i}
  {t : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra}
  {w₀ : I → Module.End ℝ t} {hw : Pairwise (Commute on w₀)} {E : Setoid (Finset I)}
  {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup)}

/-- Limits on the connected zero Levi with common Cartan `t`. For each
parameter all its singular reflections are among the specified generators. -/
def IsReflectionLimitFamily (t : LieSubalgebra ℝ (M₀).lieAlgebra)
    (w₀ : I → Module.End ℝ t) (δ : ι → HilbertRepresentation.{v,w} H) : Prop :=
  ∀ a, ∃ (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)),
    (M₀).IsLimitOfDiscreteSeries t lam Δ (δ a) ∧
    ∀ β, (M₀).IsRoot t β → (M₀).rootPairing t lam β = 0 →
      ∃ c, (M₀).rootReflection t β = w₀ c

/-- Nontrivial singleton classes ensure fineness at the given parameters. -/
theorem isFineComponentLimit_of_reflection_classes
    (he : P.IsReflectionProductRealizationSetoid w₀ hw E)
    (hgen : ∀ c, ¬ E.r {c} ∅) (hf : P.IsReflectionLimitFamily t w₀ δ) :
    ∀ a, P.zeroLevi.IsFineComponentLimit (δ a) := by
  intro a
  obtain ⟨lam,Δ,hl,hβ⟩ := hf a
  refine ⟨t,lam,Δ,hl,fun β hr hz hreal => ?_⟩
  obtain ⟨c,hc⟩ := hβ β hr hz
  apply hgen c
  apply (he {c} ∅).mpr
  simp only [Finset.noncommProd_singleton,Finset.noncommProd_empty,mul_one,← hc]
  obtain ⟨g,hg⟩ := hreal
  exact ⟨g,fun X => by simpa only [R.ad_apply, P.zeroLevi_toUnits_apply] using hg X⟩

variable [Fintype ι] [Fintype I]

/-- The inner count can use either a lower bound on the total number of
terms, including multiplicities, or a family indexed by reflection products
in which conjugacy implies equality of real classes. -/
theorem card_reflection_classes_le_of_restrict
    {π : HilbertRepresentation.{v,z} P.zeroLeviSubgroup} (hu : π.IsUnitary)
    (hr : (π.restrict H).IsOrthogonalSumOf δ)
    {m : ℕ} {τ : Fin m → HilbertRepresentation.{v,t} P.zeroLeviSubgroup}
    (hs : π.IsOrthogonalSumOf τ) (E : Setoid (Finset I))
    (hsize : (Nat.card (Quotient E) - 1) * (H).index < Fintype.card ι ∨
      ∃ f : Finset I → ι, ∀ s r g, (δ (f s)).IsEquivalent ((δ (f r)).conjNormal g) → E.r s r) :
    Nat.card (Quotient E) ≤ m := by
  classical
  rcases hsize with hi | ⟨f,hf⟩
  · let : Finite (P.zeroLeviSubgroup ⧸ H) := (compactCartanIdentityComponent P.zeroLevi).2.2.1
    let := Fintype.ofFinite (P.zeroLeviSubgroup ⧸ H)
    have hc := hs.card_restrict_le_mul_index hu hr
    rw [Fintype.card_fin] at hc
    by_contra! hlt
    exact (not_le_of_gt hi) (hc.trans (Nat.mul_le_mul_right _ (by omega)))
  let := Fintype.ofFinite (Quotient E)
  have hsep : HilbertRepresentation.PairwiseNonconjugate (fun a : Quotient E => δ (f a.out)) := by
    intro a b hab g h
    apply hab
    exact a.out_eq.symm.trans ((Quotient.sound (hf _ _ g h)).trans b.out_eq)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    hs.card_le_of_pairwiseNonconjugate hu hr (fun a : Quotient E => f a.out) hsep

section Lift
variable (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
local notation "Q" => P.zeroLeviParabolic S hle
local notation "τ" => P.zeroLeviParabolicCoefficient S hle σ
local notation "ξ" => P.zeroLeviParabolicInnerParameter S hle ν
local notation "n" => Nat.card (Quotient E)

set_option maxHeartbeats 1800000 in
/-- Compare a component sum in the intermediate zero Levi with the ambient
commutant. The number of real reflection classes is the exact length. -/
theorem hasFineInductionSum_of_reflection_classes (hI : R.IsInnerType)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    (he : P.IsReflectionProductRealizationSetoid w₀ hw E) (hgen : ∀ c, ¬ E.r {c} ∅)
    (hr : (((Q).normalizedInduction τ ξ).restrict H).IsOrthogonalSumOf δ)
    (hf : P.IsReflectionLimitFamily t w₀ δ)
    (hsize : (n - 1) * (H).index < Fintype.card ι ∨
      ∃ f : Finset I → ι, ∀ s r g, (δ (f s)).IsEquivalent ((δ (f r)).conjNormal g) → E.r s r)
    (hcount : Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ n) :
    Module.finrank ℂ (S.normalizedInduction σ ν).commutant = n ∧ S.HasFineInductionSum σ ν n := by
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hi' : (τ).IsIrreducible := by
    refine ⟨hi.1,fun W hc hv => hi.2 W hc ?_⟩
    intro g x hx
    obtain ⟨a,rfl⟩ := (P.zeroLeviParabolicCoefficientEquiv S hle).surjective g
    exact hv a x hx
  have hu' : (τ).IsUnitary := fun g => hu (P.zeroLeviParabolicCoefficientEquiv S hle g)
  have hξ : ∀ X, ((ξ) X).re = 0 := fun X => hν (Submodule.inclusion inf_le_left X)
  obtain ⟨m,hm⟩ := (Q).exists_fineInductionSum_of_componentLimits τ ξ hJ hi' hu' hξ hr
    (P.isFineComponentLimit_of_reflection_classes he hgen hf)
  have hn : n ≤ m := by
    obtain ⟨_,_,_,hπ,hs,_⟩ := hm
    exact P.card_reflection_classes_le_of_restrict hπ hr hs E hsize
  have hfull := P.hasFineInductionSum_of_zeroLeviParabolic S hle σ ν hI hi hu hν hclosed hm
    (.inr (hcount.trans hn))
  have hm' := HasFineInductionSum.le_finrank_commutant S σ ν hfull
  exact ⟨le_antisymm hcount (hn.trans hm'),(le_antisymm (hm'.trans hcount) hn) ▸ hfull⟩

/-- On full real points both counts may be supplied by the two restricted
sums. The ambient terms need only cover a bounded number of block entries. -/
theorem hasCayleyDecomposition_of_component_comparison (hR : R.IsConnectedRealPoints)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    (he : P.IsReflectionProductRealizationSetoid w₀ hw E) (hgen : ∀ c, ¬ E.r {c} ∅)
    (hr : (((Q).normalizedInduction τ ξ).restrict H).IsOrthogonalSumOf δ)
    (hf : P.IsReflectionLimitFamily t w₀ δ)
    (hsize : (n - 1) * (H).index < Fintype.card ι ∨
      ∃ f : Finset I → ι, ∀ s r g, (δ (f s)).IsEquivalent ((δ (f r)).conjNormal g) → E.r s r)
    {κ : Type l} [Fintype κ] {γ : κ → HilbertRepresentation.{v,z} (Subgroup.connectedComponentOfOne G)}
    (ha : ((S.normalizedInduction σ ν).restrict (Subgroup.connectedComponentOfOne G)).IsOrthogonalSumOf γ)
    {s : Finset (κ × κ)} (hc : HilbertRepresentation.CoversConjugateBlocks γ s) (hb : s.card ≤ n) :
    S.HasCayleyDecomposition σ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hπ := S.isUnitary_normalizedInduction σ ν hI hu hν
  have hcount := (ha.commutant_le_of_conjugate_blocks hπ hc).trans hb
  exact (S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    ⟨n,(P.hasFineInductionSum_of_reflection_classes S hle σ ν hI hi hu hν hclosed he hgen
      hr hf hsize hcount).2⟩

end Lift
end Langlands.RealReductive.ParabolicPair

import Langlands.Stabilization.Geometric.DescentRestriction
import Langlands.Stabilization.Ordinary.TestRestrictions

/-! # Two-place cuspidality and reduction to one Levi orbit -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily Langlands.GroupScheme MulAction
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s t j k

namespace Langlands.Stabilization.Geometric

/-- Local constant terms and the local Levi class attached to each global Levi. -/
structure CuspidalFamily (ι Λ : Type*) where
  H : ι → Type t
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module ℂ (H i)]
  localLevi : ι → Type j
  contains : ∀ i, localLevi i → Prop
  atPlace : ∀ i, Λ → localLevi i
  A : ∀ i, localLevi i → Type k
  [addA : ∀ i l, AddCommGroup (A i l)]
  [modA : ∀ i l, Module ℂ (A i l)]
  constantTerm : ∀ i l, H i →ₗ[ℂ] A i l

attribute [instance] CuspidalFamily.add CuspidalFamily.mod CuspidalFamily.addA CuspidalFamily.modA

variable {ι Λ : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CuspidalFamily

variable (C : CuspidalFamily ι Λ) (g : ∀ i, C.H i)

def spaces (i : ι) : Submodule ℂ (C.H i) := cuspidal (C.constantTerm i) (C.contains i)

/-- Ordinary orbital evaluation, or transfer followed by stable evaluation,
factors through the local constant term. -/
def Factors (L : Λ) (D : PlaceFactors ι) : Prop :=
  ∀ i, ∃ e : C.A i (C.atPlace i L) →ₗ[ℂ] ℂ,
    D.ordinary i = e (C.constantTerm i (C.atPlace i L) (g i))

theorem term_zero_of_cuspidal (h : AtTwo C.spaces g) (L : Λ) (D : PlaceFactors ι)
    (hf : C.Factors g L D) (hn : ∀ i, ¬ C.contains i (C.atPlace i L)) (v : ι) :
    D.term v = 0 := by
  have hz (i : ι) (hi : g i ∈ C.spaces i) : D.ordinary i = 0 := by
    obtain ⟨e, he⟩ := hf i
    rw [he, mem_cuspidal.mp hi _ (hn i), map_zero]
  obtain ⟨i, j, hij, hi, hj⟩ := h
  by_cases he : i = v
  · subst v
    exact D.term_zero_of_other hij.symm (hz j hj)
  exact D.term_zero_of_other he (hz i hi)

end CuspidalFamily

/-- Dimension of the relative Levi space in the Euclidean model. -/
def relativeRank (R : Finset E) (a : Submodule ℝ E) : ℕ :=
  Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)

variable {W : Type*} [Group W] [MulAction W Λ] (M : Λ) (R : Finset E)
  (a : Λ → Submodule ℝ E) (C : CuspidalFamily ι Λ)

/-- Orbit and localization conditions relating the two containment tests. -/
structure LeviPositions (W : Type*) [Group W] [MulAction W Λ] : Prop where
  injective : Function.Injective a
  dimension : ∀ N ∈ orbit W M, Module.finrank ℝ (a N) = Module.finrank ℝ (a M)
  reflect : ∀ L i, C.contains i (C.atPlace i L) → ∃ N ∈ orbit W M, a L ≤ a N

variable {M a C R}

omit [Fintype ι] in
theorem LeviPositions.lower (pos : LeviPositions M a C W)
    (ha : ∀ L, IsLeviSpace R (a L)) {L : Λ} (ho : L ∉ orbit W M)
    {i : ι} (hi : C.contains i (C.atPlace i L)) : relativeRank R (a L) < relativeRank R (a M) := by
  obtain ⟨N, hn, hle⟩ := pos.reflect L i hi
  have hne : a L ≠ a N := fun he => ho ((pos.injective he).symm ▸ hn)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  rw [pos.dimension N hn] at hlt
  have hz := Submodule.finrank_mono (centralSpace_le_of_isLeviSpace (ha L))
  unfold relativeRank
  omega

/-- At lower rank, an auxiliary weighted value or the invariant difference
vanishes everywhere. In the principal case it vanishes on the unstable factor. -/
def PlaceFactors.LowerComparison (D : PlaceFactors ι) (u : ι) (principal : Prop) : Prop :=
  (principal → D.ordinary u = 0) ∧ ∀ v, (principal → v = u) → D.weighted v = 0

theorem LeviPositions.off (pos : LeviPositions M a C W)
    (ha : ∀ L, IsLeviSpace R (a L)) (g : ∀ i, C.H i) (h : AtTwo C.spaces g)
    {L : Λ} (ho : L ∉ orbit W M) {u : ι} {principal : Prop} (D : PlaceFactors ι)
    (hf : C.Factors g L D)
    (hl : relativeRank R (a L) < relativeRank R (a M) → D.LowerComparison u principal)
    (v : ι) : D.term v = 0 := by
  by_cases hn : ∀ i, ¬ C.contains i (C.atPlace i L)
  · exact C.term_zero_of_cuspidal g h L D hf hn v
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  obtain ⟨hu, hw⟩ := hl (pos.lower ha ho hi)
  by_cases active : principal → v = u
  · exact D.term_zero_of_weighted (hw v active)
  push Not at active
  exact D.term_zero_of_other active.2.symm (hu active.1)

namespace ParabolicTerms

open PlaceFactors

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
    {W : Type s} [Group W] [Fintype W] [MulAction W P.Levi] (M : P.Levi)
    (orders : P.OrbitOrders M W) (m : (P.term M).M.Index)
    (o : V) (R : Finset E) (a : P.Levi → Submodule ℝ E)
    (hR : IsRootSet R) (ha : ∀ L, IsLeviSpace R (a L)) (hp : ∀ L, a L ≠ centralSpace R)
    (C : CuspidalFamily V P.Levi) (g : ∀ v, C.H v) (h : AtTwo C.spaces g)
    (p : MultilinearMap ℂ C.H TV.space) (pos : LeviPositions M a C W)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (surj : ∀ v : V, v.val.isRight → Function.Surjective
      (projectRelative (algebraBaseMap F (AtPlace F v.val)) ((P.term M).embedding.map m)))

/-- Contribution of a fixed Levi with the auxiliary order and coefficient attached. -/
def auxiliarySum (L : P.Levi)
    (D : ∀ e : (P.term L).Endo, ↥((P.term L).endo e).basis.Δ → PlaceFactors V)
    (s : (P.term L).Endo → Finset V) : ℂ :=
  ∑ e, (((P.term L).endo e).iota : ℂ) * contribution (P.stableCoefficient L e) (D e) (s e)

include orders hR ha hp h pos surj in
/-- Reduction of the invariant difference to the distinguished places of `M`. -/
theorem sub_par_reduction (hf : P.FiniteAt (p g))
    (hc : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
    (D : ∀ L, (P.term L).basis.Γ → PlaceFactors V)
    (hs : ∀ L γ, (D L γ).DifferenceInput o R (a L) ((P.term L).weighted γ (p g))
      ((P.term L).endoscopicWeighted γ (p g)))
    (hd : ∀ L, PlaceFactors.Finite (P.term L).coefficients.a (D L))
    (horb : ∀ L ∈ orbit W M, contribution (P.term L).coefficients.a (D L) Finset.univ =
      contribution (P.term M).coefficients.a (D M) Finset.univ)
    (hfac : ∀ L γ, C.Factors g L (D L γ))
    (hl : ∀ L, relativeRank R (a L) < relativeRank R (a M) →
      ∀ γ, (D L γ).LowerComparison o False)
    (hv : ∀ γ, LocalComparison ((P.term M).embedding.map m) B (D M γ) o False) :
    P.endoscopicPar (p g) - P.invariantPar (p g) = (orders.relativeOrder : ℂ)⁻¹ *
      contribution (P.term M).coefficients.a (D M) (distinguished V ((P.term M).embedding.map m)) := by
  rw [P.sub_par_split (p g) o R a hR ha hp hf hc D hs hd,
    P.orbit_weight M orders (fun L => contribution (P.term L).coefficients.a (D L) Finset.univ) horb]
  · exact congrArg ((orders.relativeOrder : ℂ)⁻¹ * ·) (contribution_restrict _ _ _
      fun v hn γ => (hv γ).omitted surj v hn)
  intro L ho
  refine Finset.sum_eq_zero fun v _ => ?_
  have hz : ∀ γ, (D L γ).term v = 0 := fun γ =>
    pos.off ha g h ho _ (hfac L γ) (fun hr => hl L hr γ) v
  simp [hz]

include orders hR ha hp h pos surj in
/-- Reduction for the stable parabolic form, retaining all auxiliary groups. -/
theorem stablePar_reduction (u : V) (principal : ∀ L, (P.term L).Endo → Prop)
    (D : ∀ L (e : (P.term L).Endo), ↥((P.term L).endo e).basis.Δ → PlaceFactors V)
    (hs : ∀ L e δ, (D L e δ).StableInput o R (a L) u (principal L e)
      (((P.term L).endo e).stableWeighted δ (p g)))
    (hd : ∀ L e, PlaceFactors.Finite (P.stableCoefficient L e) (D L e))
    (horb : ∀ L ∈ orbit W M, P.auxiliarySum L (D L) (fun _ => Finset.univ) =
      P.auxiliarySum M (D M) (fun _ => Finset.univ))
    (hfac : ∀ L e δ, C.Factors g L (D L e δ))
    (hl : ∀ L, relativeRank R (a L) < relativeRank R (a M) →
      ∀ e δ, (D L e δ).LowerComparison u (principal L e))
    (hv : ∀ e δ, LocalComparison ((P.term M).embedding.map m) B (D M e δ) u (principal M e)) :
    P.stablePar (p g) = (orders.relativeOrder : ℂ)⁻¹ *
      P.auxiliarySum M (D M) (fun _ => distinguished V ((P.term M).embedding.map m)) := by
  rw [P.stablePar_split (p g) o R a hR ha hp u principal D hs hd]
  change ∑ L, P.weylRatio L * P.auxiliarySum L (D L) (fun _ => Finset.univ) = _
  rw [P.orbit_weight M orders (fun L => P.auxiliarySum L (D L) (fun _ => Finset.univ)) horb]
  · refine congrArg ((orders.relativeOrder : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => ?_)
    exact congrArg ((((P.term M).endo e).iota : ℂ) * ·) (contribution_restrict _ _ _
      fun v hn δ => (hv e δ).omitted surj v hn)
  intro L ho
  refine Finset.sum_eq_zero fun e _ => ?_
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
  have hz : ∀ δ, (D L e δ).term v = 0 := fun δ =>
    pos.off ha g h ho _ (hfac L e δ) (fun hr => hl L hr e δ) v
  simp [hz]

end ParabolicTerms
end Langlands.Stabilization.Geometric

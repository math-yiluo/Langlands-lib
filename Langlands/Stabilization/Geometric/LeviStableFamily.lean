import Langlands.Stabilization.Geometric.LeviFamilyRows
import Langlands.Stabilization.Geometric.EllipticPlaces

/-! # Principal and auxiliary terms in the local Levi family expansion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {L : V → Type*}

namespace LeviFamily

variable {M G : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  (A : LeviFamily m L)

/-- At the principal datum divide by the kernel order. The auxiliary
residual compares two sums with the same ordinary coefficient. -/
def stableWeight (p : Prop) (d : (∀ i, L i) → ℂ) (k : (∀ i, L i) → ℕ)
    (l : ∀ i, L i) : ℂ :=
  d l * (if p then (k l : ℂ)⁻¹ else 1)

variable (p : Prop) (d : (∀ i, L i) → ℂ) (k : (∀ i, L i) → ℕ)
  (W R : ∀ i, L i → ℂ)

theorem stableWeight_supported (hd : A.Supported d) :
    A.Supported (stableWeight p d k) :=
  A.supported_mul hd (fun l => if p then (k l : ℂ)⁻¹ else 1)

/-- For the principal datum `W` is the stable table. Otherwise `W` is
the transferred invariant table and `R` is the table of the expansion of
the proper endoscopic sum. -/
def stableLocal : V → ℂ :=
  fun i => if p then W i (A.full i) else W i (A.full i) - R i (A.full i)

def stableFactors : PlaceFactors V :=
  A.factors (stableWeight p d k) (A.stableLocal p W R) (fun i => W i (A.base i))

variable [∀ i, Fintype (L i)]

/-- All-place expression for the stable weighted form or its auxiliary
residual, before any use of the unstable factor. -/
def stableValue : ℂ :=
  if p then expansion (stableWeight p d k) W else expansion d W - expansion d R

theorem stable_split (hd : A.Supported d) (u : V)
    (principal : p → ∀ l, l ≠ A.full u → W u l = 0)
    (auxiliary : ¬p → ∀ i l, l ≠ A.full i → W i l = R i l) :
    stableValue p d k W R = ∑ i, (A.stableFactors p d k W R).term i := by
  by_cases hp : p
  · rw [stableValue, ite_eq_left hp, A.stable (A.stableWeight_supported p d k hd) W u
      (principal hp)]
    have he : A.stableLocal p W R = fun i => W i (A.full i) :=
      funext fun _ => ite_eq_left hp
    simp only [stableFactors, he]
  · have hw : stableWeight p d k = d := by
      funext l
      simp [stableWeight, hp]
    have hb : (fun i => W i (A.base i)) = fun i => R i (A.base i) :=
      funext fun i => auxiliary hp i _ (A.ne i).symm
    rw [stableValue, ite_eq_right hp, A.difference hd R W (auxiliary hp)]
    have he : A.stableLocal p W R = fun i => W i (A.full i) - R i (A.full i) :=
      funext fun _ => ite_eq_right hp
    simp only [stableFactors, he, hw, hb]

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] (K : V → EndoscopicHeights B)

omit [∀ i, Fintype (L i)] in
theorem stable_omitted (hd : A.Supported d) (u : V)
    (principal : p → W u (A.base u) = 0)
    (arch : ∀ i : V, ¬i.val.isRight → (p → i = u) → A.stableLocal p W R i = 0)
    (desc : ∀ i ∈ distinguished V m, ∃ s b,
      (K i).Descent s b (A.stableLocal p W R i))
    (i : V) (hi : i ∉ ellipticPlaces m K) :
    (A.stableFactors p d k W R).term i = 0 := by
  by_cases he : i ∈ distinguished V m
  · obtain ⟨s, b, h⟩ := desc i he
    have hz := h.vanish fun e => hi (Finset.mem_filter.mpr ⟨he, e⟩)
    exact PlaceFactors.term_zero_of_weighted _ (mul_eq_zero_of_right _ hz)
  refine A.omitted (A.stableWeight_supported p d k hd) ?_ i he
  intro j hj
  by_cases e : p → j = u
  · exact Or.inl (arch j hj e)
  push Not at e
  exact Or.inr ⟨u, e.2.symm, principal e.1⟩

end LeviFamily

namespace LeviTerm

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  {T : GeometricTests ζ V} (M : LeviTerm.{u,v,w,r} T) {I K : V → Type*}
  (P : M.basis.AmbientProducts I K) [∀ i, Fintype (L i)]

/-- Compute the supplementary residual of an auxiliary datum from the
ordinary expansion, the local transfer rows and the expansion of the
proper sum. The invariant expansion is used only on one transfer support. -/
theorem auxiliary_residual (hq : G.toMultipleGroup.IsQuasiSplit)
    (f : T.space) (δ : M.basis.ΔE) (d : (∀ i, L i) → ℂ) (k : (∀ i, L i) → ℕ)
    (z : ∀ i, L i → I i → ℂ) (W R : ∀ i, L i → ℂ)
    (hi : ∀ γ ∈ (M.basis.transfer δ).support, M.weighted γ f = P.familyValues d z γ)
    (ht : ∀ l, d l ≠ 0 → ∀ i, W i (l i) =
      Finsupp.linearCombination ℂ (z i (l i)) (P.row i (P.locE δ i)))
    {B : Type*} [Fintype B] (ι : B → ℂ) (S : B → ℂ)
    (proper : ∑ b, ι b * S b = LeviFamily.expansion d R)
    (value : ℂ) (hs : (∑ b, ι b * S b) + value = M.supplementary hq δ f) :
    value = LeviFamily.stableValue False d k W R := by
  have h : M.supplementary hq δ f = LeviFamily.expansion d W := by
    rw [M.supplementary_apply, ← P.match_row d z δ W ht,
      DistributionBasis.weightedTransfer_apply]
    exact Finset.sum_congr rfl fun γ hγ => congrArg (_ * ·) (hi γ hγ)
  rw [proper, h, add_comm] at hs
  rw [LeviFamily.stableValue, ite_eq_right (not_false : ¬False)]
  exact eq_sub_of_add_eq hs

end LeviTerm
end Langlands.Stabilization.Geometric

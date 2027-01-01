import Langlands.Stabilization.Geometric.Descent.AdelicParameterWeight

/-! # The fibres of stable unipotent sources over rational parameter terms -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent.UnipotentSource

open Parameter

variable {F : Type} [Field F] [NumberField F] {C : Component F} {x : C.points}
    {J : Type t} (T : J → RationalTerm.{s} C x)
    {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved} {A : CoefficientCase.{0,0,0,0} F}

/-- Stable unipotent labels common to all rational classes over an anchor. -/
structure Labels (S : Finset (Place F)) where
  stable : ∀ j, (T j).U → StableLeviLabel.{0,0,0,0} F S
  unipotent : ∀ j u, (stable j u).δ.val ∈ (stable j u).B.D.Δunip
  value : ∀ j u, (T j).coeff u = (stable j u).coeff

/-- Index the full source set before taking support. Only the indices in
nonempty parameter fibres need a comparison of dual data and paired tests. -/
structure Correspondence (L : Labels T A.V) (hA : A ∈ W.cases) where
  coordinates : WeightCoordinates (A := A.setting) A.C.proper
  target : Index A → Option (Σ j, (T j).U)
  cover : ∀ j u, ∃ i, target i = some ⟨j,u⟩
  dual : ∀ i j u, target i = some ⟨j,u⟩ → WeightMatch coordinates (T j) i
  related : ∀ i j u, target i = some ⟨j,u⟩ →
    StableLeviLabel.Related W (label hA i) (L.stable j u)

variable {T} {L : Labels T A.V} {hA : A ∈ W.cases}

namespace Correspondence

variable (M : Correspondence T L hA) (hc : A.C.EllipticComparison)

abbrev Fibre (j : J) (u : (T j).U) := {i // M.target i = some ⟨j,u⟩}

def rows (hc : A.C.EllipticComparison) (j : J) (u : (T j).U) : Finset A.C.UnipotentRow :=
  Finset.univ.filter fun a => M.target (index hA hc a) = some ⟨j,u⟩

theorem coeff_eq (i : Index A) (j : J) (u : (T j).U) (hi : M.target i = some ⟨j,u⟩) :
    (label hA i).coeff = (T j).coeff u :=
  (StableLeviLabel.Related.coeff_eq W coefficientRecursion (M.related i j u hi)).trans
    (L.value j u).symm

theorem row_coeff (a : A.C.UnipotentRow) (j : J) (u : (T j).U)
    (ha : M.target (index hA hc a) = some ⟨j,u⟩) :
    A.C.unipotentCoeff a = (T j).weight * (T j).coeff u := by
  rw [unipotentCoeff hA hc, weight_eq _ _ _ (M.dual _ j u ha), M.coeff_eq _ _ _ ha]

theorem row_mem_iff (j : J) (u : (T j).U) (i : M.Fibre j u) :
    i.val ∈ Set.range (index hA hc) ↔ (T j).coeff u ≠ 0 := by
  rw [range_index, Function.mem_support, M.coeff_eq _ _ _ i.property]

theorem rows_eq_empty (j : J) (u : (T j).U) (hu : (T j).coeff u = 0) :
    M.rows hc j u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact ((M.row_mem_iff hc j u ⟨_, (Finset.mem_filter.mp ha).2⟩).mp ⟨a,rfl⟩) hu

/-- A nonzero stable coefficient retains every source over this term,
even if some other source has the same image in the extended basis. -/
def rowsEquiv (j : J) (u : (T j).U) (hu : (T j).coeff u ≠ 0) :
    ↥(M.rows hc j u) ≃ M.Fibre j u := by
  let f : ↥(M.rows hc j u) → M.Fibre j u := fun a =>
    ⟨index hA hc a.val, (Finset.mem_filter.mp a.property).2⟩
  refine Equiv.ofBijective f ⟨fun a b he => Subtype.ext (index_injective hA hc
    (congrArg Subtype.val he)), ?_⟩
  intro i
  obtain ⟨a,ha⟩ := (M.row_mem_iff hc j u i).mpr hu
  exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha]; exact i.property⟩⟩,
    Subtype.ext ha⟩

theorem rows_card (j : J) (u : (T j).U) (hu : (T j).coeff u ≠ 0) :
    (M.rows hc j u).card = Nat.card (M.Fibre j u) := by
  rw [← Nat.card_congr (M.rowsEquiv hc j u hu), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Reciprocal of the multiplicity of a source's target. -/
def scale (i : Index A) : ℂ :=
  (Nat.card {k // M.target k = M.target i} : ℂ)⁻¹

theorem scale_eq (i : Index A) (j : J) (u : (T j).U) (hi : M.target i = some ⟨j,u⟩) :
    M.scale i = (Nat.card (M.Fibre j u) : ℂ)⁻¹ := by
  rw [scale, hi]

theorem normalized (j : J) (u : (T j).U) :
    (∑ a ∈ M.rows hc j u, A.C.unipotentCoeff a * M.scale (index hA hc a)) =
      (T j).weight * (T j).coeff u := by
  by_cases hu : (T j).coeff u = 0
  · rw [M.rows_eq_empty hc j u hu, Finset.sum_empty, hu, mul_zero]
  have hn : (Nat.card (M.Fibre j u) : ℂ) ≠ 0 := by
    obtain ⟨i,hi⟩ := M.cover j u
    rw [← M.rows_card hc j u hu]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨_, ((M.rowsEquiv hc j u hu).symm ⟨i,hi⟩).property⟩).ne'
  calc
    _ = ∑ _a ∈ M.rows hc j u,
        (T j).weight * (T j).coeff u * (Nat.card (M.Fibre j u) : ℂ)⁻¹ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hi := (Finset.mem_filter.mp ha).2
      rw [M.row_coeff hc a j u hi, M.scale_eq _ j u hi]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, M.rows_card hc j u hu, mul_comm, mul_assoc,
        inv_mul_cancel₀ hn, mul_one]

variable (z : AdelicallyConjugateClasses (F := F) (G := C.G) x) (f : A.D.ΔE → ℂ)

/-- Transfer identities on the indices themselves. Unmatched sources have
zero transfer. Matched ones share the parameter factor with equal weights. -/
structure Transfer : Prop where
  outside : ∀ i, M.target i = none → f (image i) = 0
  inside : ∀ i j u, M.target i = some ⟨j,u⟩ →
    f (image i) = (Nat.card (M.Fibre j u) : ℂ)⁻¹ * (T j).factor z u

/-- Reindex the measured finite rows using the full source correspondence. -/
def assignment (h : M.Transfer z f) :
    RationalTerm.Assignment T z A.C.unipotentCoeff (fun a => f (A.C.unipotentLabel a)) where
  target a := M.target (index hA hc a)
  scale a := M.scale (index hA hc a)
  outside a ha := by rw [← image_index hA hc a, h.outside _ ha, mul_zero]
  coefficient := M.normalized hc
  factors a j u ha _ := by rw [← image_index hA hc a, M.scale_eq _ j u ha, h.inside _ j u ha]

end Correspondence
end Langlands.Stabilization.Geometric.Descent.UnipotentSource

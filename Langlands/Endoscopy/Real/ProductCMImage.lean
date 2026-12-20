import Langlands.Endoscopy.Real.ProductCMTransfer

/-! # The finite standard image of the assembled local classes -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Parameter Parameter.GlobalGL
open NumberField (IsTotallyReal)

universe u v w
variable {s : Shape}

section Standard

variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]

/-- Choose representatives of the summands, all with trivial Arthur factor.
In an enumeration of the row coordinates their direct sum must agree with
one standard image for the entire local source. -/
def Presents (s : Shape) (S : FormalSum (LocalLabel k W)) {m n : ℕ}
    (α : LRep k W m) (β : LRep k W n) (ξ : LSource k W →* ℂˣ) : Prop :=
  ∃ (ρ : ∀ i : s.I, LRep k W (s.rank i)) (r : Fin (m+n) ≃ CM.RowIndex s),
    S = assemble (s := s) (C := LocalLabel k W) (fun i => lClassOf (ρ i)) ∧
    ∀ t : LSource k W,
      (standardMap m n ξ ((α.val t, β.val t), t)).1.val =
      (Matrix.blockDiagonal' (fun i => ((ρ i).val t).val)).submatrix r r

/-- Standard representation test for the two-factor product. The prescribed
character governs the determinant in even dimension and the embedding in
odd dimension. -/
def StandardImage (s : Shape) (η : LSource k W →* ℂˣ)
    (S : FormalSum (LocalLabel k W)) : Prop :=
  ∃ α : LRep k W (2 * (s.NS / 2)), ForOddSO (s.NS / 2) α.val ∧
    ((Even s.NO ∧ ∃ β : LRep k W (2 * (s.NO / 2)),
      ForEvenO (s.NO / 2) η β.val ∧ Presents s S α β 1) ∨
     (Odd s.NO ∧ ∃ β : LRep k W (2 * (s.NO / 2) + 1),
      ForSp (s.NO / 2) β.val ∧ Presents s S α β η))

end Standard

variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K}

/-- Finite standard test, with the discriminant compared locally in the
case of an even-dimensional orthogonal block. -/
def FiniteStandardImage (s : Shape) (e : RecAt v) (δ : Kˣ) (η : Quasi v)
    (S : FormalSum (LocalLabel .nonarchimedean (WeilAt v))) : Prop :=
  η ^ 2 = 1 ∧ (Even s.NO → η = (quadraticCharacter δ).finiteComponent v) ∧
    StandardImage s (CM.onSource e η) S

namespace CM
namespace Family

variable (F : Family K (Negative s))
  {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
  (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ) (e : RecAt v)

theorem standardImage : StandardImage s (onSource e (F.productDet.finiteComponent v))
    (assemble (F.finiteRows P a e)) := by
  let r := enumerateS s
  refine ⟨diagonalRep e (F.sChar P a ∘ r), F.forOddSO P a e r, ?_⟩
  rcases Nat.even_or_odd s.NO with h|h
  · let q := enumerateEven h
    refine .inl ⟨h, diagonalRep e (F.oChar P a ∘ q), F.forEvenO P a e q,
      fun i => diagonalRep e (F.coordinates P a i), rowOrder r q, rfl, ?_⟩
    exact F.transfer P a e r q 1 (F.oChar P a) (fun j => by
      apply ContinuousMonoidHom.ext
      intro x
      exact one_mul (F.oChar P a j x))
  · let q := enumerateOdd h
    exact .inr ⟨h, diagonalRep e (F.spChar P a ∘ q), F.forSp P a e q,
      fun i => diagonalRep e (F.coordinates P a i), rowOrder r q, rfl,
      F.transfer P a e r q _ _ (F.embed_spChar P a)⟩

theorem finiteStandardImage [IsTotallyReal K] :
    FiniteStandardImage s e F.discriminant (F.productDet.finiteComponent v)
      (assemble (F.finiteRows P a e)) := by
  refine ⟨?_, fun _ => by rw [F.productDet_eq_character], F.standardImage P a e⟩
  apply ContinuousMonoidHom.ext
  intro x
  rw [sq, ContinuousMonoidHom.mul_apply, F.eta_sq]
  rfl

end Family

variable [IsTotallyReal K] {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
    {T : CentralTests s K} {H : Setting.{u,v} s K} {n : ℕ}
    {F : Family K (Negative s)} {A : Preparation F P u₀ T n}

theorem Realization.standardAtFinite (R : Realization A H) (v : FinitePlace K) :
    FiniteStandardImage s (H.recMap v) F.discriminant (F.productDet.finiteComponent v)
      ((R.lift F.discriminant F.chart).atFinite v) := by
  rw [R.atFinite]
  exact F.finiteStandardImage (A.pair v) (R.satake v) (H.recMap v)

end CM

/-- Comparison needed from the chosen interpretation of the finite image. -/
def Setting.AcceptsStandard (H : Setting.{u,v} s K) : Prop :=
  ∀ (v : FinitePlace K) (δ : Kˣ) (η : Quasi v) (S : FormalSum (LocalLabel .nonarchimedean (WeilAt v))),
    FiniteStandardImage s (H.recMap v) δ η S → H.finiteImage v δ η S

namespace CM

variable [IsTotallyReal K] {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
    {T : CentralTests s K} {H : Setting.{u,v} s K} {n : ℕ}
    {F : Family K (Negative s)} {A : Preparation F P u₀ T n}

theorem Realization.compatible_iff (R : Realization A H) (h : H.AcceptsStandard) :
    R.Compatible F.discriminant ↔ H.realizesTests u₀ T R.row ∧
      H.productImage F.discriminant F.productDet (assemble R.row) := by
  refine ⟨fun a => ⟨a.tests, a.product⟩, fun a => ⟨a.1, a.2, ?_⟩⟩
  intro v
  exact h v _ _ _ (F.finiteStandardImage (A.pair v) (R.satake v) (H.recMap v))

theorem Family.single_of_standard (F : Family K (Negative s)) (hf : H.AcceptsStandard)
    (hs : ∀ i : Orthogonal s, T.Signs i.2)
    (h : 1 < Module.finrank ℚ K → ∃ B : ℕ, ∀ n ≥ B, Admissible P u₀ T n →
      ∀ A : Preparation F P u₀ T n, ∃ R : Realization A H,
      H.realizesTests u₀ T R.row ∧ H.productImage F.discriminant F.productDet (assemble R.row)) :
    SingleFieldStatement P u₀ H T := by
  apply F.single_of_realization hs
  intro hd
  obtain ⟨B,hB⟩ := h hd
  refine ⟨B, fun n hn ha A => ?_⟩
  obtain ⟨R,hR⟩ := hB n hn ha A
  exact ⟨R, (R.compatible_iff hf).mpr hR⟩

end CM
end Langlands.Endoscopy.Real.ProductGlobalization

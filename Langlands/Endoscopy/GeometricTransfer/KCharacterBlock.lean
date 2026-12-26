import Langlands.Endoscopy.GeometricTransfer.KRowShifts

/-! # Square inversion blocks from character shifts of real matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.OrbitRows
open Langlands.GroupScheme SimultaneousTransfer KFrame KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

private theorem dual_equiv (A : Type*) [CommGroup A] [Finite A] : Nonempty (A ≃ (A →* ℂˣ)) := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  exact ⟨e.symm.toEquiv⟩

private theorem translated {A : Type*} [CommGroup A] [Finite A] {I T : Type}
    (x : I ≃ A) (χ : T ≃ (A →* ℂˣ)) (d : T → I → ℂ) (b : I → ℂ)
    (ratio : ∀ j i k, (d j i)⁻¹ * d j k = (χ j (x k / x i) : ℂ) * ((b i)⁻¹ * b k))
    (i k : I) (hik : i ≠ k) :
    ∃ (σ : Equiv.Perm T) (c : ℂ), c ≠ 1 ∧ ∀ j,
      (d (σ j) i)⁻¹ * d (σ j) k = c * ((d j i)⁻¹ * d j k) := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h : x k / x i ≠ 1 := div_ne_one.mpr (x.injective.ne hik.symm)
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ h
  let σ := (χ.trans (Equiv.mulLeft ψ)).trans χ.symm
  refine ⟨σ, ψ (x k / x i), fun e => hψ (Units.ext e), fun j => ?_⟩
  have he : χ (σ j) = ψ * χ j := χ.apply_symm_apply _
  rw [ratio, ratio j, he, MonoidHom.mul_apply, Units.val_mul, mul_assoc]

variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J T : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ)

/-- A list of rows, taken from the given family, exhibiting every shift of the base row once. -/
structure Selection (B : Z.OrbitRows R p m hθ a δ) (T : Type) where
  row : T ↪ J
  label : T ≃ (classSubgroup m hθ →* ℂˣ)
  shift : ∀ t, B.Shift (label t) B.base (row t)

variable {B}

theorem Separates.selection (h : B.Separates) : Nonempty (B.Selection I) := by
  have := finite_classSubgroup m hθ
  obtain ⟨e⟩ := dual_equiv (classSubgroup m hθ)
  obtain ⟨s, hs⟩ := h.select
  let v := B.coord.trans e
  exact ⟨⟨v.toEmbedding.trans s, v, fun t => hs (v t)⟩⟩

namespace Selection
variable (S : B.Selection T)

theorem injective : Function.Injective (fun t => δ (S.row t)) := by
  intro t u he
  have g : B.Shift (S.label u) B.base (S.row t) := by
    obtain ⟨c, hc⟩ := S.shift u
    refine ⟨c, fun i => ?_⟩
    change δ (S.row t) = δ (S.row u) at he
    dsimp only
    rw [he]
    exact hc i
  exact S.label.injective ((S.shift t).unique g)

include S in
theorem size [Fintype I] [Fintype T] : Fintype.card I = Fintype.card T := by
  have := finite_classSubgroup m hθ
  obtain ⟨e⟩ := dual_equiv (classSubgroup m hθ)
  exact Fintype.card_congr ((B.coord.trans e).trans S.label.symm)

theorem separate (i k : I) (hik : i ≠ k) :
    ∃ (σ : Equiv.Perm T) (c : ℂ), c ≠ 1 ∧ ∀ j,
      (Z.rowFactor R (δ (S.row (σ j))) (a i))⁻¹ * Z.rowFactor R (δ (S.row (σ j))) (a k) =
        c * ((Z.rowFactor R (δ (S.row j)) (a i))⁻¹ * Z.rowFactor R (δ (S.row j)) (a k)) := by
  have := finite_classSubgroup m hθ
  exact translated B.coord S.label (fun j r => Z.rowFactor R (δ (S.row j)) (a r))
    (fun r => Z.rowFactor R (δ B.base) (a r)) (fun j => (S.shift j).ratio) i k hik

/-- The selected rows form a square block with the original determinant roots,
transfer factors and centralizer indices. -/
theorem block [Fintype I] [Fintype T] (root : J → ℂˣ)
    (hr : ∀ j i, (root j : ℂ) = Z.rowRoot R (δ j) (a i)) :
    ∃ M : FiniteBlock I T, ∀ t, Z.Presents R (δ (S.row t)) a M t :=
  Z.exists_block R (fun t => δ (S.row t)) a B.injective (fun t => B.reps (S.row t))
    (fun t => root (S.row t)) (fun t => hr (S.row t)) S.size S.separate

end Selection

/-- Extract a square block, even from an infinite family of candidate rows. -/
theorem Separates.block (h : B.Separates) [Fintype I] (root : J → ℂˣ)
    (hr : ∀ j i, (root j : ℂ) = Z.rowRoot R (δ j) (a i)) :
    ∃ (s : I ↪ J) (M : FiniteBlock I I), Function.Injective (fun i => δ (s i)) ∧
      ∀ i, Z.Presents R (δ (s i)) a M i := by
  obtain ⟨S⟩ := h.selection
  obtain ⟨M, hM⟩ := S.block root hr
  exact ⟨S.row, M, S.injective, hM⟩

end Langlands.Endoscopy.GeometricTransfer.KDiagram.OrbitRows

import Langlands.Endoscopy.Weighted.DiagramRamifiedLie
import Langlands.Endoscopy.Weighted.ClassDescentProof

/-! # Ramified cancellation on the refined group classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified.ClassDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard StableOrbit LieOrbitFactor TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u v w e l s z a b i j k

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {Λ : Type z} {D : SurvivingClasses P r J}
  {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent D W) (y : Fin n)
  {K : Type} [Field K] [Algebra F K] (M : DiagramPinned F K)

/-- Identify the refined rational action and its vectors with the pinned
    covering group and the corresponding rational Lie vectors. -/
structure PinnedRefinement where
  group : (C.A y).S ≃* rationalPoints M.group
  vector : (C.A y).W ↪ Space M.group
  equivariant : ∀ g : (C.A y).S, ∀ x, vector ((C.A y).π g • x) = group g • vector x

namespace PinnedRefinement

variable {C y M} (B : C.PinnedRefinement y M)

/-- The refined point with inverse conjugation by the chosen transporter. -/
def point (c : Σ x, (C.A y).orbit x) : Space M.group :=
  B.vector (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X c)

/-- The image of the projected stable class. -/
def locus : Set (Space M.group) := B.vector '' ((C.A y).pr '' (C.A y).C)

/-- Read an integral point in the common pinned coordinates. The values
    outside the image of the class embedding do not enter the row. -/
def read (L : Λ) (v : (W L).D.L) : Space M.group :=
  Function.extend (C.embed y L) B.vector (fun _ => 0) v

theorem read_point (L : Λ) (c : Σ x, (C.A y).orbit x) :
    B.read L ((W L).D.point (C.classes y L c)) = B.point c := by
  rw [C.points, read, Function.Injective.extend_apply (C.embed y L).injective]
  rfl

theorem representatives (L : Λ) : LieOrbitRepresentatives (rationalPoints M.group) B.locus
    (fun c => B.read L ((W L).D.point c)) :=
  (C.A y).representatives B.group B.vector B.equivariant (C.classes y L) _ (B.read_point L)

/-- Comparison of the group factor with the pinned factor on this twist.
    There is no dependence on the Levi face. -/
def Comparison (d : Space M.group → ℂ) : Prop :=
  ∀ x c, C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x c) : ℂ) =
    (C.κ y : ℂ) * d (B.point ⟨x,c⟩)

/-- When the group expansion and pinned comparison are both known, every
    face uses the pinned factor at its own integral point. -/
theorem factor_eq {d : Space M.group → ℂ} (hΔ : C.FactorExpansion) (hd : B.Comparison d)
    (L : Λ) : (W L).factor = fun c => d (B.read L ((W L).D.point c)) := by
  funext c
  obtain ⟨⟨x,t⟩, rfl⟩ := (C.classes y L).surjective c
  rw [B.read_point]
  exact mul_left_cancel₀ (Units.ne_zero (C.κ y)) ((hΔ y x t L).symm.trans (hd x t))

variable [CharZero F] {N : DiagramPinned F K} (V : LiePinnedCover M N)
  (H₀ : LocalFieldIntegralModel F N.group)

/-- Weighted transport on the actual refined representatives. -/
def Transports : Prop :=
  ∀ (g : N.integralPoints H₀) (c c' : Σ x, (C.A y).orbit x),
    g.val • V.differential (B.point c) ∈ orbit V.rationalImage (V.differential (B.point c')) →
    ∀ L, Nonempty ((W L).D.TermTransport (W L).m (C.classes y L c) (C.classes y L c'))

variable {V H₀} {X : Space M.group} {A : Set (Space M.group)} {d : Space M.group → ℂ}

/-- A single twist suffices for cancellation on all faces, including rows
    scaled by the comparison constants of the other twists. -/
theorem cancels (hΔ : C.FactorExpansion) (hd : B.Comparison d) (hA : B.locus = A) (hX : X ∈ A)
    (hT : B.Transports V H₀) (hr : HasRamifiedLieTransformation.{a,b,i,j,k} V H₀ X A d) :
    ∀ p, (C.scaled p).Cancels := by
  obtain ⟨χ, hχ, _, _, hc⟩ := hr
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  have he (L : Λ) : (W L).Cancels := by
    have hp := B.representatives L
    rw [hA] at hp
    have ht : ∀ c c', g.val • V.differential (B.read L ((W L).D.point c)) ∈
        orbit V.rationalImage (V.differential (B.read L ((W L).D.point c'))) →
        Nonempty ((W L).D.TermTransport (W L).m c c') := by
      intro c c' h
      obtain ⟨t, rfl⟩ := (C.classes y L).surjective c
      obtain ⟨t', rfl⟩ := (C.classes y L).surjective c'
      rw [B.read_point, B.read_point] at h
      exact hT g t t' h L
    have eq : W L = LieDescentRow.mk (W L).D (W L).m
        (fun c => d (B.read L ((W L).D.point c))) (W L).scalar := by
      rw [← B.factor_eq hΔ hd L]
    exact eq.symm ▸ hc hX (W L).D (W L).m (B.read L) (W L).scalar hp g hg ht
  exact fun p => C.scaled_cancels p (he p.2)

/-- Vanishing of the transferred regular sum before any normalization of
    the twist constants. -/
theorem transferred_eq_zero [∀ y, Fintype (J y)] [Fintype Λ]
    (hq : P.Comparison) (hJ : C.IntegralExpansion) (hΔ : C.FactorExpansion)
    (hd : B.Comparison d) (hA : B.locus = A) (hX : X ∈ A)
    (hT : B.Transports V H₀) (hr : HasRamifiedLieTransformation.{a,b,i,j,k} V H₀ X A d) :
    (P.sums r).transferred = 0 := by
  have h := (classDescentStatement C hq hJ hΔ).1
  exact (LieDescentRow.sum_eq C.scaled h).trans (Finset.sum_eq_zero fun p _ =>
    (C.scaled p).value_zero (B.cancels hΔ hd hA hX hT hr p))

end PinnedRefinement
end Langlands.Endoscopy.Weighted.Unramified.ClassDescent

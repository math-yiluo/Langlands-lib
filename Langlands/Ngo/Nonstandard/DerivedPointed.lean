import Langlands.Ngo.Nonstandard.CapProductModel
import Langlands.Ngo.Nonstandard.TateCoordinates
import Langlands.Ngo.Nonstandard.PointedAmbientCaps

/-! # From the derived action to cap operators on the pointed supports -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]

section Pair
variable {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W] {T : Modules ℓ X}

/-- A strict local chart for the given pair with polarized coordinates
compatible with specialization by sections. -/
def HasStrictTateChart (F : ℤ → Heart ℓ X) (x y : X) (m : ℤ)
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V)
    (r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W)
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ F x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ F y m)] : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (s : Spec (.of R)),
    let S := Spec (.of R)
    let t := closedPoint R
    ∀ (f : residueProEtalePoint S s ⟶ residueProEtalePoint S t)
      (α : fiber ℓ S t ⟶ fiber ℓ S s), IsSectionSpecialization S s t f →
      TransportsGeometricGerms ℓ S s t f α → HasPolarizedTateChart F x y m q r s t α

theorem HasStrictTateChart.localCaps {F : ℤ → Heart ℓ X} {x y : X} {m : ℤ}
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ F x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ F y m)]
    (data : HasStrictTateChart F x y m q r) : HasLocalTateCaps.{u,u} F x y m q r := by
  obtain ⟨R, _, _, _, s, chart⟩ := data
  obtain ⟨f, α, hf, hα, caps⟩ := HasLocalTateCaps.of_strict (B := F) (m := m) (q := q) (r := r) s
  exact caps (chart f α hf hα)

end Pair

variable {H A C : Db ℓ X} {Γ : Type v} {h : HasMiddleCut ℓ X 0}
    {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}

/-- The geometric inputs to the pointed cap construction. Each product
model uses the quotient of the same acting complex. The weight comparison
and local charts concern only strict inclusions of supports. -/
def HasPointedProductModels (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A) (e : Retract C A)
    (d : ℕ) (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  let T := (ordinary ℓ X (-1)).obj H
  ∀ x z δ, SupportParameters h C p Δ r j x z δ → (∀ i, IsGenericPoint (x i) i.val) →
    ∃ (V : meetingSupports h C j → Type (u+1))
      (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (PadicAlgCl ℓ) (V i))
      (_ : ∀ i, Module.Finite (PadicAlgCl ℓ) (V i))
      (q : ∀ i, (fiber ℓ X (x i)).obj T →ₗ[PadicAlgCl ℓ] V i),
      (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) ∧
      (∀ i, IsPolarizedResidueQuotient (x i) (q i)) ∧
      (∀ i, HasCapProductModel c (x i) (q i)) ∧
      (∀ i, HasCapNeighbourhood ℓ (x i)) ∧
      ∀ (F : allSupports h C → ℤ → Heart ℓ X) (s : ∀ t n, Retract (F t n) (P n)),
        (∀ t, IsSupportSummand h C t.val (F t) (s t)) →
        ∀ a b, PerverseSum ℓ C P a b →
        (∀ i t : meetingSupports h C j, i < t →
          ∀ l : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x t) (-k),
            StalkRowCoordinates ℓ C P a b (x t) l →
            HasWeightedAffineModel e (s (ambientSupport t)) l (z t) (q t) (derivedCap c (x t))) ∧
        let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
        let R := fun i t => supportRow ℓ (F t) (x i)
        ∀ [∀ i, Module (E i) (stalkTotal ℓ A (x i))]
          [∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (stalkTotal ℓ A (x i))]
          [∀ i, Module (E i) (stalkTotal ℓ C (x i))]
          [∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (stalkTotal ℓ C (x i))]
          (l : ∀ i, stalkTotal ℓ C (x i) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x i) (-k)),
          (∀ i, StalkRowCoordinates ℓ C P a b (x i) (l i)) →
          (∀ i (v : V i), ∃ u, q i u = v ∧ ∀ w,
            derivedCap c (x i) u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) →
          (∀ i (a : E i) (w : stalkTotal ℓ C (x i)),
            stalkTotalMap ℓ (x i) e.i (a • w) = a • stalkTotalMap ℓ (x i) e.i w) →
          ∀ [∀ i t m, Module (E i) (R i t m)] [∀ i t m, IsScalarTower (PadicAlgCl ℓ) (E i) (R i t m)],
            (∀ i t, SupportCapBlock ℓ (s t) (x i) (l i) (V i)) →
            (∀ i t m, RowLowering ℓ (F t) (x i) m (V i)) →
            ∀ i t : meetingSupports h C j, i < t →
              HasStrictTateChart (F (ambientSupport t)) (x i) (x t) (-(z t : ℤ)) (q i) (q t)

/-- Descend the exterior action, identify its local representatives, and
use the common germ action to compare the diagonal blocks. -/
theorem HasPointedProductModels.ambient {K : Type u} [Field K] {c : H ⊗ A ⟶ A} {e : Retract C A}
    (data : HasPointedProductModels h c e d p Δ r j)
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
    (degrees : SplitPerverseDegrees ℓ h A) (φ : Γ → End A)
    (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) :
    HasAmbientPointedCaps.{u,v,u,u} h φ e d p Δ r j := by
  intro x z δ par gen
  obtain ⟨V, add, mod, fin, q, rank, pol, prod, nb, comparison⟩ := data x z δ par gen
  choose act hs using fun i => (prod i).equivariant (nb i) φ symm
  let towerA := fun i => (hs i).1
  refine ⟨V, add, mod, fin, act, fun i => (hs i).1, rank, fun i => (hs i).2.1,
    fun i => (hs i).2.2.1, ?_⟩
  intro actions towers inc _ F s sums
  refine PointedCapTransport.of_germs hK hne π degrees e gen sums V q
    (fun i => derivedCap c (x i)) pol (fun i => derivedCap.germs c (x i))
    (fun i => (hs i).2.2.2) inc (fun a b sum => (comparison F s sums a b sum).1) ?_
  intro P E R a b sum l hl rowActions rowTowers blocks lower i t hit
  exact ((comparison F s sums a b sum).2 l hl (fun i => (hs i).2.2.2) inc
    blocks lower i t hit).localCaps

end Langlands.Ngo.Nonstandard

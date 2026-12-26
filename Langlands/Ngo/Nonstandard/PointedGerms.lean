import Langlands.Ngo.Nonstandard.AffineCapWeights
import Langlands.Ngo.Nonstandard.PointedCapTransport

/-! # Specialization on pointed charts from polarized cap pairings -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {A C : Db ℓ X} {T : Modules ℓ X} {B P : ℤ → Heart ℓ X}
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

/-- A finite-field model of the affine action with the weight bounds
required on the affine factor and on the successive columns. -/
def HasWeightedAffineModel {x : X} (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)) (j : ℤ)
    (r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W)
    (D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : Fact (ringChar k ≠ ℓ))
    (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of k)))
    (_ : QuasiCompact (Y ↘ Spec (.of k))) (_ : IsSeparated (Y ↘ Spec (.of k)))
    (R : WeilComplex k ℓ Y) (K : ℤ → WeilComplex k ℓ Y) (y : (Y ↘ Spec (.of k)).geometricFiber)
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ), R.IsMixedOfWeightsAtMost ι (-2) ∧
    (∀ n : ℤ, WeilPure ι (w + n) (K n)) ∧ HasAffineCapComparison c s e j r D R K y

omit [TopologicalSpace.NoetherianSpace X] in
theorem HasWeightedAffineModel.kills {x : X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)} {j : ℤ}
    {r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}
    (h : HasWeightedAffineModel c s e j r D) : KillsAffineBlock c s e j r D := by
  obtain ⟨k, _, _, _, Y, _, _, _, _, R, K, y, ι, w, hR, hK, hcap⟩ := h
  exact hcap.kills hR hK

/-- The two full Tate fibres in local coordinates. The abelian quotient
maps are those of the two points expressed in these coordinates. The
specializing operators use a single section of the special quotient. -/
def HasLocalTateCaps (B : ℤ → Heart ℓ X) (x y : X) (m : ℤ)
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V)
    (r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W)
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)] : Prop :=
  ∃ (Γ : Type w) (_ : Group Γ) (φ : Γ →* ResidueGalois X y)
    (L M : Type u) (_ : AddCommGroup L) (_ : Module (PadicAlgCl ℓ) L)
    (_ : AddCommGroup M) (_ : Module (PadicAlgCl ℓ) M)
    (i : L ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T) (j : M ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    (σ : L →ₗ[PadicAlgCl ℓ] M) (ρ : Γ → Module.End (PadicAlgCl ℓ) M)
    (β : V →ₗ[PadicAlgCl ℓ] L),
    HasFixedSplitTateImage (q.comp i.toLinearMap) (r.comp j.toLinearMap) σ ρ ∧
    (∀ g z, j (ρ g z) = residueRepresentation y T (φ g) (j z)) ∧
    (q.comp i.toLinearMap).comp β = LinearMap.id ∧
    HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
      (((r.comp j.toLinearMap).comp σ).comp β)

variable {h : HasMiddleCut ℓ X 0} {j : U ⟶ X} {K : Type u} [Field K]
    {x : meetingSupports h C j → X} {z : meetingSupports h C j → ℕ}
    {F : allSupports h C → ℤ → Heart ℓ X}
    {s : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C)}

/-- Use common perverse coordinates at all the generic points. Only the
larger support in a strict pair requires a weight comparison. -/
theorem PointedCapTransport.of_germs (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    (gen : ∀ t, IsGenericPoint (x t) t.val)
    (hs : ∀ t, IsSupportSummand h C t.val (F t) (s t))
    (V : meetingSupports h C j → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module (ExteriorAlgebra (PadicAlgCl ℓ) (V i)) (stalkTotal ℓ A (x i))]
    [∀ i, Module (ExteriorAlgebra (PadicAlgCl ℓ) (V i)) (stalkTotal ℓ C (x i))]
    (r : ∀ i, (fiber ℓ X (x i)).obj T →ₗ[PadicAlgCl ℓ] V i)
    (D : ∀ i, (fiber ℓ X (x i)).obj T →ₗ[PadicAlgCl ℓ]
      Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A (x i)))
    (hr : ∀ t, IsPolarizedResidueQuotient (x t) (r t))
    (hop : ∀ t, HasLinearCapsOnGerms (x t) A (D t))
    (lifts : ∀ t w, ∃ u, r t u = w ∧ ∀ v, D t u v = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v)
    (inc : ∀ i (a : ExteriorAlgebra (PadicAlgCl ℓ) (V i)) (v : stalkTotal ℓ C (x i)),
      stalkTotalMap ℓ (x i) c.i (a • v) = a • stalkTotalMap ℓ (x i) c.i v)
    (models : let P := fun n => (perverseCohomology ℓ X h n).obj C
      ∀ a b, PerverseSum ℓ C P a b → ∀ i t : meetingSupports h C j, i < t →
      ∀ e : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ d : ℤ, supportRow ℓ P (x t) (-d),
        StalkRowCoordinates ℓ C P a b (x t) e →
        HasWeightedAffineModel c (s (ambientSupport t)) e (z t) (r t) (D t))
    (pairs : let P := fun n => (perverseCohomology ℓ X h n).obj C
      let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
      let R := fun i t => supportRow ℓ (F t) (x i)
      ∀ a b, PerverseSum ℓ C P a b →
      ∀ (e : ∀ i, stalkTotal ℓ C (x i) ≃ₗ[PadicAlgCl ℓ] ⨁ d : ℤ, supportRow ℓ P (x i) (-d)),
        (∀ i, StalkRowCoordinates ℓ C P a b (x i) (e i)) →
        ∀ [∀ i t m, Module (E i) (R i t m)] [∀ i t m, IsScalarTower (PadicAlgCl ℓ) (E i) (R i t m)],
          (∀ i t, SupportCapBlock ℓ (s t) (x i) (e i) (V i)) →
          (∀ i t m, RowLowering ℓ (F t) (x i) m (V i)) →
          ∀ i t : meetingSupports h C j, i < t →
            HasLocalTateCaps.{u,w} (F (ambientSupport t)) (x i) (x t) (-(z t : ℤ)) (r i) (r t)) :
    PointedCapTransport.{u,u,w} h C j x z F s V := by
  intro a b sum e coord acts towers blocks lower i t hit
  obtain ⟨Γ, _, φ, L, M, _, _, _, _, l, m, σ, ρ, β, tate, hi, lift, data⟩ :=
    pairs a b sum e coord blocks lower i t hit
  exact (hs (ambientSupport t)).diagonal_specialization hK hne p degrees c (gen t)
    (hr t) (hop t) (lifts t) (inc t) φ tate hi β lift data (coord t) (blocks t (ambientSupport t))
    (models a b sum i t hit (e t) (coord t)).kills

end Langlands.Ngo.Nonstandard

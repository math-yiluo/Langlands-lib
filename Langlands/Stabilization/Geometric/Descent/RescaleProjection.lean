import Langlands.Stabilization.Geometric.Descent.RescaleCoefficients
import Langlands.Stabilization.Geometric.Descent.RawProjection

/-! # Renormalization in the rational central projection -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} (s : A.Γ → ℂˣ)

namespace InvariantRow

/-- Change the orbital ratio while retaining the rational orbit, measure and raw input. -/
def rescale (y : InvariantRow A) (s : A.Γ → ℂˣ) : InvariantRow (A.rescale s) where
  rep := y.rep
  measure := y.measure
  ratio := y.ratio * (s y.label)⁻¹
  realizes := A.rescale_ratio s y.realizes
  raw := y.raw

/-- Read any row of the new expansion in the original basis. -/
def restore (s : A.Γ → ℂˣ) (y : InvariantRow (A.rescale s)) : InvariantRow A where
  rep := y.rep
  measure := y.measure
  ratio := y.ratio * s y.label
  realizes := by
    refine ⟨y.realizes.represents, y.realizes.integrable, fun f => ?_⟩
    rw [y.realizes.value_eq, A.rescale_invariant, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    rfl
  raw := y.raw

theorem rescale_mass (y : InvariantRow A) (he : y.label = e) :
    (y.rescale s).mass K = ((s e)⁻¹ : ℂˣ).val * y.mass K := by
  subst e
  change _ * y.raw * ((y.ratio * (s y.label)⁻¹ : ℂˣ) : ℂ) = _
  rw [Units.val_mul, ← mul_assoc, mul_comm _ ((s y.label)⁻¹ : ℂˣ).val]
  rfl

theorem restore_mass (y : InvariantRow (A.rescale s)) (he : y.label = e) :
    (restore s y).mass K = (s e : ℂ) * y.mass K := by
  subst e
  change _ * y.raw * ((y.ratio * s y.label : ℂˣ) : ℂ) = _
  rw [Units.val_mul, ← mul_assoc, mul_comm _ (s y.label : ℂ)]
  rfl

end InvariantRow

namespace InvariantExpansion

/-- The original finite list still covers all classes after changing basis. -/
def rescale (Y : InvariantExpansion A e K) (s : A.Γ → ℂˣ) :
    InvariantExpansion (A.rescale s) e K where
  I := Y.I
  row j := (Y.row j).rescale s
  label := Y.label
  meets := Y.meets
  unique := Y.unique
  covers := Y.covers

/-- Return to the original basis for any choice of representatives. -/
def restore (s : A.Γ → ℂˣ) (Y : InvariantExpansion (A.rescale s) e K) :
    InvariantExpansion A e K where
  I := Y.I
  row j := InvariantRow.restore s (Y.row j)
  label := Y.label
  meets := Y.meets
  unique := Y.unique
  covers := Y.covers

end InvariantExpansion

theorem RawInvariant.rescale_projection {a : RawInvariant χ S}
    {C : CoefficientFamilies.{u,v,w,r} A} :
    a.Projection (C.rescale s) e K ↔ a.Projection C e K := by
  constructor
  · intro hp
    obtain ⟨Y, hY⟩ := hp.finite
    refine ⟨⟨InvariantExpansion.restore s Y, hY⟩,
      fun y hy hm => hp.support (y.rescale s) hy hm, ?_⟩
    intro X hX
    have hx := hp.projects (X.rescale s) hX
    unfold InvariantExpansion.Projects at hx ⊢
    erw [C.rescale_aEll] at hx
    apply mul_left_cancel₀ ((s e)⁻¹).ne_zero
    rw [Finset.mul_sum]
    exact hx.trans (Finset.sum_congr rfl fun i _ => (X.row i).rescale_mass s (X.label i))
  · intro hp
    obtain ⟨Y, hY⟩ := hp.finite
    refine ⟨⟨Y.rescale s, hY⟩, fun y hy hm => hp.support (InvariantRow.restore s y) hy hm, ?_⟩
    intro X hX
    have hx := hp.projects (InvariantExpansion.restore s X) hX
    unfold InvariantExpansion.Projects at hx ⊢
    apply mul_left_cancel₀ (s e).ne_zero
    erw [C.rescale_aEll, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul, Finset.mul_sum]
    exact hx.trans (Finset.sum_congr rfl fun i _ =>
      InvariantRow.restore_mass s (X.row i) (X.label i))

namespace JordanSlice.GermTransport

variable {j : G.Indices S} {k : H.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {d : LocalDescendant q x k} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {U : GeometricTests ζ S} {D : DistributionBasis ζ S U} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary) {s : A.Γ → ℂˣ}

theorem rescale_measure (hs : A.FixesRegular s)
    {p : RationalOrbit χ S} {b : RationalOrbit ζ S}
    (m : OrbitalLift.QuotientMeasure p.heightPoint) (n : OrbitalLift.QuotientMeasure b.heightPoint)
    (z : ℂˣ) :
    (R.rescale hs).MatchesMeasure m n z ↔ R.MatchesMeasure m n z := by
  unfold MatchesMeasure
  refine forall_congr' fun f => forall_congr' fun t => imp_congr ?_ Iff.rfl
  rw [← J.germ_eq_iff_integral .ordinary (R.rescale hs).ambient (R.rescale hs).descendant,
    ← J.germ_eq_iff_integral .ordinary R.ambient R.descendant, rescale_ambient hs]

end JordanSlice.GermTransport
end Langlands.Stabilization.Geometric.Descent

import Langlands.Stabilization.Geometric.OrbitalRatioTranslate
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace OrbitalLift

/-- Move a measure across an equality of subgroups. The integrals on the
quotients can then be compared on representatives of left cosets. -/
private theorem transport {H : Type u} [Group H] [TopologicalSpace H]
    {P Q : Subgroup H} (e : Q = P) (μ : @Measure (LeftQuotient P) (borel _))
    (hne : μ ≠ 0) (hr : letI := borel (LeftQuotient P); μ.Regular)
    (hi : letI := borel (LeftQuotient P)
          ∀ g : H, MeasurePreserving (Langlands.Induction.quotientRight P g) μ μ) :
    letI := borel (LeftQuotient P)
    letI := borel (LeftQuotient Q)
    ∃ ν : Measure (LeftQuotient Q), HEq ν μ ∧ ν ≠ 0 ∧ ν.Regular ∧
      (∀ g : H, MeasurePreserving (Langlands.Induction.quotientRight Q g) ν ν) ∧
      ∀ (f : LeftQuotient P → ℂ) (f' : LeftQuotient Q → ℂ) (b : ℂˣ),
        (∀ g : H, f' (Quotient.mk _ g) = (b : ℂ) * f (Quotient.mk _ g)) →
        (Integrable f' ν ↔ Integrable f μ) ∧ (∫ q, f' q ∂ν) = (b : ℂ) * ∫ q, f q ∂μ := by
  subst Q
  let _ := borel (LeftQuotient P)
  refine ⟨μ, HEq.rfl, hne, hr, hi, ?_⟩
  intro f f' b he
  have h : f' = fun q => (b : ℂ) * f q := by
    funext q
    exact Quotient.inductionOn q he
  rw [h]
  exact ⟨integrable_const_mul_iff b.isUnit f, integral_const_mul _ _⟩

open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

attribute [local instance] GeometricTests.partTopology

private theorem orbit_translate (j : G.Indices S) (x : G.ComponentPoints S j) (t : Z.Points S) :
    Z.orbit (Z.domain S) j (Z.embedAt S j t * x) = Z.orbit (Z.domain S) j x := by
  ext p
  constructor
  · rintro ⟨z, h, rfl⟩
    refine ⟨z * t, h, ?_⟩
    rw [map_mul, Z.conj_embedAt, map_mul, mul_assoc]
  · rintro ⟨z, h, rfl⟩
    refine ⟨z * t⁻¹, h, ?_⟩
    rw [map_mul, map_inv, map_mul, Z.conj_embedAt, mul_assoc, inv_mul_cancel_left]

private theorem compare {j : G.Indices S} {x : Z.domain S j}
    (T : GeometricTests ζ S) (m : QuotientMeasure x) (t : Z.Points S) :
    let k : Z.domain S j := ⟨Z.embedAt S j t, T.center_mem j t⟩
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) (k * x)))
    ∃ m' : QuotientMeasure (k * x), HEq m'.ν m.ν ∧ ∀ f : T.space,
      (Integrable (twistedOrbitFunction (MonoidHom.id _) (k * x) (fun y => f.val ⟨j, y⟩)) m'.ν ↔
       Integrable (twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j, y⟩)) m.ν) ∧
      value m' f = (ζ.onPlaces S t : ℂ)⁻¹ * value m f := by
  let k : Z.domain S j := ⟨Z.embedAt S j t, T.center_mem j t⟩
  have hk : ∀ g, Commute k g := by
    intro g
    apply Subtype.ext
    exact (mul_inv_eq_iff_eq_mul.mp (Z.conj_embedAt j g.val t)).symm
  obtain ⟨ν, he, hn, hr, hi, h⟩ := transport (centralizer_mul x k hk) m.ν m.nonzero
    m.regular m.invariant
  refine ⟨⟨ν, hn, hr, hi⟩, he, ?_⟩
  intro f
  rw [← Units.val_inv_eq_inv_val]
  apply h _ _ (ζ.onPlaces S t)⁻¹
  intro g
  rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply,
    ← mul_assoc g⁻¹, ← (hk g⁻¹).eq, mul_assoc k, mul_assoc k, Units.val_inv_eq_inv_val]
  exact T.equivariant f j _ t

end OrbitalLift

attribute [local instance] GeometricTests.partTopology

theorem orbitalRatioTranslate : OrbitalRatioTranslateStatement.{u} := by
  intro F _ _ G Z ζ S T j x m t
  obtain ⟨m', he, h⟩ := OrbitalLift.compare T m t
  refine ⟨m', he, fun f => (h f).2, ?_⟩
  intro D c a
  have ho := OrbitalLift.orbit_translate (Z := Z) j x.val t
  constructor
  · intro ha
    refine ⟨ho.trans ha.represents, fun f => (h f).1.mpr (ha.integrable f), ?_⟩
    intro f
    rw [(h f).2, ha.value_eq, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc]
  · intro ha
    refine ⟨ho.symm.trans ha.represents, fun f => (h f).1.mp (ha.integrable f), ?_⟩
    intro f
    have hv := ha.value_eq f
    rw [(h f).2, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc] at hv
    exact mul_left_cancel₀ (inv_ne_zero (ζ.onPlaces S t).ne_zero) hv

end Langlands.Stabilization.Geometric

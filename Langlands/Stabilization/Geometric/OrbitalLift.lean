import Langlands.Stabilization.Geometric.HeckeTests
import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.TraceFormula.TwistedOrbital

/-! # Orbital integrals of lifts and their measure ratios -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace OrbitalLift

variable {H : Type u} [Group H]

/-- Central multiplication preserves the subgroup used for the ordinary
orbital integral. -/
theorem centralizer_mul (x k : H) (hk : ∀ g, Commute k g) :
    twistedCentralizer (MonoidHom.id H) (k * x) = twistedCentralizer (MonoidHom.id H) x := by
  ext g
  simp only [mem_twistedCentralizer, MonoidHom.id_apply, ← mul_assoc, ← (hk g⁻¹).eq]
  simp only [mul_assoc, mul_right_inj]

/-- The conjugacy map for a central multiple of `x`, using the original
centralizer quotient. -/
def conjugate (x k : H) (hk : ∀ g, Commute k g) :
    LeftQuotient (twistedCentralizer (MonoidHom.id H) x) → H :=
  descend _ (fun g => g⁻¹ * (k * x) * g) fun h g => by
    have h' : h.val ∈ twistedCentralizer (MonoidHom.id H) (k * x) := by
      rw [centralizer_mul x k hk]
      exact h.property
    exact twistedConj_left_mul (MonoidHom.id H) (k * x) ⟨h.val, h'⟩ g

theorem conjugate_eq (x k : H) (hk : ∀ g, Commute k g)
    (q : LeftQuotient (twistedCentralizer (MonoidHom.id H) x)) :
    conjugate x k hk q = k * twistedOrbitFunction (MonoidHom.id H) x id q := by
  refine Quotient.inductionOn q ?_
  intro g
  change g⁻¹ * (k * x) * g = k * (g⁻¹ * x * g)
  rw [← mul_assoc, ← (hk g⁻¹).eq]
  simp only [mul_assoc]

variable [TopologicalSpace H]

/-- A nonzero right invariant Borel measure on the left quotient by the
centralizer of an ordinary lift. -/
structure QuotientMeasure (x : H) where
  ν : @Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) x)) (borel _)
  nonzero : ν ≠ 0
  regular : letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
            ν.Regular
  invariant : letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
              ∀ g : H, MeasurePreserving (Langlands.Induction.quotientRight _ g) ν ν

variable {x : H} (m : QuotientMeasure x)

/-- The ordinary integral of a central multiple with a fixed quotient measure. -/
def integral (k : H) (hk : ∀ g, Commute k g) (f : H → ℂ) : ℂ :=
  letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
  ∫ q, f (conjugate x k hk q) ∂m.ν

theorem integral_eq (k : H) (hk : ∀ g, Commute k g) (f : H → ℂ) :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
    integral m k hk f = orbitalIntegral x m.ν (fun y => f (k * y)) := by
  let _ := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
  unfold integral orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  rw [conjugate_eq]
  exact Quotient.inductionOn q fun _ => rfl

end OrbitalLift

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

attribute [local instance] GeometricTests.partTopology

/-- Ordinary orbital integral of a lift in the height domain, with the
chosen invariant measure on its centralizer quotient. -/
def OrbitalLift.value {j : G.Indices S} {x : Z.domain S j} (m : OrbitalLift.QuotientMeasure x)
    (f : T.space) : ℂ :=
  letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
  orbitalIntegral x m.ν (fun y => f.val ⟨j, y⟩)

/-- The measure ratio in STF I (1.4). The given lift must represent the
basis class and its orbital integral must converge on the tests. -/
structure DistributionBasis.OrbitalRatio (D : DistributionBasis ζ S T) (c : ζ.OrbitalClass S)
    {j : G.Indices S} {x : Z.domain S j} (m : OrbitalLift.QuotientMeasure x) (a : ℂˣ) : Prop where
  represents : Z.orbit (Z.domain S) j x.val = c.val
  integrable : ∀ f : T.space,
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
    Integrable (twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j, y⟩)) m.ν
  value_eq : ∀ f : T.space, OrbitalLift.value m f = (a : ℂ) * D.invariant (D.orbital c) f

/-- The basis vector is nonzero, so (1.4) determines the ratio. -/
theorem DistributionBasis.OrbitalRatio.unique {D : DistributionBasis ζ S T} {c : ζ.OrbitalClass S}
    {j : G.Indices S} {x : Z.domain S j} {m : OrbitalLift.QuotientMeasure x} {a b : ℂˣ}
    (ha : D.OrbitalRatio c m a) (hb : D.OrbitalRatio c m b) : a = b := by
  have h : ∃ f : T.space, D.invariant (D.orbital c) f ≠ 0 := by
    by_contra! hz
    apply (D.A (D.orbital c).1).ne_zero (D.orbital c).2
    apply Subtype.ext
    exact LinearMap.ext hz
  obtain ⟨f, hf⟩ := h
  exact Units.ext (mul_right_cancel₀ hf ((ha.value_eq f).symm.trans (hb.value_eq f)))

namespace Descent.RationalOrbit

variable (r : RationalOrbit ζ S)

/-- The height-domain lift of the rational representative at `S`. -/
def heightPoint : Z.domain S (G.indices S r.i) :=
  ⟨G.rationalAt S r.i r.x, Z.rationalAt_mem_domain r.arch r.bounded⟩

/-- The individual ratio of a rational lift, including a unipotent lift. -/
abbrev HasOrbitalRatio (D : DistributionBasis ζ S T) (m : OrbitalLift.QuotientMeasure r.heightPoint)
    (a : ℂˣ) : Prop := D.OrbitalRatio r.orbitalClass m a

theorem represents_heightPoint : Z.orbit (Z.domain S) (G.indices S r.i) r.heightPoint.val =
    r.orbitalClass.val := rfl

end Descent.RationalOrbit

end Langlands.Stabilization.Geometric

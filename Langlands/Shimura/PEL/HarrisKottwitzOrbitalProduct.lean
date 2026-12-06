import Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Product orbital integrals of the Harris Hecke test -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A}

private abbrev orbitalCosets {G : Type*} [Group G] (γ : G) :=
  LeftQuotient (twistedCentralizer (MonoidHom.id G) γ)

section Finite

variable (p : ℕ) [Fact p.Prime] (γ : σ.FiniteAdelicPoints)

local notation "Gp" => (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "γp" => (localSplit p σ γ).1
local notation "γaway" => (localSplit p σ γ).2

/-- Transport the product of the quotient measures at `p` and away from `p`
to the finite adelic quotient by the ordinary centralizer. -/
def splitFiniteOrbitalMeasure (νp : Measure (orbitalCosets γp))
    (νaway : Measure (orbitalCosets γaway)) : Measure (orbitalCosets γ) :=
  twistedOrbitProductMeasure (localSplit p σ).symm _ _ _ (fun _ => rfl) γ νp νaway

/-- For a finite Hecke element supported at the local level, the ordinary
orbital integral of its convolution with the split test is a product. -/
theorem orbitalIntegral_heckeConvolution_splitLocalTest
    [SecondCountableTopology Gp]
    (J : CompactOpenLevel σ.FiniteAdelicPoints)
    {Lp : Subgroup Gp} {Kaway : Subgroup (σ.PrimeToPoints p)}
    (hsplit : J.subgroup.map (σ.finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (σ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (h : LevelHeckeAlgebra R J.subgroup) (f : LevelHeckeAlgebra ℚ Lp)
    (hh : ∀ y : σ.FiniteAdelicPoints, h.1 (y : σ.FiniteAdelicPoints ⧸ J.subgroup) ≠ 0 →
      (localSplit p σ y).1 ∈ Lp)
    (νp : Measure (orbitalCosets γp)) (νaway : Measure (orbitalCosets γaway))
    [hνp : SFinite νp] [hνaway : SFinite νaway] :
    orbitalIntegral γ (splitFiniteOrbitalMeasure p γ νp νaway)
        (heckeConvolution ι h (splitLocalTest σ p Kaway f)) =
      orbitalIntegral γp νp (complexHeckeFunction f) *
        orbitalIntegral γaway νaway (fun x => ι (awayHeckeTest σ J p h x)) := by
  have hcount : SecondCountableTopology (orbitalCosets γp) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  calc
    _ = orbitalIntegral γ (splitFiniteOrbitalMeasure p γ νp νaway)
          (fun x => complexHeckeFunction f (localSplit p σ x).1 *
            ι (awayHeckeTest σ J p h (localSplit p σ x).2)) := by
      congr 1
      funext x
      rw [heckeConvolution_splitLocalTest σ J p hsplit ι h f hh x]
      exact mul_comm _ _
    _ = _ :=
      @twistedOrbitalIntegral_product Gp (σ.PrimeToPoints p) σ.FiniteAdelicPoints
        _ _ _ _ _ _ (localSplit p σ).symm
        (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ
        inferInstance inferInstance
        _ (leftQuotient_borelSpace _) _ (leftQuotient_borelSpace _)
        _ (leftQuotient_borelSpace _) νp νaway hcount hνp hνaway
        (complexHeckeFunction f) (fun x => ι (awayHeckeTest σ J p h x))

end Finite

section Global

local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

private def realFiniteEquiv (σ : AlgebraInvolution ℚ A) :
    normOne σ × (σ).FiniteAdelicPoints ≃ₜ* QuotientPoints σ :=
  ⟨MulEquiv.refl _, continuous_id, continuous_id⟩

variable (γ : σ.similitudes)

local notation "γ∞" => normalized σ ((σ).diagonalPoints ℝ γ)
local notation "γf" => (σ).finiteAdelicDiagonal γ

/-- Transport real and finite orbital quotient measures to the centralizer
quotient in `G₁ × G(𝔸_f)`. -/
def realFiniteOrbitalMeasure (ν₁ : Measure (orbitalCosets γ∞))
    (νf : Measure (orbitalCosets γf)) :
    Measure (orbitalCosets (rationalPoint σ γ)) :=
  twistedOrbitProductMeasure (realFiniteEquiv σ) _ _ _ (fun _ => rfl)
    (rationalPoint σ γ) ν₁ νf

/-- With the product quotient measure, the orbital integral of `orbitTest`
is the product of its real and finite orbital integrals. -/
theorem orbitalIntegral_orbitTest [SecondCountableTopology G₁]
    (ν₁ : Measure (orbitalCosets γ∞)) (νf : Measure (orbitalCosets γf))
    [hν₁ : SFinite ν₁] [hνf : SFinite νf] (fInf : (σ).Points ℝ → ℂ) (φ : Gf → ℂ) :
    orbitalIntegral (rationalPoint σ γ) (realFiniteOrbitalMeasure γ ν₁ νf)
        (orbitTest σ fInf φ γ) =
      orbitalIntegral γ∞ ν₁
        (fun g => fInf (scalarPoint σ (scale σ ((σ).diagonalPoints ℝ γ)) * g.val)) *
        orbitalIntegral γf νf φ := by
  have hcount : SecondCountableTopology (orbitalCosets γ∞) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  exact @twistedOrbitalIntegral_product G₁ Gf (QuotientPoints σ)
    _ _ _ _ _ _ (realFiniteEquiv σ)
    (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) (rationalPoint σ γ)
    inferInstance inferInstance
    _ (leftQuotient_borelSpace _) _ (leftQuotient_borelSpace _)
    _ (leftQuotient_borelSpace _) ν₁ νf hcount hν₁ hνf
    (fun g => fInf (scalarPoint σ (scale σ ((σ).diagonalPoints ℝ γ)) * g.val)) φ

end Global

end Langlands.Shimura.KottwitzGlobal

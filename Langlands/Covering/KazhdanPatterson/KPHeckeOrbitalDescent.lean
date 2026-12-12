import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement
import Langlands.Covering.KazhdanPatterson.CoverCartanLattice

/-! # Conjugation on the quotient for the Hecke integral identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Langlands.QuotientIntegration (LeftQuotient descend)
open Langlands.TraceFormula (twistedCentralizer twistedOrbitFunction orbitalIntegral)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Quotient

variable {G A : Type*} [Group G] [CommGroup A]

/-- In a central extension, conjugation by a section value agrees with conjugation by any
lift of the same base point. -/
theorem sectionMap_inv_mul_mul_eq_of_projection (σ : CentralTwoCocycle G A)
    (x δ : σ.Extension) :
    (sectionMap σ (projection σ x))⁻¹ * δ * sectionMap σ (projection σ x) =
      x⁻¹ * δ * x := by
  have h (z : σ.Extension) :
      z * inl σ x.left = inl σ x.left * z :=
    Subgroup.mem_center_iff.mp (σ.inl_mem_center x.left) z
  calc
    _ = (sectionMap σ (projection σ x))⁻¹ * (inl σ x.left)⁻¹ *
          (inl σ x.left * δ) * sectionMap σ (projection σ x) := by group
    _ = x⁻¹ * δ * x := by
      conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ x]
      rw [← h δ, mul_inv_rev]
      simp only [mul_assoc]
      rfl

/-- The orbit function of a lift `δ` on the quotient by the base centralizer of `γ`, when
all lifts of that centralizer commute with `δ`. -/
def coverOrbitFunction (σ : CentralTwoCocycle G A) (γ : G) (δ : σ.Extension)
    (hδ : ∀ c ∈ twistedCentralizer (MonoidHom.id G) γ, Commute (sectionMap σ c) δ)
    (f : σ.Extension → ℂ) : LeftQuotient (twistedCentralizer (MonoidHom.id G) γ) → ℂ :=
  descend _ (fun x => f ((sectionMap σ x)⁻¹ * δ * sectionMap σ x)) fun c x => by
    have hp : projection σ (sectionMap σ c.val * sectionMap σ x) = c.val * x := by
      simp
    have hc : (sectionMap σ c.val)⁻¹ * δ * sectionMap σ c.val = δ := by
      rw [mul_assoc, ← (hδ c.val c.property).eq, inv_mul_cancel_left]
    rw [← hp, sectionMap_inv_mul_mul_eq_of_projection, mul_inv_rev]
    have hconj :
        ((sectionMap σ x)⁻¹ * (sectionMap σ c.val)⁻¹) * δ *
            (sectionMap σ c.val * sectionMap σ x) =
          (sectionMap σ x)⁻¹ * ((sectionMap σ c.val)⁻¹ * δ * sectionMap σ c.val) *
            sectionMap σ x := by group
    rw [hconj, hc]

/-- The formula using a chosen representative agrees with the integral of the descended
orbit function. -/
theorem coverOrbitalIntegral_eq_integral_coverOrbitFunction (σ : CentralTwoCocycle G A)
    (γ : G) (δ : σ.Extension)
    (hδ : ∀ c ∈ twistedCentralizer (MonoidHom.id G) γ, Commute (sectionMap σ c) δ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ)))
    (f : σ.Extension → ℂ) :
    coverOrbitalIntegral σ γ δ ν f = ∫ q, coverOrbitFunction σ γ δ hδ f q ∂ν := by
  apply integral_congr_ae
  filter_upwards with q
  exact congrArg (coverOrbitFunction σ γ δ hδ f) (Quotient.out_eq q)

/-- At a lift of the same base point, a function pulled back from the base has the ordinary
orbital integral for the same quotient measure. -/
theorem coverOrbitalIntegral_comp_projection (σ : CentralTwoCocycle G A)
    {γ : G} {δ : σ.Extension} (hδ : projection σ δ = γ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ)))
    (f : G → ℂ) :
    coverOrbitalIntegral σ γ δ ν (f ∘ projection σ) = orbitalIntegral γ ν f := by
  apply integral_congr_ae
  filter_upwards with q
  calc
    _ = f ((Quotient.out q)⁻¹ * γ * Quotient.out q) := by
      simp only [Function.comp_apply, map_mul, map_inv,
        NormalizedTwoCocycle.Extension.projection_sectionMap, hδ]
    _ = twistedOrbitFunction (MonoidHom.id G) γ f q :=
      congrArg (twistedOrbitFunction (MonoidHom.id G) γ f) (Quotient.out_eq q)

end Quotient

section Star

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- Lifts of the centralizer of `γ` commute with the twisted star map. The two sign factors
are central and the `n`th power of a lift commutes with the entire preimage of the centralizer. -/
theorem commute_kpTwistedStarMap_of_commute_projection (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    {γ : GeneralLinear r F} {x : (K.pointwiseMul (determinantTwist H c)).Extension}
    (hx : Commute (projection (K.pointwiseMul (determinantTwist H c)) x) γ) :
    Commute x (kpTwistedStarMap hn K H c γ) := by
  let σ := K.pointwiseMul (determinantTwist H c)
  have hp : Commute x (kpNthPowerLift σ n γ) :=
    (pow_commute_of_commute_projection σ (w := sectionMap σ γ) hx.symm).symm
  have hcentral (a : rootsOfUnity n F) : Commute x (inl σ a) :=
    Subgroup.mem_center_iff.mp (σ.inl_mem_center a) x
  unfold kpTwistedStarMap kpStarMap
  apply (hcentral _).mul_right
  split_ifs
  · exact (hcentral _).mul_right hp
  · exact hp

end Star

end Langlands.KazhdanPatterson

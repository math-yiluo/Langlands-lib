import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicSquareIntegrableCompactTwists

/-! # Relative Eisenstein sums under a change of Iwasawa compact -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) {K L : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p I) K) (hL : IsIwasawaCompact (fam.p I) L)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F (fam.P I)

/-- Changing maximal Iwasawa compact expresses the right translate of a relative sum
as a fixed finite sum of relative series of square-integrable forms, with entire
scalar coefficients. The identity holds wherever the new sums are absolutely summable. -/
def RelativeEisensteinCompactChangeStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : A → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p I) (fam.iU I) (fam.l I) φ →
    ∃ (b : InfiniteAdelicGroupPoints F G) (n : ℕ) (v : Fin n → A → ℂ)
      (ell : Fin n → Param →ₗ[ℂ] ℂ),
      (∀ j, IsSquareIntegrableInducedForm L hL.isCompact rho hsmooth hcalc
        (fam.p I) (fam.iU I) (fam.l I) (v j)) ∧
      ∀ lam : Param, (∀ j, t.HasSummableRelativeSeries (hL.parameterTwist (v j) lam)) →
        t.HasSummableRelativeSeries (hK.parameterTwist φ lam) ∧
        ∀ g : A,
          t.relativeEisensteinSeries (hK.parameterTwist φ lam) (g * ofInfinite F G b) =
            ∑ j, Complex.exp (ell j lam) * t.relativeEisensteinSeries (hL.parameterTwist (v j) lam) g

theorem relativeEisensteinCompactChange : t.RelativeEisensteinCompactChangeStatement hK hL := by
  intro hKmax hLmax N d rho hsmooth hcalc φ hφ
  obtain ⟨b, hb⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (K.comap (ofInfinite F G).toMonoidHom) (L.comap (ofInfinite F G).toMonoidHom)
    fam.connectedReductive hKmax.isMaximalCompact_comap_ofInfinite hLmax.isMaximalCompact_comap_ofInfinite
  obtain ⟨n, v, ell, hv, hTwist⟩ :=
    fam.squareIntegrableCompactTwistComparison I K L hK hL hKmax hLmax b hb rho hsmooth hcalc φ hφ
  let s := ofInfinite F G b
  refine ⟨b, n, v, ell, hv, fun lam hvsum => ?_⟩
  let term (j : Fin n) (g : A) (c : t.RelativeCosets) :=
    Complex.exp (ell j lam) * hL.parameterTwist (v j) lam ((c.out : A) * g)
  have hterm (g : A) (c : t.RelativeCosets) :
      hK.parameterTwist φ lam ((c.out : A) * (g * s)) = ∑ j, term j g c := by
    rw [← mul_assoc]
    exact hTwist lam _
  have hsum (g : A) (j : Fin n) : Summable (term j g) :=
    (hvsum j g).mul_left _
  constructor
  · intro g
    rw [← show g * s⁻¹ * s = g by rw [inv_mul_cancel_right]]
    simp_rw [hterm]
    exact summable_sum (s := Finset.univ) fun j _ => hsum _ j
  · intro g
    change (∑' c : t.RelativeCosets, hK.parameterTwist φ lam ((c.out : A) * (g * s))) =
      ∑ j, Complex.exp (ell j lam) *
        ∑' c : t.RelativeCosets, hL.parameterTwist (v j) lam ((c.out : A) * g)
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun j _ => hsum g j)]
    simp only [term, tsum_mul_left]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

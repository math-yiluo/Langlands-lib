import Langlands.AlgebraicGeometry.NormalStalkValuationSubring
import Langlands.AlgebraicGeometry.RationalMapStalkExtension
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk

/-! # Rational maps to proper schemes at divisorial points -/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open P2MW.S_AlgebraicGeometry_Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk

namespace Langlands.AlgebraicGeometry

/-- A normal height-one stalk on a locally Noetherian integral scheme is a DVR. -/
theorem isDiscreteValuationRing_stalk_of_normal_height_one {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    (hn : IsIntegrallyClosed (X.presheaf.stalk x))
    (hd : ringKrullDim (X.presheaf.stalk x) = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have := hn
  refine discreteValuationRing_of_normal_dim_le_one hd.le fun h ↦ ?_
  have h0 := ringKrullDim_eq_zero_of_isField h
  rw [hd] at h0
  exact one_ne_zero h0

/-- A flat morphism of integral schemes with locally Noetherian source has
a discrete valuation stalk at a point over a discrete valuation stalk if
the local ring in the fibre is a field. -/
theorem isDiscreteValuationRing_stalk_of_flat_fibre_field
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (x : X)
    (hDVR : IsDiscreteValuationRing (Y.presheaf.stalk (f x)))
    (hf : IsField ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let R := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  have : IsDiscreteValuationRing R := hDVR
  let : Algebra R B := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat R B := Flat.stalkMap f x
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hn : IsNoetherianRing B := inferInstance
  have hd : IsDomain B := inferInstance
  let I := (maximalIdeal R).map (algebraMap R B)
  have hmax : I = maximalIdeal B := by
    apply IsLocalRing.eq_maximalIdeal
    apply Ideal.Quotient.maximal_of_isField
    exact (quotientStalkEquivFiberStalk f x).toMulEquiv.isField hf
  have hI : I.IsPrincipal := by
    have h := maximalIdeal_isPrincipal_of_isDedekindDomain R
    exact h.map_ringHom (algebraMap R B)
  have hnfield : ¬ IsField B := by
    intro h
    have hbot : I = ⊥ := hmax.trans (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)
    change (maximalIdeal R).map (algebraMap R B) = ⊥ at hbot
    have : maximalIdeal R = ⊥ := Ideal.map_injective_of_faithfullyFlat <| by simpa using hbot
    exact IsDiscreteValuationRing.not_a_field R this
  exact ((IsDiscreteValuationRing.TFAE B hnfield).out 5 1).mp (hmax ▸ hI)

/-- Properness extends the rational map at any point with valuation local ring. -/
theorem rationalMap_mem_domain_of_proper_of_valuationRing
    {X Y S : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q] (r : X.PartialMap Y)
    (hr : r.hom ≫ q = r.domain.ι ≫ p) (x : X)
    (hx : ValuationRing (X.presheaf.stalk x)) : x ∈ r.toRationalMap.domain :=
  solution p q (ValuativePartialMap.existence_of_universallyClosed q) r hr x hx

/-- The maximal domain of a rational map into a proper target contains every
normal point of height at most one of the locally Noetherian integral source. -/
def RationalMapDivisorExtensionStatement : Prop :=
  ∀ {X Y S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q] (r : X.PartialMap Y)
    (x : X), r.hom ≫ q = r.domain.ι ≫ p →
      IsIntegrallyClosed (X.presheaf.stalk x) →
      ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ r.toRationalMap.domain

/-- A normal point of height at most one has a valuation local ring. -/
theorem rationalMapDivisorExtension : RationalMapDivisorExtensionStatement.{u} := by
  intro X Y S _ _ p q _ r x hr hn hd
  have := hn
  exact rationalMap_mem_domain_of_proper_of_valuationRing p q r hr x
    (valuationRing_of_normal_dim_le_one hd)

end Langlands.AlgebraicGeometry

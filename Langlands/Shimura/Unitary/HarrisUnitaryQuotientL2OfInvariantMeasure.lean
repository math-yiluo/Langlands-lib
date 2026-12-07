import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrum
import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Langlands.TraceFormula.QuotientRightRegular

/-!
# The right regular representation of a norm-one quotient for a given invariant measure

For a subgroup `Δ` of the norm-one group `G¹ = HarrisUnitaryGroup n I d` with compact quotient
`Δ \ G¹`, any finite measure `m` on `Δ \ G¹` that charges nonempty open sets and is preserved by
right translations gives a `HarrisUnitaryQuotientL2` package. Its measure is `m`, its right
action is the right regular representation `quotientRightRegular Δ m hm`, and its smooth
embedding sends a smooth function to its class in `L²(m)`. The continuity of the orbit maps
`g ↦ R(g) f` is a hypothesis.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.QuotientIntegration Langlands.TraceFormula

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)
  (Δ : Subgroup (HarrisUnitaryGroup n I d))

private local instance : MeasurableSpace (LeftQuotient Δ) := borel (LeftQuotient Δ)
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩

variable [CompactSpace (LeftQuotient Δ)] (m : Measure (LeftQuotient Δ)) [IsFiniteMeasure m]
  [m.IsOpenPosMeasure]
  (hm : ∀ g : HarrisUnitaryGroup n I d, MeasurePreserving (rightTranslate Δ g) m m)
  (horb : ∀ f : Lp ℂ 2 m,
    Continuous fun g : HarrisUnitaryGroup n I d => quotientRightRegular Δ m hm g f)

/-- The square-integrable norm-one quotient package with a given finite, open-positive,
right-invariant measure `m`, whose right regular representation has continuous orbits. -/
def harrisUnitaryQuotientL2OfInvariantMeasure : HarrisUnitaryQuotientL2 n I d Δ := by
  have hmem (f : harrisUnitarySmoothQuotient n I d Δ) : MemLp f.val 2 m :=
    (continuous_harrisUnitarySmoothQuotient Δ f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f.val)
  let embed : harrisUnitarySmoothQuotient n I d Δ →ₗ[ℂ] Lp ℂ 2 m :=
    { toFun := fun f => (hmem f).toLp f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hembed (f : harrisUnitarySmoothQuotient n I d Δ) :
      (embed f : LeftQuotient Δ → ℂ) =ᵐ[m] f.val :=
    MemLp.coeFn_toLp (hmem f)
  refine
    { measure := m
      finite := inferInstance
      rightAction := quotientRightRegular Δ m hm
      rightAction_apply := fun g f => quotientRightRegular_coeFn Δ m hm g f
      inner_preserving := ?_
      orbit_continuous := horb
      smoothEmbedding := embed
      smoothEmbedding_injective := ?_
      smoothEmbedding_apply := hembed
      smoothEmbedding_equivariant := ?_ }
  · intro g f k
    exact (LinearMap.norm_map_iff_inner_map_map (quotientRightRegular Δ m hm g).toLinearMap).mp
      (fun x => norm_quotientRightRegular_apply Δ m hm g x) f k
  · intro f k he
    have hk : (embed f : LeftQuotient Δ → ℂ) =ᵐ[m] k.val := by rw [he]; exact hembed k
    exact Subtype.ext (Measure.eq_of_ae_eq
      ((hembed f).symm.trans hk)
      (continuous_harrisUnitarySmoothQuotient Δ f)
      (continuous_harrisUnitarySmoothQuotient Δ k))
  · intro g f
    apply Lp.ext
    refine (hembed _).trans ?_
    exact ((quotientRightRegular_coeFn Δ m hm g (embed f)).trans
      ((hm g).quasiMeasurePreserving.ae_eq_comp (hembed f))).symm

/-- The package's measure is the given measure. -/
theorem harrisUnitaryQuotientL2OfInvariantMeasure_measure :
    (harrisUnitaryQuotientL2OfInvariantMeasure n I d Δ m hm horb).measure = m :=
  rfl

/-- The package's right action is the right regular representation for the given measure. -/
theorem harrisUnitaryQuotientL2OfInvariantMeasure_rightAction (g : HarrisUnitaryGroup n I d)
    (f : Lp ℂ 2 m) :
    (harrisUnitaryQuotientL2OfInvariantMeasure n I d Δ m hm horb).rightAction g f =
      quotientRightRegular Δ m hm g f :=
  rfl

/-- The package's smooth embedding sends a smooth function to its square-integrable class. -/
theorem harrisUnitaryQuotientL2OfInvariantMeasure_smoothEmbedding_coeFn
    (f : harrisUnitarySmoothQuotient n I d Δ) :
    ((harrisUnitaryQuotientL2OfInvariantMeasure n I d Δ m hm horb).smoothEmbedding f :
      LeftQuotient Δ → ℂ) =ᵐ[m] f.val :=
  (harrisUnitaryQuotientL2OfInvariantMeasure n I d Δ m hm horb).smoothEmbedding_apply f

end Langlands.Shimura

import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitClosed
import Langlands.Shimura.Unitary.HarrisClozelRationalClosedTwistedOrbit

/-! Passing from norm-one twisted orbits to adelic and local twisted orbits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

private theorem local_closed (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    (τ : Aut G) (y : AdelicGroupPoints k G) (hy : IsClosed (TwistedOrbit (adelicAut k τ) y))
    (v : Place k) : IsClosed (Set.range fun x : PlaceGroupPoints k G v =>
      twistedConj (G.affinePointsTarget τ.asIso.hom (placeCompletion k v)) x
        (atPlace k G v y)) := by
  let j := fun z => ofPlace k G v (z * (atPlace k G v y)⁻¹) * y
  have hj : Continuous j := ((continuous_ofPlace k G v).comp
    (continuous_id.mul continuous_const)).mul continuous_const
  have hv (z) : atPlace k G v (j z) = z := by
    unfold j
    rw [map_mul, atPlace_ofPlace_same, inv_mul_cancel_right]
  convert hy.preimage hj using 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ofPlace k G v x, ?_⟩
    apply ext_atPlace k G
    intro w
    by_cases hw : w = v
    · subst w
      rw [hv]
      simp only [twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map,
        atPlace_ofPlace_same]
    · simp only [j, twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map,
        atPlace_ofPlace_of_ne k G v w hw, map_one, inv_one, one_mul, mul_one]
  · rintro ⟨x, hx⟩
    refine ⟨atPlace k G v x, ?_⟩
    have he := (congrArg (atPlace k G v) hx).trans (hv z)
    simpa only [twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map] using he

/-- The positive coordinate of a conjugator cancels from the orbit map. -/
theorem similitudeRationalOrbitClosed : SimilitudeRationalOrbitClosed := by
  intro k _ _ G _ _ i d τ hτ g
  let T := Gm (Spec (CommRingCat.of k))
  let Γ := rationalNormOneSubgroup k G
  let := d.finiteIndex
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  have hΓ := isDiscrete_rationalNormOneSubgroup k G
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  have hN := Langlands.Shimura.HarrisClozel.isClosed_twistedOrbit_of_compactQuotient
    Γ (Γ.isClosed_of_isDiscrete hΓ) (normOneAut k τ)
    (fun q hq => (normOneAut_mem_rationalNormOneSubgroup_iff k τ q).mpr hq)
    (r := rationalNormOne k G g) ⟨g, rfl⟩
  have hA : IsClosed (TwistedOrbit (adelicAut k τ) (rational k G g)) := by
    have he : TwistedOrbit (adelicAut k τ) (rational k G g) =
        Subtype.val '' TwistedOrbit (normOneAut k τ) (rationalNormOne k G g) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨⟨a, y⟩, rfl⟩ := (normOneDecomposition k G T i d.injective PUnit e).surjective x
        refine ⟨_, ⟨y, rfl⟩, ?_⟩
        change (y.val)⁻¹ * rational k G g * adelicAut k τ y.val =
          twistedConj (adelicAut k τ) (positivePointMap k G T i a * y.val) (rational k G g)
        have hc := positivePointMap_commute k G T i d.central a (rational k G g)
        rw [twistedConj_apply, mul_inv_rev, map_mul, hτ, mul_assoc _ _ (rational k G g),
          hc.inv_left.eq]
        simp only [T, mul_assoc, inv_mul_cancel_left]
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x.val, rfl⟩
    rw [he]
    exact (isClosed_normOneSubgroup k G).isClosedEmbedding_subtypeVal.isClosedMap _ hN
  exact ⟨hA, local_closed k G τ _ hA⟩

end Langlands.BaseChange.Unitary

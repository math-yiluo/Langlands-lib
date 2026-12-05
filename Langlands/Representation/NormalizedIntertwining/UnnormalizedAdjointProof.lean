import Langlands.Representation.NormalizedIntertwining.AdjointInputs
import Langlands.Representation.NormalizedIntertwining.WeylPairingTests

/-! # The adjoint property of the unnormalized intertwining integrals -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe uF uV

set_option maxHeartbeats 1200000 in
/-- The two convergent unnormalized intertwining integrals give adjoint
compact pairings with the translation by the product of the Weyl lifts. -/
theorem unnormalizedAdjoint : UnnormalizedAdjointStatement.{uF, uV} := by
  intro p hp F n B π h σ H hH μ hμ μF hμF s L L' hL hL' f g
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearSecondCountableTopology n
  let G := GeneralLinear n F.Carrier
  let K := maximalCompact T n
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : μ.IsHaarMeasure := hμ
  let : MeasurableSpace F.Carrier := borel _
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hμF
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let μG : Measure G := Measure.haar
  let : μG.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure G).IsHaarMeasure
  let w : G := weylRepresentative B σ
  let t : G := reverseWeylProduct B σ
  let wK : K := ⟨w, weylRepresentative_mem_maximalCompact T B σ⟩
  let tK : K := ⟨t, K.mul_mem
    (weylRepresentative_mem_maximalCompact T (permutedShape B σ) σ⁻¹) wK.property⟩
  have ht : t * t = 1 := weylRepresentative_reverse_mul_self B σ
  let R := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let R' := PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type uV))
    (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))
  let Φ : G → ℂ := fun k => H (inducedEval g k) (inducedEval (L f) k)
  let Ξ : G → ℂ := fun k => H (R'.symm (inducedEval (L' g) k))
    (R (inducedEval f (t * k)))
  let Ψ := weylPairing σ H f g
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μF
  let ν' := Measure.pi fun _ : InversionCoordinates (permutedShape B σ) σ⁻¹ => μF
  have hF : BorelSpace F.Carrier := inferInstance
  have hfwd (k : G) := integral_weylPairing_forward h H hH f g hF hL k
  obtain ⟨J, hJ⟩ := exists_openSubgroup_weylPairing_mul σ H f g
  have hex := integral_exchange_weylCoordinates T B σ Ψ μF μG J.toSubgroup J.isOpen hJ
    (weylPairing_levi_mul σ H f g h hH) (weylPairing_common_mul σ H f g)
    (fun k _ => (hfwd k).1)
  have hforward : (fun k => ∫ x, Ψ (forwardRadicalPoint B σ x * k) ∂ν) =
      fun k => Φ (w * k) := funext fun k => (hfwd k).2
  have hreverse : (fun k => ∫ y, Ψ (reverseRadicalPoint B σ y * k) ∂ν') =
      fun k => Ξ (t * k) := by
    funext k
    have htk : t * (t * k) = k := by rw [← mul_assoc, ht, one_mul]
    calc
      _ = H (R'.symm (inducedEval (L' g) (t * k))) (R (inducedEval f k)) :=
        integral_weylPairing_reverse h H hH f g hF hL' k
      _ = _ := congrArg (fun x => H (R'.symm (inducedEval (L' g) (t * k)))
        (R (inducedEval f x))) htk.symm
  have hex' : (∫ k in (K : Set G), Φ (w * k) ∂μG) =
      ∫ k in (K : Set G), Ξ (t * k) ∂μG := by
    change (∫ k in (K : Set G), (fun k => ∫ x, Ψ (forwardRadicalPoint B σ x * k) ∂ν) k ∂μG) =
      ∫ k in (K : Set G), (fun k => ∫ y, Ψ (reverseRadicalPoint B σ y * k) ∂ν') k ∂μG at hex
    rw [hforward, hreverse] at hex
    exact hex
  have hK : IsOpen (K : Set G) := BaseChange.TwistedVanDijk.isOpen_integralGL n
  have he : Topology.IsOpenEmbedding (K.subtype : K → G) := hK.isOpenEmbedding_subtypeVal
  let : LocallyCompactSpace K := he.locallyCompactSpace
  let : SecondCountableTopology K := he.isEmbedding.secondCountableTopology
  let η : Measure K := μG.comap K.subtype
  let : η.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μG he
  let c : ℝ≥0∞ := haarScalarFactor μ η
  have hscale : μ = c • η := isMulLeftInvariant_eq_smul μ η
  have hmap : η.map K.subtype = μG.restrict (K : Set G) := by
    have hrange : Set.range (K.subtype : K → G) = (K : Set G) := Subtype.range_coe
    exact (he.measurableEmbedding.map_comap μG).trans (congrArg μG.restrict hrange)
  have hcompact (φ : G → ℂ) : (∫ k : K, φ (k : G) ∂μ) =
      c.toReal • ∫ k in (K : Set G), φ k ∂μG := by
    calc
      _ = ∫ k : K, φ (k : G) ∂c • η :=
        congrArg (fun m => ∫ k : K, φ (k : G) ∂m) hscale
      _ = c.toReal • ∫ k : K, φ (k : G) ∂η := integral_smul_measure _ _
      _ = _ := congrArg (fun z : ℂ => c.toReal • z)
        ((he.measurableEmbedding.integral_map φ).symm.trans
          (congrArg (fun m => ∫ k, φ k ∂m) hmap))
  change (∫ k : K, Φ (k : G) ∂μ) = ∫ k : K, Ξ (k : G) ∂μ
  calc
    _ = ∫ k : K, Φ ((wK * k : K) : G) ∂μ :=
      (integral_mul_left_eq_self (μ := μ) (fun k : K => Φ (k : G)) wK).symm
    _ = c.toReal • ∫ k in (K : Set G), Φ (w * k) ∂μG := hcompact (fun k => Φ (w * k))
    _ = c.toReal • ∫ k in (K : Set G), Ξ (t * k) ∂μG := congrArg (c.toReal • ·) hex'
    _ = ∫ k : K, Ξ ((tK * k : K) : G) ∂μ := (hcompact (fun k => Ξ (t * k))).symm
    _ = _ := integral_mul_left_eq_self (μ := μ) (fun k : K => Ξ (k : G)) tK

end Langlands.NormalizedIntertwining

import Langlands.Representation.NormalizedIntertwining.PresentationIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.InversionBlockLeviAction
import Langlands.Representation.NormalizedIntertwining.WeakIntegralCompactAveraging
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.Topology.Nonarchimedean.Subgroup

/-!
# Algebraic tests for the standard intertwining integral

The scalar integral formula in inversion coordinates is valid for an
algebraic test whenever the resulting scalar integrand is integrable.
This applies when comparing evaluations in two models of induction.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory Filter HarmonicAnalysis

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

private theorem inducedEval_levi_of_normOne
    (f : induced T B π s) (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ T.normOneLevi B)
    (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    inducedEval (π := π) (s := s) f ((m : GeneralLinear N F.Carrier) * g) =
      (embeddedInducing T B π s).representation m (inducedEval (π := π) (s := s) f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let P := B.parabolic F.Carrier
  let ρ := twist (T.parabolicHalfModulus B)
    ((B.blockTensor (fun i => (twistedBlocks T B π s i).representation)).comp
      (B.leviProjection F.Carrier))
  let a := B.leviAsParabolic F.Carrier m
  have hmod : T.parabolicHalfModulus B a = 1 :=
    (T.leviHalfModulus_eq_one B _).2 (T.normOneLevi_le_ker_leviModulus B hm)
  calc
    _ = ρ a (Induction.eval P ρ f g) := Induction.eval_covariant P ρ f a g
    _ = _ := by
      change ((T.parabolicHalfModulus B a : ℂˣ) : ℂ) •
          (leviTensor T B π s).representation ((B.leviEquiv F.Carrier).symm m)
            (Induction.eval P ρ f g) = _
      rw [hmod, Units.val_one, one_smul]
      rfl

set_option maxHeartbeats 1000000 in
/-- The weak integral in inversion coordinates gives the scalar integral
against any algebraic test for which the scalar integrand is integrable. -/
theorem IsIntertwiningIntegral.integral_coordinates_apply
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : letI := T.topology; letI := borel F.Carrier;
      IsIntertwiningIntegral ν.measure σ π s A) :
    letI := T.topology
    letI := borel F.Carrier
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
        (ℓ : Module.Dual ℂ (BlockTensor T B π)),
      MeasureTheory.Integrable (fun x => ℓ (inducedEval (π := π) (s := s) f
        ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g)))
          (Measure.pi fun _ : InversionCoordinates B σ => ν.measure) →
      (∫ x, ℓ (inducedEval (π := π) (s := s) f
        ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g))
          ∂Measure.pi (fun _ : InversionCoordinates B σ => ν.measure)) =
        ℓ ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
          (inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) (A f) g)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let := T.generalLinearSecondCountableTopology N
  let := T.secondCountableTopology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro f g ℓ hℓ
  let G := GeneralLinear N F.Carrier
  let L := B.leviSubgroup F.Carrier
  let : LocallyCompactSpace L := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let e := B.leviEquivContinuous F.Carrier
  let w := weylRepresentative (F := F) B σ
  let b := fun x => inducedEval (π := π) (s := s) f (w⁻¹ * inversionRadical B σ x * g)
  let v := (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
    (inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) (A f) g)
  have hw : SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
      (Measure.pi fun _ : InversionCoordinates B σ => ν.measure) b v :=
    hA.hasIntegral_coordinates ⟨rfl⟩ f g
  let P := B.parabolic F.Carrier
  let τ := twist (T.parabolicHalfModulus B)
    ((B.blockTensor (fun i => (twistedBlocks T B π s i).representation)).comp
      (B.leviProjection F.Carrier))
  have hb : IsLocallyConstant b :=
    (Induction.eval_isLocallyConstant P τ f).comp_continuous
      ((continuous_const.mul (continuous_inversionRadical B σ T)).mul continuous_const)
  obtain ⟨Kf, hf⟩ := (induced T B π s).isSmooth f
  obtain ⟨Kv, hv⟩ := (embeddedInducing T B π s).isSmooth v
  let j (k : L) : G := g⁻¹ * w * (k : G) * w⁻¹ * g
  have hj : Continuous j :=
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_const)
  have hjone : j 1 = 1 := by
    change g⁻¹ * w * (1 : G) * w⁻¹ * g = 1
    group
  let O : Set L := e.symm ⁻¹' (T.normOneLevi B : Set (B.Levi F.Carrier)) ∩
    j ⁻¹' (Kf : Set G) ∩ (Kv : Set L)
  have hO : IsOpen O :=
    (((T.isOpen_normOneLevi B).preimage e.symm.continuous).inter (Kf.isOpen.preimage hj)).inter
      Kv.isOpen
  have h1 : (1 : L) ∈ O := by
    refine ⟨⟨?_, ?_⟩, Kv.one_mem⟩
    · change e.symm 1 ∈ T.normOneLevi B
      rw [map_one]
      exact (T.normOneLevi B).one_mem
    · change j 1 ∈ Kf
      rw [hjone]
      exact Kf.one_mem
  obtain ⟨K, hK, hKO⟩ := compactOpenSubgroupBasis L O (hO.mem_nhds h1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μK := HarishChandraSchwartz.normalizedHaar K
  let m (k : K) (i : Fin (permutedShape B σ).length) :=
    e.symm (k : L) (σ⁻¹ i)
  let act (k : K) := inversionLeviAction B σ (m k)
  have hact (k : K) : MeasurePreserving (act k)
      (Measure.pi fun _ : InversionCoordinates B σ => ν.measure)
      (Measure.pi fun _ : InversionCoordinates B σ => ν.measure) :=
    measurePreserving_inversionLeviAction B σ T ν (m k) fun i =>
      (T.mem_normOneLevi B _).mp (hKO k.property).1.1 (σ⁻¹ i)
  have hcov (k : K) (x : InversionCoordinates B σ → F.Carrier) :
      (embeddedInducing T B π s).representation (k : L) (b x) = b (act k x) := by
    have hwk := weylRepresentative_conj_leviEmbedding B σ (e.symm (k : L))
    have he : B.leviEmbedding F.Carrier (e.symm (k : L)) = ((k : L) : G) :=
      congrArg Subtype.val (e.apply_symm_apply (k : L))
    rw [he] at hwk
    have hmat : inversionRadical B σ (act k x) =
        (permutedShape B σ).leviEmbedding F.Carrier (m k) * inversionRadical B σ x *
          ((permutedShape B σ).leviEmbedding F.Carrier (m k))⁻¹ :=
      inversionRadical_inversionLeviAction B σ (m k) x
    have hmul :
        ((k : L) : G) * (w⁻¹ * inversionRadical B σ x * g) =
          (w⁻¹ * inversionRadical B σ (act k x) * g) * j (k : L) := by
      rw [hmat]
      change w * ((k : L) : G) * w⁻¹ =
        (permutedShape B σ).leviEmbedding F.Carrier (m k) at hwk
      rw [← hwk]
      dsimp only [j]
      group
    change (embeddedInducing T B π s).representation (k : L)
      (inducedEval (π := π) (s := s) f (w⁻¹ * inversionRadical B σ x * g)) =
        inducedEval (π := π) (s := s) f (w⁻¹ * inversionRadical B σ (act k x) * g)
    rw [← inducedEval_levi_of_normOne f (k : L) (hKO k.property).1.1, hmul]
    exact Induction.eval_mul_of_mem_fixedVectors P τ Kf.toSubgroup hf
      ⟨j (k : L), (hKO k.property).1.2⟩ _
  exact hw.apply_of_compact_equivariance (embeddedInducing T B π s).isSmooth hb K hK
    μK act hact hcov (fun k => hv ⟨k, (hKO k.property).2⟩) ℓ hℓ

end Langlands.NormalizedIntertwining

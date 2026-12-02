import Langlands.Analysis.Local.CentralQuotientProjectionCompact
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientFourierPairing
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationSliceMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticCentralizerCompact
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence

/-! # Compact conjugator support for regular elliptic points in a compact set -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open ContinuousLinearMap Filter Function MeasureTheory QuotientIntegration Set _root_.Topology
open scoped Pointwise RightActions

universe u v

private theorem sliceConjugation_image_mem_nhds (F : Type u) [NontriviallyNormedField F]
    [CompleteSpace F] (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    (C : Submodule F A) (x : C) (U : Set (A × C)) (hU : U ∈ 𝓝 ((1 : A), x))
    (htrans : (adjointEndomorphism F (x : A)).range ⊔ C = ⊤) :
    sliceConjugation F A C '' U ∈ 𝓝 (x : A) := by
  have : CompleteSpace A := FiniteDimensional.complete F A
  have : CompleteSpace C := FiniteDimensional.complete F C
  let b := ((1 : A), x)
  let a := fst F A C
  let c := C.subtype.toContinuousLinearMap.comp (snd F A C)
  have hi := (hasStrictFDerivAt_ringInverse (𝕜 := F) (1 : Aˣ)).comp b a.hasStrictFDerivAt
  have hD := (a.hasStrictFDerivAt (x := b).mul' c.hasStrictFDerivAt).mul' hi
  have hS : ∃ D : A × C →L[F] A, HasStrictFDerivAt (sliceConjugation F A C) D b ∧
      Surjective D := by
    refine ⟨_, hD, fun w => ?_⟩
    have hw : w ∈ (adjointEndomorphism F (x : A)).range ⊔ C :=
      htrans.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, y, hy, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨t, rfl⟩ := hz
    refine ⟨(-t, ⟨y, hy⟩), ?_⟩
    simp only [a, c, b, Pi.mul_apply, coe_fst', coe_snd', add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Submodule.subtype_apply, smul_apply,
      smul_eq_mul, op_smul_eq_mul, neg_apply, inv_one, Units.val_one,
      mulLeftRight_apply, Ring.inverse_one, one_mul, mul_one]
    rw [← hsum, adjointEndomorphism_apply]
    noncomm_ring
  obtain ⟨D, hD', hSurj⟩ := hS
  have hmap := hD'.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hSurj)
  have hb : sliceConjugation F A C b = (x : A) := by simp [sliceConjugation, b]
  rw [← hb, ← hmap]
  exact image_mem_map hU

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A]

local notation "G" => Aˣ
local notation "QZ" => (G ⧸ Subgroup.center G)
local notation "γ" => centralQuotientConjugation F (A := A)

private theorem compact_conjugator_support_near (x : A) (hx : x ∈ regularSet F A)
    (he : IsEllipticElement x) (f : SchwartzBruhat A) :
    ∃ W : Set A, W ∈ 𝓝 x ∧ ∃ S : Set QZ, IsCompact S ∧
      ∀ y ∈ W, ∀ q : QZ, f (γ q⁻¹ y) ≠ 0 → q ∈ S := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : LocallyCompactSpace G := hval.locallyCompactSpace
  let H := conjugationCentralizer x
  let C := Subalgebra.centralizer F ({x} : Set A)
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  have hH : IsClosed (H : Set G) := by
    have h : (H : Set G) = {u : G | (u : A) * x = x * u} :=
      Set.ext (mem_conjugationCentralizer_iff x)
    rw [h]
    exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)
  have hZH : Subgroup.center G ≤ H := fun u hu => (mem_conjugationCentralizer_iff x u).2
    (commute_of_mem_center_units F u hu x)
  let P := centralQuotientProjection hZH
  have hcomp := ellipticCentralizerCompact F A x hx he
  obtain ⟨htrans, hspan, hcomm, _⟩ := regularCentralizerStructure F A x hx
  obtain ⟨ι, _, b, z, n, hz, hb⟩ := exists_basis_centralPowers x hspan
  obtain ⟨U, hU, hmajorant⟩ := cartanOrbitalMajorant F A x hcomm ι b z n hz hb
  obtain ⟨m, hm⟩ := hmajorant f
  obtain ⟨D, hD, hDone⟩ := exists_compact_mem_nhds (1 : G)
  have hDx : Units.val '' D ∈ 𝓝 (1 : A) := hval.isOpenMap.image_mem_nhds hDone
  let W := sliceConjugation F A C.toSubmodule '' ((Units.val '' D) ×ˢ U)
  have hW : W ∈ 𝓝 x := sliceConjugation_image_mem_nhds F A C.toSubmodule xC _
    (prod_mem_nhds hDx hU) htrans.sup_eq_top
  let K := orbitalPoint x ⁻¹' tsupport (m : A → ℂ)
  have hOrb := isClosedEmbedding_orbitalPoint_of_regular (F := F) x hx
  have hK : IsCompact K := hOrb.isCompact_preimage m.hasCompactSupport
  let L := P ⁻¹' K
  have hL : IsCompact L := centralQuotientProjectionCompact H hH hZH hcomp K hK
  let DQ : Set QZ := QuotientGroup.mk '' D
  have hDQ : IsCompact DQ := hD.image QuotientGroup.continuous_mk
  refine ⟨W, hW, DQ * L, hDQ.mul hL, ?_⟩
  intro y hy q hq
  obtain ⟨⟨a, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, rfl⟩ := hy
  let s := (QuotientGroup.mk u : QZ)⁻¹ * q
  have hs : f (γ q⁻¹ (sliceConjugation F A C.toSubmodule (u.val, w))) =
      f (cartanOrbitalPoint F x hcomm (P s, w)) := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change f ((g⁻¹ : G).val * (u.val * (w : A) * Ring.inverse u.val) * g.val) =
        f (cartanOrbitalPoint F x hcomm (leftQuotientMap H (u⁻¹ * g), w))
      rw [cartanOrbitalPoint_mk, Ring.inverse_unit]
      simp only [mul_inv_rev, Units.val_mul, inv_inv, mul_assoc]
  rw [hs] at hq
  have hms := hm w hw (P s)
  have hsL : s ∈ L := by
    apply subset_tsupport (m : A → ℂ)
    change m (orbitalPoint x (P s)) ≠ 0
    intro hz0
    rw [orbitalIntegrand_eq_comp_orbitalPoint] at hms
    change ‖f (cartanOrbitalPoint F x hcomm (P s, w))‖ ≤ ‖m (orbitalPoint x (P s))‖ at hms
    rw [hz0, norm_zero] at hms
    exact hq (norm_le_zero_iff.mp hms)
  have hmem : (QuotientGroup.mk u : QZ) * s ∈ DQ * L :=
    Set.mul_mem_mul (mem_image_of_mem _ hu) hsL
  simpa [s, mul_assoc] using hmem

/-- On a compact set of regular elliptic points, a compactly supported test evaluated
on inverse conjugates has support in a fixed compact set of conjugating classes. -/
def EllipticConjugatorSupportStatement : Prop :=
  have := ‹CharZero F›;
  have := ‹IsSemisimpleRing A›;
  ∀ (K : Set A), IsCompact K → K ⊆ {x | x ∈ regularSet F A ∧ IsEllipticElement x} →
    ∀ f : SchwartzBruhat A, ∃ S : Set QZ, IsCompact S ∧
      ∀ y ∈ K, ∀ q : QZ, f (γ q⁻¹ y) ≠ 0 → q ∈ S

theorem ellipticConjugatorSupport : EllipticConjugatorSupportStatement F A := by
  classical
  intro K hK hreg f
  choose W hW S hS hs using fun x : K =>
    compact_conjugator_support_near F A x.val (hreg x.property).1 (hreg x.property).2 f
  obtain ⟨I, hI⟩ := hK.elim_nhds_subcover' (fun x hx => W ⟨x, hx⟩) (fun x hx => hW ⟨x, hx⟩)
  refine ⟨⋃ x ∈ I, S x, I.isCompact_biUnion (fun x _ => hS x), ?_⟩
  intro y hy q hq
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hI hy)
  exact mem_iUnion₂.mpr ⟨x, hx, hs x y hxy q hq⟩

/-- For a test supported on the regular elliptic locus, the outer integral of
the Fourier average converges absolutely. -/
theorem integrable_ellipticFourierAverage [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace QZ] [BorelSpace QZ] (ν : Measure QZ) [IsFiniteMeasureOnCompacts ν]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (g : SchwartzBruhat A)
    (hg : support (g : A → ℂ) ⊆ {x | x ∈ regularSet F A ∧ IsEllipticElement x})
    (f : SchwartzBruhat A) :
    Integrable (fun q : QZ => ∫ Y, f Y * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      (γ q Y) ∂μ.measure) ν := by
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : T2Space G := hval.isEmbedding.t2Space
  have hcZ : IsClosed (Subgroup.center G : Set G) := by
    have hset : (Subgroup.center G : Set G) = ⋂ a : G, {b | a * b = b * a} := by
      ext b
      simp [Subgroup.mem_center_iff]
    rw [hset]
    exact isClosed_iInter fun a => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have : T1Space QZ := QuotientGroup.t1Space_iff.mpr hcZ
  have : SecondCountableTopology G := hval.isEmbedding.secondCountableTopology
  have : SecondCountableTopology QZ :=
    (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center G)).secondCountableTopology
  have hgc : IsCompact (support (g : A → ℂ)) := g.hasCompactSupport.of_isClosed_subset
    (g.locallyConstant.isClopen_fiber 0).compl.isClosed (subset_tsupport _)
  let fHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
  obtain ⟨S, hS, hs⟩ := ellipticConjugatorSupport F A _ hgc hg fHat
  let J (p : QZ × A) : ℂ := g p.2 * fHat (γ p.1⁻¹ p.2)
  have hJ : Continuous J := (g.continuous.comp continuous_snd).mul
    (fHat.continuous.comp ((continuous_centralQuotientConjugation F).comp
      (continuous_fst.inv.prodMk continuous_snd)))
  have hJc : HasCompactSupport J := by
    apply HasCompactSupport.of_support_subset_isCompact (hS.prod hgc)
    intro p hp
    change g p.2 * fHat (γ p.1⁻¹ p.2) ≠ 0 at hp
    have ⟨hpg, hpf⟩ := mul_ne_zero_iff.mp hp
    exact ⟨hs p.2 hpg p.1 hpf, hpg⟩
  have hi : Integrable J (ν.prod μ.measure) := hJ.integrable_of_hasCompactSupport hJc
  simp_rw [centralQuotientFourierPairing F A ψ B hB μ _ f g]
  exact hi.integral_prod_left

end Langlands.HarmonicAnalysis.UnitConjugation

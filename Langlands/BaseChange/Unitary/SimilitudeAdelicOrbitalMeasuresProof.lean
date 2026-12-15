import Langlands.BaseChange.Unitary.SimilitudeAdelicOrbitalMeasures
import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizersProof
import Langlands.BaseChange.Unitary.SimilitudeRealOrbitalFactorsProof
import Langlands.Global.AdelicSubgroupUnimodularityProof
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Unimodularity and disintegration on the norm-one centralizers -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory.Measure Langlands.QuotientIntegration Langlands.ModularCharacter
open private right_invariant from Langlands.BaseChange.Unitary.SimilitudeRealOrbitalFactorsProof
namespace MeasuredCentralizers
open private centralizerInSubgroup from Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizersProof

private theorem trivial_of_haar {Z : Type} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [LocallyCompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (mu : Measure Z) [mu.IsHaarMeasure] [mu.IsMulRightInvariant] (z : Z) :
    modularCharacter z = 1 := by
  change modularCharacterFun z = 1
  rw [modularCharacterFun_eq_haarScalarFactor mu]
  have factor (ν : Measure Z) [ν.IsHaarMeasure] (hν : ν = mu) : ν.haarScalarFactor mu = 1 := by
    subst ν
    exact haarScalarFactor_self mu
  exact factor _ (map_mul_right_eq_self mu z)

private theorem at_infinity {Z R K : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    [CommGroup R] [TopologicalSpace R] [LocallyCompactSpace R]
    [Group K] [TopologicalSpace K] [CompactSpace K]
    (a : Z ≃ₜ* R × K) (σ : Z →* Z) (hσ : Continuous σ) (x : Z) :
    letI : LocallyCompactSpace (twistedCentralizer σ x) :=
      (isClosed_twistedCentralizer σ hσ x).locallyCompactSpace
    ∀ z : twistedCentralizer σ x, modularCharacter z = 1 := by
  let : LocallyCompactSpace (twistedCentralizer σ x) :=
    (isClosed_twistedCentralizer σ hσ x).locallyCompactSpace
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : SecondCountableTopology (twistedCentralizer σ x) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let mu : Measure (twistedCentralizer σ x) := Measure.haar
  let : mu.IsMulRightInvariant := right_invariant (a.toMonoidHom.comp (twistedCentralizer σ x).subtype)
    (a.toHomeomorph.isClosedEmbedding.comp (isClosed_twistedCentralizer σ hσ x).isClosedEmbedding_subtypeVal) mu
  exact trivial_of_haar mu

private theorem restricted {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [T2Space Z] [LocallyCompactSpace Z] (N : Subgroup Z) [N.Normal] (hN : IsClosed (N : Set Z))
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (T : Z →* Z) (hT : Continuous T) (t : N →* N) (ht : Continuous t)
    (he : ∀ a : N, (t a).val = T a.val) (hr : (Measure.haar : Measure N).IsMulRightInvariant)
    (mu : ∀ x : N, Measure (twistedCentralizer t x)) (hmu : ∀ x, (mu x).IsHaarMeasure)
    (hm : ∀ x : Z, letI : LocallyCompactSpace (twistedCentralizer T x) :=
        (isClosed_twistedCentralizer T hT x).locallyCompactSpace
      ∀ z : twistedCentralizer T x, modularCharacter z = 1) :
    ∃ m : SimilitudeLocalOrbitalMeasures t Measure.haar, m.centralizer = mu := by
  let _ (x : N) : SecondCountableTopology (twistedCentralizer t x) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ (x : N) : LocallyCompactSpace (twistedCentralizer t x) :=
    (isClosed_twistedCentralizer t ht x).locallyCompactSpace
  have hinv (x : N) : (mu x).IsMulRightInvariant := by
    let : LocallyCompactSpace (twistedCentralizer T x.val) :=
      (isClosed_twistedCentralizer T hT x.val).locallyCompactSpace
    apply isMulRightInvariant_of_modularCharacter_eq_one _ (mu x)
    intro z
    rw [← modularCharacter_subgroupEquiv (N.subgroupOf (twistedCentralizer T x.val))
      (hN.preimage continuous_subtype_val) (centralizerInSubgroup N T t he x) z]
    exact hm x.val _
  have hv (x : N) : CompatibleMeasureExists (twistedCentralizer t x) Measure.haar (mu x) :=
    compatibleMeasureExists _ (isClosed_twistedCentralizer t ht x) Measure.haar (mu x)
  exact ⟨⟨inferInstance, hr, mu, hmu, hinv, fun x => (hv x).choose, fun x => (hv x).choose_spec⟩, rfl⟩

section Adelic
variable (k : Type) [Field k] [NumberField k] (J : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
local notation "A" => AdelicGroupPoints k J
local notation "I" => InfiniteAdelicGroupPoints k J
local notation "V" => Langlands.Global.FinitePlace k
local notation "P[" v "]" => PlaceGroupPoints k J (.inr v)

private theorem full {R K : Type} [CommGroup R] [TopologicalSpace R] [LocallyCompactSpace R]
    [Group K] [TopologicalSpace K] [CompactSpace K] (a : I ≃ₜ* R × K)
    (T : A →* A) (hT : Continuous T) (σ : I →* I) (hσ : Continuous σ)
    (psi : ∀ v : V, P[v] →* P[v]) (hpsi : ∀ v, Continuous (psi v))
    (hi : ∀ z, infinite k J (T z) = σ (infinite k J z))
    (hf : ∀ v z, atPlace k J (.inr v) (T z) = psi v (atPlace k J (.inr v) z))
    {ν : ∀ v : V, Measure (P[v])} (m : ∀ v, SimilitudeLocalOrbitalMeasures (psi v) (ν v))
    (x : A) : letI : LocallyCompactSpace (twistedCentralizer T x) :=
        (isClosed_twistedCentralizer T hT x).locallyCompactSpace
      ∀ z : twistedCentralizer T x, modularCharacter z = 1 := by
  refine adelicSubgroupUnimodularity k J _ (twistedCentralizer σ (infinite k J x))
    (fun v => twistedCentralizer (psi v) (atPlace k J (.inr v) x))
    (isClosed_twistedCentralizer T hT x) (isClosed_twistedCentralizer σ hσ _)
    (fun v => isClosed_twistedCentralizer (psi v) (hpsi v) _) ?_ (at_infinity a σ hσ _) ?_
  · intro y
    simp only [mem_twistedCentralizer]
    constructor
    · intro h
      constructor
      · simpa only [map_mul, map_inv, hi] using congrArg (infinite k J) h
      · intro v
        simpa only [map_mul, map_inv, hf] using congrArg (atPlace k J (.inr v)) h
    · rintro ⟨h, h'⟩
      apply ext_infinite_finitePlace k J
      · simpa only [map_mul, map_inv, hi] using h
      · intro v
        simpa only [map_mul, map_inv, hf] using h' v
  · intro v
    let y := atPlace k J (.inr v) x
    let : LocallyCompactSpace (twistedCentralizer (psi v) y) :=
      (isClosed_twistedCentralizer (psi v) (hpsi v) y).locallyCompactSpace
    let := (m v).centralizerHaar y
    let := (m v).centralizerRightInvariant y
    exact trivial_of_haar ((m v).centralizer y)

end Adelic
end MeasuredCentralizers
open MeasuredCentralizers

set_option backward.isDefEq.respectTransparency true
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H

/-- Supply quotient measures without changing either centralizer family. -/
theorem similitudeAdelicOrbitalMeasures : SimilitudeAdelicOrbitalMeasures D := by
  intro d d' S U W f φ b t c
  refine (similitudeMeasuredCentralizers D c).elim fun mu h => h.elim fun ν h' => ?_
  have ho := full k G c.base.coordinates (MonoidHom.id _) continuous_id
    (MonoidHom.id _) continuous_id (fun _ => MonoidHom.id _) (fun _ => continuous_id)
    (fun _ => rfl) (fun _ _ => rfl) (ν := U.localMeasure) t.baseMeasures
  have hw := full k H c.extension.coordinates (adelicAut k τ).toMonoidHom (adelicAut k τ).continuous
    (GroupScheme.affinePointsTarget H (τ).asIso.hom (CommAlgCat.of k (InfiniteAdeleRing k)))
    ((H).continuous_affinePointsTarget _ (τ).asIso.hom)
    (fun v => GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v)))
    (fun v => (H).continuous_affinePointsTarget _ (τ).asIso.hom)
    (infinite_map' (τ).asIso.hom) (fun v => atPlace_map k H (τ).asIso.hom (.inr v))
    (ν := W.localMeasure) t.twistedMeasures
  refine (restricted X (isClosed_normOneSubgroup k G) (MonoidHom.id _) continuous_id
    (MonoidHom.id _) continuous_id (fun _ => rfl) d.rightInvariant mu h'.1 ho).elim fun m hm => ?_
  refine (restricted Y (isClosed_normOneSubgroup k H) (adelicAut k τ).toMonoidHom
    (adelicAut k τ).continuous (normOneAut k τ).toMonoidHom (normOneAut k τ).continuous
    (fun _ => rfl) d'.rightInvariant ν h'.2.1 hw).elim fun m' hm' => ?_
  with_reducible refine ⟨m, m', ?_⟩
  rw [hm, hm']
  exact h'.2.2

end Langlands.BaseChange.Unitary

import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.CompactCoefficient.RestrictedSplitting
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Tensor.UnitaryProof
import Langlands.Representation.Unitary.FiniteIndexOccurrence
import Langlands.Representation.Unitary.Restriction

/-! # Unitarity of admissible metaplectic tensor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u v

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI := (Dᵢ i).topology
    GenuineSmoothRep.{u, u, v} (inl (twistedBlockCocycle B κ H c i)) ε)

/-- The determinant-power tensor form descends through the actual open block quotient,
with the product formula on pure tensors. The descended representation is admissible. -/
theorem coveredLeviBlockPowerTensor_exists_positiveForm
    (ha : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsAdmissible)
    (b : ∀ i, letI := (Dᵢ i).topology; InvariantPositiveForm (π i).obj.representation) :
    letI := D.topology
    let X := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
    X.obj.IsAdmissible ∧ ∃ bT : InvariantPositiveForm X.obj.representation,
      ∀ a a' : ∀ i, letI := (Dᵢ i).topology; (π i).obj,
        bT.inner (PiTensorProduct.tprod ℂ a) (PiTensorProduct.tprod ℂ a') =
          ∏ i, (b i).inner (a i) (a' i) := by
  let := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let ρ (i : Fin B.length) := (V i).obj.representation
  have haρ (i : Fin B.length) : IsAdmissible (ρ i) := by
    let K := (determinantPowerOpenSubgroup e he (B.size i)).comap
      (projection (twistedBlockCocycle B κ H c i)) (Dᵢ i).continuous_projection
    exact Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (π i).obj (ha i) K
  let X := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquivContinuous B e σ D
  let q := j.toMonoidHom.comp p.projection
  have hq := localAmbientPowerPresentation_isOpenQuotientMap B e κ H c σ m hexp he D Dᵢ hB
  have hqs : Function.Surjective q := j.surjective.comp p.surjective
  have hX : X.obj.representation.comp q = FiniteTensor.external ρ := by
    apply MonoidHom.ext
    exact coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V
  have hXa : X.obj.IsAdmissible := by
    apply (isAdmissible_comp_iff_of_open_surjective X.obj.representation q
      (j.continuous.comp hq.continuous) (j.toHomeomorph.isOpenMap.comp hq.isOpenMap) hqs).mp
    rw [hX]
    exact FiniteTensor.isAdmissible_external ρ haρ
  let b₀ (i : Fin B.length) : InvariantPositiveForm (ρ i) :=
    (b i).comp (powerFactorPreimage B e κ H c i).subtype
  obtain ⟨bT, hbT⟩ := FiniteTensor.invariantPositiveForm
    (Fin B.length) (fun i => ↥(powerFactorPreimage B e κ H c i)) (fun i => (V i).obj) ρ b₀
  let bX : InvariantPositiveForm X.obj.representation :=
    { toInnerProductCore := bT.toInnerProductCore
      invariant := fun x v w => by
        obtain ⟨g, rfl⟩ := hqs x
        have hg := DFunLike.congr_fun hX g
        change X.obj.representation (q g) = FiniteTensor.external ρ g at hg
        change bT.inner (X.obj.representation (q g) v) (X.obj.representation (q g) w) = bT.inner v w
        rw [hg]
        exact bT.invariant g v w }
  exact ⟨hXa, bX, hbT⟩

/-- The determinant-power tensor of admissible unitary factors is admissible and unitary. -/
theorem coveredLeviBlockPowerTensor_admissible_and_isUnitarizable
    (ha : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsAdmissible)
    (hu : ∀ i, letI := (Dᵢ i).topology; IsUnitarizable (π i).obj.representation) :
    letI := D.topology
    let X := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
    X.obj.IsAdmissible ∧ IsUnitarizable X.obj.representation := by
  obtain ⟨haX, bX, _⟩ :=
    coveredLeviBlockPowerTensor_exists_positiveForm B e σ he D ε κ H c m hexp Dᵢ hB π ha
      (fun i => Classical.choice (hu i))
  exact ⟨haX, ⟨bX⟩⟩

/-- An irreducible realization of the metaplectic tensor product of admissible unitary
factors is admissible and unitary on the actual covered Levi. -/
theorem IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable
    (ha : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsAdmissible)
    (hu : ∀ i, letI := (Dᵢ i).topology; IsUnitarizable (π i).obj.representation) :
    letI := D.topology
    ∀ (ω : Subgroup.center σ.Extension →* ℂˣ)
      (τ : GenuineSmoothRep.{u, u, v} (leviPreimageCoefficientInclusion B σ) ε),
      IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ →
      τ.obj.IsAdmissible ∧ IsUnitarizable τ.obj.representation := by
  let := D.topology
  let := D.isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro ω τ hτ
  obtain ⟨hi, _, f, v, hv⟩ := hτ
  obtain ⟨hXa, hXu⟩ :=
    coveredLeviBlockPowerTensor_admissible_and_isUnitarizable B e σ he D ε κ H c m hexp Dᵢ hB π ha hu
  have hM : IsClosed (leviPreimage B σ : Set σ.Extension) :=
    (B.isClosed_leviSubgroup F).preimage D.continuous_projection
  let : LocallyCompactSpace (leviPreimage B σ) := hM.locallyCompactSpace
  let : NonarchimedeanGroup (leviPreimage B σ) := subgroupNonarchimedean _
  let N := coveredLeviPowerOpenSubgroup B e σ he D
  let : N.toSubgroup.FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  let : N.toSubgroup.Normal := inferInstanceAs (coveredLeviPowerSubgroup B e σ).Normal
  exact admissible_and_isUnitarizable_of_finiteIndex_occurrence N _ τ.obj.representation
    (RestrictedSplitting.compact_cofinal N) hXa hXu hi (SmoothRep.hom f) v hv

end Langlands.KazhdanPatterson

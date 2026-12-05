import Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing
import Langlands.TraceFormula.LeftQuotientUnipotentVanishing

/-! # Vanishing of integrals over a two-block centralizer quotient

At a regular element of a two-block Levi subgroup, an integrable function on the
centralizer quotient has integral zero when each of its integrals along the unipotent
radical vanishes. The orbital case is `twoBlockConstantTermOrbitalVanishing` (module
`Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing`). -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section TwoBlock

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {n : ℕ}

variable [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [SecondCountableTopology (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

local notation "G" => GeneralLinear n F

/-- At a regular two-block Levi element, an integrable function on the centralizer
quotient vanishes on integration if each of its unipotent fiber integrals vanishes. -/
theorem integral_leftQuotient_eq_zero_of_integrable_twoBlock
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {B : BlockShape n} (hB : B.length = 2) (m : B.Levi F)
    (hm : Pairwise fun i j => IsCoprime (m i).val.charpoly (m j).val.charpoly)
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure (glCentralizer (B.leviEmbedding F m))) [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer (B.leviEmbedding F m))))
    (hν : IsCompatible (glCentralizer (B.leviEmbedding F m)) μG μH ν)
    (a : LeftQuotient (glCentralizer (B.leviEmbedding F m)) → ℂ)
    (ha : Measurable (a ∘ leftQuotientMap (glCentralizer (B.leviEmbedding F m))))
    (hInt : Integrable a ν)
    (hcusp : ∀ (μ : Measure (B.unipotentSubgroup F)), μ.IsHaarMeasure →
      ∀ x : G, ∫ u : B.unipotentSubgroup F,
        a (leftQuotientMap (glCentralizer (B.leviEmbedding F m)) (u.val * x)) ∂μ = 0) :
    ∫ q, a q ∂ν = 0 := by
  let θ := MonoidHom.id G
  let γ := B.leviEmbedding F m
  let U := B.unipotentSubgroup F
  have hU : IsClosed (U : Set G) := B.isClosed_unipotentSubgroup F
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let μU : Measure U := Measure.haar
  have : μU.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : μU.IsMulRightInvariant := by
    constructor
    intro u
    have hmul : (· * u) = (u * ·) := funext fun v =>
      Subtype.ext (B.mul_comm_of_mem_unipotentSubgroup hB v.property u.property)
    rw [hmul, map_mul_left_eq_self]
  refine integral_leftQuotient_eq_zero_of_unipotent (glCentralizer γ)
    (isClosed_twistedCentralizer θ continuous_id γ) μG μH ν hν K hK U hU μU ?_ ?_ a ha hInt
    (hcusp μU inferInstance)
  · intro t ht u hu
    have hN := B.leviSubgroup_le_normalizer_unipotentSubgroup F
      (glCentralizer_le_leviSubgroup B m hm ht)
    exact (Subgroup.mem_normalizer_iff.1 hN u).1 hu
  · exact exists_isCompact_glCentralizer_mem_unipotent_mul B m hm

end TwoBlock

end Langlands.BaseChange

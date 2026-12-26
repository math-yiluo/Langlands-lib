import Langlands.Endoscopy.LieKernel.WeylCartanFacts
import Langlands.Endoscopy.LieKernel.WeylSplit
import Langlands.Endoscopy.LieKernel.CartanExponentialProof

/-! # The toral constant of a normalization depends only on the Cartan -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.WeylDensity

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
open scoped Langlands.Endoscopy.LieKernel.Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CharZero F] in
/-- Two comparisons of the exponential graph on a subspace `S` of the Lie algebra with a closed
subgroup `T`, for multiples `b₁ • D S` and `b₂ • D S` of one Haar measure and for subgroup
measures with the same image in `G(F)`, have the same constant. The subspaces and the subgroups
are given twice, with equalities, so that the statement applies to the Cartans and tori of two
points with the same Cartan. -/
theorem eq_of_exponential (D : ∀ S : Submodule F (Space G), Measure S)
    {S₁ S₂ : Submodule F (Space G)} {T₁ T₂ : Subgroup (rationalPoints G)}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (hTm : MeasurableSet (T₁ : Set (rationalPoints G)))
    (hD : (D S₁).IsAddHaarMeasure) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {μ₁ : Measure T₁} {μ₂ : Measure T₂} (hμ : μ₁.map Subtype.val = μ₂.map Subtype.val)
    (h₁ : ∃ U : Set S₁, IsOpen U ∧ 0 ∈ U ∧ ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      (ENNReal.ofReal b₁ • D S₁) W = μ₁ {t | ∃ V ∈ W, IsLieExponential G V.val t.val})
    (h₂ : ∃ U : Set S₂, IsOpen U ∧ 0 ∈ U ∧ ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      (ENNReal.ofReal b₂ • D S₂) W = μ₂ {t | ∃ V ∈ W, IsLieExponential G V.val t.val}) :
    b₁ = b₂ := by
  subst hS hT
  have hμ' : μ₁ = μ₂ := (MeasurableEmbedding.subtype_coe hTm).map_injective hμ
  subst hμ'
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : HarmonicAnalysis.IsFiniteDimensionalOverLocalField F S₁ :=
    ⟨inferInstance, inferInstance⟩
  have : LocallyCompactSpace S₁ :=
    HarmonicAnalysis.IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  obtain ⟨U₁, hU₁, h0₁, hW₁⟩ := h₁
  obtain ⟨U₂, hU₂, h0₂, hW₂⟩ := h₂
  obtain ⟨W, hW, h0W, hWU₁, hWU₂, hpos⟩ :=
    CartanExponentialProof.exists_small hU₁ hU₂ h0₁ h0₂
  obtain ⟨hne, hfin⟩ := hpos (D S₁) hD
  have h := (hW₁ W hWU₁ hW h0W).trans (hW₂ W hWU₂ hW h0W).symm
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [mul_comm _ (D S₁ W), mul_comm _ (D S₁ W)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff hb₁.le hb₂.le).mp ((ENNReal.mul_right_inj hne hfin).mp h)

/-- The self-dual measure of the Cartan of a regular point, for the restriction of the invariant
pairing, is a Haar measure: the restricted pairing is symmetric and nondegenerate. -/
theorem isAddHaarMeasure_dZ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) {x : Space G}
    (hx : Regular G x) : (P.dZ x).IsAddHaarMeasure := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : HarmonicAnalysis.IsFiniteDimensionalOverLocalField F (Cartan G x) :=
    ⟨inferInstance, inferInstance⟩
  have : SecondCountableTopology (Cartan G x) :=
    HarmonicAnalysis.secondCountableTopology_of_finiteDimensional F _
  have : LocallyCompactSpace (Cartan G x) :=
    HarmonicAnalysis.IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  have : IsTopologicalAddGroup (Cartan G x) := IsModuleTopology.isTopologicalAddGroup F _
  exact HarmonicAnalysis.isAddHaarMeasure_selfDualMeasure
    (HarmonicAnalysis.UnitConjugation.isSelfDualBicharacter_pairingCharacter ψ
      (WeylSplit.isSymm_restrict P.pairing.symmetric _)
      (WeylSplit.nondegenerate_restrict P.pairing.symmetric P.pairing.nonsingular
        (WeylCartanFacts.isCompl_cartan_range hx) fun v hv w hw => by
          obtain ⟨u, rfl⟩ := hw
          exact WeylCartanFacts.form_cartan_bracket hx P.pairing hv u))

/-- Two regular points with the same Cartan have the same toral constant `b` in every
normalization, provided the torus measures are coherent. -/
theorem b_eq_of_cartan_eq {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization)
    (hcoh : CoherentMeasures G P.dg P.measures) {x z : Space G} (hx : Regular G x)
    (hz : Regular G z) (hc : Cartan G z = Cartan G x) : N.b z = N.b x := by
  have ht : torus G z = torus G x := (WeylCartanFacts.cartan_eq_iff_torus_eq hx hz).mp hc
  have h1 : SendsTorus G x z 1 := fun t => by rw [one_mul, inv_one, mul_one, ht]
  have hmap := hcoh x z hx hz 1 h1
  simp only [one_mul, inv_one, mul_one] at hmap
  obtain ⟨Uz, hUz, h0z, -, hWz⟩ := N.toral z hz
  obtain ⟨Ux, hUx, h0x, -, hWx⟩ := N.toral x hx
  exact eq_of_exponential
    (fun S => HarmonicAnalysis.selfDualMeasure fun v w : S => ψ.complex (P.pairing.form v.val w.val))
    hc ht (P.measures z hz).closed.measurableSet (isAddHaarMeasure_dZ P hz)
    (N.toralPositive z hz) (N.toralPositive x hx) hmap.symm
    ⟨Uz, hUz, h0z, hWz⟩ ⟨Ux, hUx, h0x, hWx⟩

end Langlands.Endoscopy.LieKernel.WeylDensity

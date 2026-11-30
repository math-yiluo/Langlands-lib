import Langlands.Representation.Plancherel.DynamicOppositeConjugateDomain
import Langlands.Representation.Plancherel.DynamicOppositeContragredientScalarProof
import Langlands.Representation.Plancherel.DiscreteSeriesOrbitSymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetryProof

/-! # Conjugate transport of convergence domains and the contragredient scalar -/

noncomputable section

set_option maxRecDepth 2048

universe u uG uV uW uX

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

/-! ### Weak integrals along a conjugate equivalence -/

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

variable {X : Type uX} [MeasurableSpace X] {G : Type uG} [Group G] [TopologicalSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {mX : Measure X}

/-- A smooth functional `ℓ` on `σ`, pulled back along an equivalence `E : ρ̄ ≅ σ`, gives the
smooth functional `v ↦ conj ℓ(E v)` on `ρ`. -/
def conjEquivDual (E : (ConjSpace.rep ρ).Equiv σ) (ℓ : SmoothDual σ) : SmoothDual ρ :=
  ⟨{ toFun := fun v => conj (ℓ.val (E (ConjSpace.equiv V v)))
     map_add' := fun v w => by simp only [map_add]
     map_smul' := fun c v => by
       simp only [map_smulₛₗ, smul_eq_mul, map_mul, Complex.conj_conj,
         RingHom.id_apply] }, by
    obtain ⟨L, hL⟩ := ℓ.property
    refine ⟨L, fun m => ?_⟩
    apply LinearMap.ext
    intro v
    change conj (ℓ.val (E (ConjSpace.equiv V (ρ ((m : G)⁻¹) v)))) =
      conj (ℓ.val (E (ConjSpace.equiv V v)))
    have hE : E (ConjSpace.equiv V (ρ ((m : G)⁻¹) v)) = σ ((m : G)⁻¹) (E (ConjSpace.equiv V v)) :=
      Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap (m : G)⁻¹
        (ConjSpace.equiv V v)
    rw [hE]
    have hfix := congrArg (fun φ : Module.Dual ℂ W => φ (E (ConjSpace.equiv V v))) (hL m)
    exact congrArg conj hfix⟩

theorem conjEquivDual_apply (E : (ConjSpace.rep ρ).Equiv σ) (ℓ : SmoothDual σ) (v : V) :
    (conjEquivDual E ℓ).val v = conj (ℓ.val (E (ConjSpace.equiv V v))) := rfl

/-- A weak integral is carried along an equivalence `E : ρ̄ ≅ σ`. -/
theorem HasIntegral.conjEquiv (E : (ConjSpace.rep ρ).Equiv σ) {f : X → V} {v : V}
    (hf : HasIntegral ρ mX f v) :
    HasIntegral σ mX (fun x => E (ConjSpace.equiv V (f x))) (E (ConjSpace.equiv V v)) := by
  intro ℓ
  obtain ⟨hi, hv⟩ := hf (conjEquivDual E ℓ)
  have hpt : ∀ y : V, ℓ.val (E (ConjSpace.equiv V y)) = conj ((conjEquivDual E ℓ).val y) := by
    intro y
    rw [conjEquivDual_apply, Complex.conj_conj]
  simp only [hpt]
  refine ⟨?_, ?_⟩
  · exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi).congr
      (ae_of_all _ fun x => rfl)
  · rw [integral_conj, hv]

end Langlands.HarmonicAnalysis.SmoothWeakIntegral

/-! ### Conjugate transport of the full convergence domain -/

namespace Langlands.Plancherel.StandardIntertwining

open Aubert.General Induction HarmonicAnalysis.SmoothWeakIntegral

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) (U' : Subgroup G)

/-- An equivalence `Ā ≅ B` gives `conj(A ⊗ χ) ≅ B ⊗ χ̄`. -/
def conjTwistEquiv {A : SmoothRep.{0, uG, uV} ℂ M} {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    {χ₁ χ₂ : M →* ℂˣ} (hχ₁ : IsOpen (χ₁.ker : Set M)) (hχ₂ : IsOpen (χ₂.ker : Set M))
    (hχ : ∀ m, ((χ₂ m : ℂˣ) : ℂ) = conj ((χ₁ m : ℂˣ) : ℂ)) :
    (ConjSpace.rep (A.twist χ₁ hχ₁).representation).Equiv (B.twist χ₂ hχ₂).representation :=
  Representation.Equiv.mk E.toLinearEquiv fun m => LinearMap.ext fun v => by
    change E.toLinearEquiv (ConjSpace.equiv A (((χ₁ m : ℂˣ) : ℂ) •
        A.representation m ((ConjSpace.equiv A).symm v))) =
      ((χ₂ m : ℂˣ) : ℂ) • B.representation m (E.toLinearEquiv v)
    rw [map_smulₛₗ, map_smul, hχ]
    exact congrArg _ (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap m v)

/-- An equivalence `Ā ≅ B` gives an equivalence between the conjugate of the Levi-inflated
inducing representation of `A` and that of `B`; the half modulus is real. -/
def conjLeviInflatedEquiv {A : SmoothRep.{0, uG, uV} ℂ M} {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation) :
    (ConjSpace.rep (leviInflatedInducingRepresentation h hU A)).Equiv
      (leviInflatedInducingRepresentation h hU B) :=
  Representation.Equiv.mk E.toLinearEquiv fun q => LinearMap.ext fun v => by
    have hreal :
        conj ((HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer (h.projection q) :
          ℂˣ) : ℂ) =
          ((HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer (h.projection q) :
            ℂˣ) : ℂ) := by
      simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
        Complex.conj_ofReal]
    change E.toLinearEquiv (ConjSpace.equiv A
        (((HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer (h.projection q) :
          ℂˣ) : ℂ) • A.representation (h.projection q) ((ConjSpace.equiv A).symm v))) =
      ((HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer (h.projection q) :
          ℂˣ) : ℂ) • B.representation (h.projection q) (E.toLinearEquiv v)
    rw [map_smulₛₗ, map_smul, hreal]
    exact congrArg _ (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap
      (h.projection q) v)

/-- The conjugate of the Levi-normalized induction of `A` is the Levi-normalized induction of
`B` when `Ā ≅ B`. -/
def conjLeviInductionEquiv {A : SmoothRep.{0, uG, uV} ℂ M} {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation) :
    (ConjSpace.rep ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj
      A).representation).Equiv
      ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj B).representation :=
  (Induction.conjSmoothInducedEquiv P (leviInflatedInducingRepresentation h hU A)).trans
    (Induction.smoothInducedEquiv P (conjLeviInflatedEquiv h hU E))

theorem conjLeviInductionEquiv_eval {A : SmoothRep.{0, uG, uV} ℂ M}
    {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    (f : (DynamicNormalization.leviTwistedInductionFunctor h hU).obj A) (x : G) :
    eval P (leviInflatedInducingRepresentation h hU B)
        (conjLeviInductionEquiv h hU E (ConjSpace.equiv _ f)) x =
      E (ConjSpace.equiv A (eval P (leviInflatedInducingRepresentation h hU A) f x)) := rfl

variable [MeasurableSpace (QuotientSpace (U := U) U')]
  (ν : Measure (QuotientSpace (U := U) U'))

/-- Full convergence of the standard integral transfers from `A` to `B` when `Ā ≅ B`. -/
theorem domain_eq_top_of_conjEquiv {A : SmoothRep.{0, uG, uV} ℂ M}
    {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    (hfull : domain h hU U' A ν = ⊤) :
    domain h hU U' B ν = ⊤ := by
  apply top_unique
  intro f' _
  let Φ := conjLeviInductionEquiv h hU E
  let f : (DynamicNormalization.leviTwistedInductionFunctor h hU).obj A :=
    (ConjSpace.equiv _).symm (Φ.symm f')
  have hf : f ∈ domain h hU U' A ν := by
    rw [hfull]
    exact Submodule.mem_top
  obtain ⟨Jf, hJ⟩ := (mem_domain h hU U' A ν f).mp hf
  have hf' : f' = Φ (ConjSpace.equiv _ f) := by
    simp only [f, LinearEquiv.apply_symm_apply, Representation.Equiv.apply_symm_apply]
  refine (mem_domain h hU U' B ν f').mpr
    ⟨fun g => E (ConjSpace.equiv A (Jf g)), fun g => ?_⟩
  have heq : integrand h hU U' B g f' =
      fun q => E (ConjSpace.equiv A (integrand h hU U' A g f q)) := by
    funext q
    induction q using Quotient.inductionOn with
    | h u' =>
      rw [integrand_mk, integrand_mk, hf']
      exact conjLeviInductionEquiv_eval h hU E f _
  rw [heq]
  exact HasIntegral.conjEquiv E (hJ g)

/-- Full convergence of the twisted standard integral transfers from `A ⊗ χ` to `B ⊗ χ̄`
when `Ā ≅ B`. -/
theorem domain_twist_eq_top_of_conjEquiv {A : SmoothRep.{0, uG, uV} ℂ M}
    {B : SmoothRep.{0, uG, uW} ℂ M}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    {χ₁ χ₂ : M →* ℂˣ} (hχ₁ : IsOpen (χ₁.ker : Set M)) (hχ₂ : IsOpen (χ₂.ker : Set M))
    (hχ : ∀ m, ((χ₂ m : ℂˣ) : ℂ) = conj ((χ₁ m : ℂˣ) : ℂ))
    (hfull : domain h hU U' (A.twist χ₁ hχ₁) ν = ⊤) :
    domain h hU U' (B.twist χ₂ hχ₂) ν = ⊤ :=
  domain_eq_top_of_conjEquiv h hU U' ν (conjTwistEquiv E hχ₁ hχ₂ hχ) hfull

end Langlands.Plancherel.StandardIntertwining

/-! ### The actual dynamic opposite domains -/

namespace Langlands.Plancherel.DynamicOppositeContragredientDomain

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction DynamicOppositeHermitianAdjunctionProof
open DynamicOppositeConjugateDomain

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace6
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace6

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))

local instance contragredientDomainLeviMeasurable : MeasurableSpace (levi χ) := borel _

local instance contragredientDomainLeviBorel : BorelSpace (levi χ) := ⟨rfl⟩

local instance contragredientDomainLeviLocallyCompact : LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace

local instance contragredientDomainOppositeRadicalLocallyCompact :
    LocallyCompactSpace (oppositeRadical χ) :=
  (oppositeRadical_isClosed χ).locallyCompactSpace

local instance contragredientDomainLeviSecondCountable : SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))

local instance contragredientDomainRadicalLocallyCompact :
    LocallyCompactSpace (radical χ) :=
  (radical_isClosed χ).locallyCompactSpace

local instance contragredientDomainRadicalSecondCountable :
    SecondCountableTopology (radical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical χ : Set (RationalPoint F G.X))

local instance contragredientDomainOppositeRadicalSecondCountable :
    SecondCountableTopology (oppositeRadical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (oppositeRadical χ : Set (RationalPoint F G.X))

/-- The forward full domain is carried to the conjugate parameter when `Ā ≅ B`. -/
theorem forwardFullDomainRegion_of_conjEquiv
    {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    {z w : unramifiedCharacters (normCharacters χ)}
    (hzw : ∀ m, (((parameterTransport χ w).val m : ℂˣ) : ℂ) =
      conj (((parameterTransport χ z).val m : ℂˣ) : ℂ))
    (hz : z ∈ forwardFullDomainRegion χ K hK A) :
    w ∈ forwardFullDomainRegion χ K hK B :=
  domain_twist_eq_top_of_conjEquiv (decomposition χ) (radical_isClosed χ) (oppositeRadical χ)
    (forwardQuotientMeasure χ K hK) E _ _ hzw hz

/-- The reverse full domain is carried to the conjugate parameter when `Ā ≅ B`. -/
theorem reverseFullDomainRegion_of_conjEquiv
    {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)}
    (E : (ConjSpace.rep A.representation).Equiv B.representation)
    {z w : unramifiedCharacters (normCharacters χ)}
    (hzw : ∀ m, (((parameterTransport χ w).val m : ℂˣ) : ℂ) =
      conj (((parameterTransport χ z).val m : ℂˣ) : ℂ))
    (hz : z ∈ reverseFullDomainRegion χ K hK A) :
    w ∈ reverseFullDomainRegion χ K hK B :=
  domain_twist_eq_top_of_conjEquiv (oppositeDecomposition χ) (oppositeRadical_isClosed χ)
    (radical χ) (reverseQuotientMeasure χ K hK) E _ _ hzw hz

/-- The actual reverse full convergence domain is carried into the forward full domain by
conjugate inversion, for every admissible unitary coefficient representation. -/
theorem mem_forwardFullDomainRegion_of_reverse
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (hPK : ∀ g : RationalPoint F G.X,
      ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK : ∀ g : RationalPoint F G.X,
      ∃ p : oppositeParabolic χ, ∃ k : K,
        g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    (z : unramifiedCharacters (normCharacters χ))
    (hz : z ∈ reverseFullDomainRegion χ K hK A) :
    unramifiedConjInv (normCharacters χ) z ∈ forwardFullDomainRegion χ K hK A := by
  have hMr : (subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (levi_modularCharacter_eq_one χ hG) _
  exact domain_eq_top_of_forward (oppositeDecomposition χ) (oppositeRadical_isClosed χ)
    (decomposition χ) (radical_isClosed χ) b
    (χ₁ := (parameterTransport χ z).val.toMonoidHom)
    (χ₂ := (parameterTransport χ (unramifiedConjInv (normCharacters χ) z)).val.toMonoidHom)
    (hχ₁ := unramifiedCharacter_isOpen_ker _ _) (hχ₂ := unramifiedCharacter_isOpen_ker _ _)
    ((inf_comm _ _).trans (radical_inf_oppositeRadical χ)) K hK hOppK hPK
    (oppositeParabolic_isClosed χ) (parabolic_isClosed χ)
    (oppositeProjection_continuous χ) (projection_continuous χ)
    (fun m =>
      RationalPointFamily.dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus
        hRefl hCST hG χ (oppositeRadical χ) (levi χ) (radical χ) rfl rfl rfl
        (oppositeRadical_isClosed χ) (radical_isClosed χ)
        (oppositeDecomposition χ).levi_le_normalizer (decomposition χ).levi_le_normalizer m)
    (conj_parameterTransport_mul_conjInv χ z)
    (compactOpenCofinal_of_nonarchimedean (levi χ)) hA
    (μM := subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ))
    (μU := oppositeRadicalHaar χ K hK) (μU' := radicalHaar χ K hK)
    (μI := reverseIntersectionHaar χ K hK)
    (sourceIntersectionHaar_univ K hK _ _ _ _
      ((inf_comm _ _).trans (radical_inf_oppositeRadical χ)))
    (μI' := forwardIntersectionHaar χ K hK)
    (sourceIntersectionHaar_univ K hK _ _ _ _ (radical_inf_oppositeRadical χ))
    (reverseQuotientMeasure_isCompatible χ K hK) (forwardQuotientMeasure_isCompatible χ K hK)
    («μ» := RankinSelberg.normalizedCompactOpenHaar K hK)
    (levi_isClosed χ) (conditionalSquaredModulus χ hRefl hCST hG) hz

omit [LocallyOfFiniteType G.X.hom] in
/-- After transport to the Levi, the inverse parameter is the conjugate of the
conjugate-inverse parameter. -/
theorem parameterTransport_inv_eq_conj_conjInv
    (z : unramifiedCharacters (normCharacters χ)) (m : levi χ) :
    (((parameterTransport χ z⁻¹).val m : ℂˣ) : ℂ) =
      conj (((parameterTransport χ (unramifiedConjInv (normCharacters χ) z)).val m : ℂˣ) : ℂ) := by
  have h := congrArg conj (conj_parameterTransport_mul_conjInv χ z m)
  rw [map_mul, Complex.conj_conj, map_one] at h
  rw [map_inv]
  change ((((parameterTransport χ z).val m)⁻¹ : ℂˣ) : ℂ) = _
  rw [Units.val_inv_eq_inv_val]
  exact (eq_inv_of_mul_eq_one_right h).symm

variable (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
  (b : InvariantPositiveForm A.representation)

include hRefl hCST hG hPK hOppK hA b in
/-- For a unitary admissible `A`, inversion carries the forward full domain of `A` into the
reverse full domain of the smooth contragredient. -/
theorem inv_mem_reverseFullDomainRegion_contragredient
    {z : unramifiedCharacters (normCharacters χ)}
    (hz : z ∈ forwardFullDomainRegion χ K hK A) :
    z⁻¹ ∈ reverseFullDomainRegion χ K hK A.contragredient :=
  reverseFullDomainRegion_of_conjEquiv χ K hK
    (conjEquivSmoothContragredient (compactOpenCofinal_of_nonarchimedean (levi χ)) b hA)
    (parameterTransport_inv_eq_conj_conjInv χ z)
    (mem_reverseFullDomainRegion_of_forward χ hRefl hCST hG K hK hPK hOppK A hA b z hz)

include hRefl hCST hG hPK hOppK hA b in
/-- For a unitary admissible `A`, inversion carries the reverse full domain of `A` into the
forward full domain of the smooth contragredient. -/
theorem inv_mem_forwardFullDomainRegion_contragredient
    {z : unramifiedCharacters (normCharacters χ)}
    (hz : z ∈ reverseFullDomainRegion χ K hK A) :
    z⁻¹ ∈ forwardFullDomainRegion χ K hK A.contragredient :=
  forwardFullDomainRegion_of_conjEquiv χ K hK
    (conjEquivSmoothContragredient (compactOpenCofinal_of_nonarchimedean (levi χ)) b hA)
    (parameterTransport_inv_eq_conj_conjInv χ z)
    (mem_forwardFullDomainRegion_of_reverse χ K hK hRefl hCST hG hPK hOppK A hA b z hz)

include hRefl hCST hG hPK hOppK hA b in
/-- **Contragredient scalar for unitary coefficients.** For an admissible `A` with an invariant
positive definite form, the canonical scalar of the smooth contragredient is the pullback of the
canonical scalar of `A` along inversion of the parameter, for any continuation data, convergence
sets and irreducibility loci on the two sides. -/
theorem conditionalCanonicalRationalScalar_contragredient
    (hKsplit : ∀ p : parabolic χ, (p : RationalPoint F G.X) ∈ K →
      ((decomposition χ).projection p : RationalPoint F G.X) ∈ K)
    (hOppKsplit : ∀ p : oppositeParabolic χ, (p : RationalPoint F G.X) ∈ K →
      ((oppositeDecomposition χ).projection p : RationalPoint F G.X) ∈ K)
    (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (q : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DForward DReverse : Set (unramifiedCharacters (normCharacters χ))}
    (hDForward : IsOpen DForward) (hneForward : DForward.Nonempty)
    (hDForwardΩ : DForward ⊆ forwardFullDomainRegion χ K hK A)
    (hDReverse : IsOpen DReverse) (hneReverse : DReverse.Nonempty)
    (hDReverseΩ : DReverse ⊆ reverseFullDomainRegion χ K hK A)
    {D : Set (unramifiedCharacters (normCharacters χ))}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hi : ∀ z ∈ D,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
    (p' : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
    (q' : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
    {DForward' DReverse' : Set (unramifiedCharacters (normCharacters χ))}
    (hDForward' : IsOpen DForward') (hneForward' : DForward'.Nonempty)
    (hDForwardΩ' : DForward' ⊆ forwardFullDomainRegion χ K hK A.contragredient)
    (hDReverse' : IsOpen DReverse') (hneReverse' : DReverse'.Nonempty)
    (hDReverseΩ' : DReverse' ⊆ reverseFullDomainRegion χ K hK A.contragredient)
    {D' : Set (unramifiedCharacters (normCharacters χ))}
    (hD' : IsOpen D') (hne' : D'.Nonempty)
    (hi' : ∀ z ∈ D',
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A.contragredient).IsIrreducible) :
    conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A.contragredient
        p' q' hneForward' hDForwardΩ' hneReverse' hDReverseΩ' hne' hi' =
      rationalUnramifiedFunctionFieldInversion (parameterScheme χ)
        (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi) :=
  conditionalDynamicOppositeContragredientScalar χ hRefl hCST hG K hK hPK hOppK hKsplit
    hOppKsplit A p q hDForward hneForward hDForwardΩ hDReverse hneReverse hDReverseΩ hD hne hi
    p' q' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ' hD' hne' hi'
    (fun _ hz => inv_mem_reverseFullDomainRegion_contragredient χ K hK hRefl hCST hG hPK hOppK
      A hA b (hDForwardΩ hz))
    (fun _ hz => inv_mem_forwardFullDomainRegion_contragredient χ K hK hRefl hCST hG hPK hOppK
      A hA b (hDReverseΩ hz))

end Langlands.Plancherel.DynamicOppositeContragredientDomain

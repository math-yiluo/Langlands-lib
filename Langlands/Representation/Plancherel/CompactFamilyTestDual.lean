import Langlands.Representation.Plancherel.ActualCommonLeviIrreducibleAdjunction
import Langlands.Representation.Plancherel.CompactPictureTestPairing
import Langlands.Representation.Plancherel.ActualCommonLeviNonvanishing

/-! # The reverse integral of a test section represents the value at one of the forward integral -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel

open Aubert.General Induction

section TestUniqueness

variable {H : Type u} [Group H] [TopologicalSpace H] {P M U : Subgroup H}
  (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup H)

/-- **Uniqueness of test sections.** Two compact-picture sections that both equal `x` on a
subgroup `Q` of `K` and vanish off `(P ∩ K) Q` are equal: on `(P ∩ K) Q` both are determined by
covariance, `f(p q) = σ(p) x`. -/
theorem compactPicture_eq_of_test (A : SmoothRep.{0, u, uV} ℂ M) (Q : Subgroup K) (x : A)
    (f f' : CompactInductionPicture h K A)
    (hfQ : ∀ q : Q, eval _ _ f q = x) (hf'Q : ∀ q : Q, eval _ _ f' q = x)
    (hf0 : ∀ k : K, k ∉ compactTestSupport P K Q → eval _ _ f k = 0)
    (hf'0 : ∀ k : K, k ∉ compactTestSupport P K Q → eval _ _ f' k = 0) :
    f = f' := by
  refine Subtype.ext (Subtype.ext (funext fun k => ?_))
  change eval _ _ f k = eval _ _ f' k
  by_cases hk : k ∈ compactTestSupport P K Q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hk
    have h1 := eval_covariant (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A) f ⟨p, hp⟩ (q : K)
    have h2 := eval_covariant (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A) f' ⟨p, hp⟩ (q : K)
    exact h1.trans ((congrArg _ ((hfQ ⟨q, hq⟩).trans (hf'Q ⟨q, hq⟩).symm)).trans h2.symm)
  · rw [hf0 k hk, hf'0 k hk]

end TestUniqueness

section PairingInvariance

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {P M U : Subgroup H} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup H) (hK : IsCompact (K : Set H))

/-- The Haar probability `CompactInduction.measure K hK` on a compact open subgroup `K` is also
right invariant: right translation multiplies a Haar measure of `K` by the modular character,
and it preserves the total mass `1`. -/
theorem compactInductionMeasure_isMulRightInvariant :
    (CompactInduction.measure K hK).IsMulRightInvariant := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : BorelSpace K := inferInstanceAs (BorelSpace (K : Subgroup H))
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup H))
  let _ : MeasurableMul K :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  refine ⟨fun g => ?_⟩
  have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul
    (CompactInduction.measure K hK) g
  have hu := congrArg (fun ν : Measure K => ν Set.univ) hmap
  simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [hmap, ENNReal.coe_eq_one.mp hu.symm, one_smul]

/-- **Invariance of the compact pairing.** Right translation by the same `k ∈ K` on both
compact-picture sections preserves the compact pairing. -/
theorem compactPictureDualPairing_compactPictureAction (A : SmoothRep.{0, u, uV} ℂ M) (k : K)
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient) :
    compactPictureDualPairing h K hK A (compactPictureAction h K A k φ)
        (compactPictureAction h K A.contragredient k φ') =
      compactPictureDualPairing h K hK A φ φ' := by
  have := compactInductionMeasure_isMulRightInvariant K hK
  let _ : BorelSpace K := inferInstanceAs (BorelSpace (K : Subgroup H))
  let _ : ContinuousMul K := inferInstanceAs (ContinuousMul (K : Subgroup H))
  let _ : MeasurableMul K :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  unfold compactPictureDualPairing
  conv_rhs => rw [← integral_mul_right_eq_self _ k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)

/-- The compact pairing is linear in the dual section. -/
theorem compactPictureDualPairing_smul_right (A : SmoothRep.{0, u, uV} ℂ M) (c : ℂ)
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient) :
    compactPictureDualPairing h K hK A φ (c • φ') = c * compactPictureDualPairing h K hK A φ φ' := by
  unfold compactPictureDualPairing
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  exact LinearMap.map_smul₂ (smoothDualPairing A.representation) c
    (eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient)
      φ' k)
    (eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A) φ k)

end PairingInvariance

end Langlands.Plancherel

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction StandardIntertwining CompactInduction
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviContinuation ActualCommonLeviTensor ActualCommonLeviCompactTensor
open ActualCommonLeviIwasawa DynamicOppositeNonvanishing

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (K : OpenSubgroup (RationalPoint F G.X))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)

local notation "Γ" => RationalPoint F G.X
local notation "h₀" => commonDecomposition χ ψ hψ
local notation "h₁" => commonDecomposition χ ψ' hψ'
local notation "hU₀" => radical_isClosed ψ
local notation "hU₁" => radical_isClosed ψ'
local notation "Norm[" h "," hU "," w "]" => (normalizedInductionFunctor h hU).obj (twistObject χ w A)
local notation "Iw[" P "]" => ∀ g : Γ, ∃ p : P, ∃ k : K, g = (p : Γ) * (k : Γ)

/-- **The reverse integral of a test section.** Write `J` and `Ĵ` for the compact forms of the
forward integral from `P_G(ψ)` to `P_G(ψ')` at `z` and of the reverse integral on the smooth
contragredient at `z⁻¹`. Assume full convergence, the squared-modulus compatibilities,
admissibility of `A ⊗ z` and irreducibility of its two normalized inductions. Let `f̌` be a
compact-picture section of the contragredient for `P_G(ψ')` that equals `x̌` on an open
subgroup `Q` of `K` and vanishes off `(P_G(ψ') ∩ K) Q`. For every compact-picture section `s`
whose image `J s` is right invariant under `Q`, the identity is
`⟨s, Ĵ f̌⟩ = μ_K((P_G(ψ') ∩ K) Q) · x̌((J s)(1))`. -/
theorem compactPictureDualPairing_compactFamily_test [Nontrivial A]
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hψK : Iw[parabolic ψ]) (hψ'K : Iw[parabolic ψ'])
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (hδ' : SquaredModulusCompatibility h₁ hU₁ h₀ hU₀)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (hz' : z.val⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
    (hA : (twistObject χ z.val A).IsAdmissible)
    (hi₀ : (Norm[h₀, hU₀, z.val]).IsIrreducible) (hi₁ : (Norm[h₁, hU₁, z.val]).IsIrreducible)
    (Q : Subgroup K) (hQ : IsOpen (Q : Set K)) (x : SmoothDual A.representation)
    (f : CompactInductionPicture h₁ K A.contragredient)
    (hfQ : ∀ q : Q, eval _ _ f q = x)
    (hf0 : ∀ k : K, k ∉ compactTestSupport (parabolic ψ') K Q → eval _ _ f k = 0)
    (s : CompactInductionPicture h₀ K A)
    (hs : ∀ (q : Q) (k : K),
      eval _ _ (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z s) (k * q) =
        eval _ _ (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z s) k) :
    compactPictureDualPairing h₀ K hK A s
        (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient ⟨z.val⁻¹, hz'⟩ f) =
      ((CompactInduction.measure K hK (compactTestSupport (parabolic ψ') K Q)).toReal : ℂ) *
        smoothDualPairing A.representation x
          (eval _ _ (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z s) 1) :=
  (compactFamily_adjunction_of_irreducible χ A K ψ hψ ψ' hψ' hG hK hψK hψ'K hδ hδ' z hz' hA
      hi₀ hi₁ s f).symm.trans
    (compactPictureDualPairing_eq_of_test h₁ K hK A Q hQ _ f x hs hfQ hf0)

section TestVector

local notation "τ[" z "]" => A.twist (parameterTransport χ z).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ z))

/-- The compact picture of the test vector `sourceTestVector` of `P_G(ψ)` on a compact open
subgroup `Q` takes the value `v` on `Q ∩ K`. -/
theorem compactEquiv_sourceTestVector_eval_of_mem (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set Γ)) (hψK : Iw[parabolic ψ])
    (z : unramifiedCharacters (normCharacters χ))
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ)) (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU₀ τ[z])
      (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup)
    (q : Q.toSubgroup.subgroupOf K.toSubgroup) :
    eval _ _ (compactEquiv χ hG K hK ψ hψ hψK z A (sourceTestVector h₀ hU₀ τ[z] Q hQ v hv))
      (q : K) = v := by
  have h1 := sourceTestVector_eval_mul h₀ hU₀ τ[z] Q hQ v hv 1 ⟨((q : K) : Γ), q.property⟩
  rw [OneMemClass.coe_one, one_mul, map_one] at h1
  exact h1

/-- The compact picture of the test vector `sourceTestVector` of `P_G(ψ)` on a compact open
subgroup `Q ≤ K` vanishes off `(P_G(ψ) ∩ K) Q`. -/
theorem compactEquiv_sourceTestVector_eval_eq_zero (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set Γ)) (hψK : Iw[parabolic ψ])
    (z : unramifiedCharacters (normCharacters χ))
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ)) (hQK : Q ≤ K) (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU₀ τ[z])
      (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup)
    (k : K) (hk : k ∉ compactTestSupport (parabolic ψ) K (Q.toSubgroup.subgroupOf K.toSubgroup)) :
    eval _ _ (compactEquiv χ hG K hK ψ hψ hψK z A (sourceTestVector h₀ hU₀ τ[z] Q hQ v hv))
      k = 0 := by
  refine sourceTestVector_eval_eq_zero h₀ hU₀ τ[z] Q hQ v hv _ ?_
  rintro ⟨p, hp, q, hq, he⟩
  apply hk
  have hqK : q ∈ K := hQK hq
  have he' : (k : Γ) = p * q := he
  have hpK : p ∈ K := by
    have : p = (k : Γ) * q⁻¹ := by rw [he']; group
    rw [this]
    exact K.mul_mem k.property (K.inv_mem hqK)
  exact ⟨⟨p, hpK⟩, hp, ⟨q, hqK⟩, hq, Subtype.ext he'⟩

/-- The standard integral `J_{P_G(ψ')|P_G(ψ)}` of the test vector of `P_G(ψ)` on `Q` is right
invariant under `Q`. -/
theorem pairFamily_sourceTestVector_eval_mul (hK : IsCompact (K : Set Γ))
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ)) (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU₀ τ[z.val])
      (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup) (g : Γ) (k : Q) :
    eval (parabolic ψ') (leviInflatedInducingRepresentation h₁ hU₁ τ[z.val])
        (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z (sourceTestVector h₀ hU₀ τ[z.val] Q hQ v hv))
        (g * (k : Γ)) =
      eval (parabolic ψ') (leviInflatedInducingRepresentation h₁ hU₁ τ[z.val])
        (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z (sourceTestVector h₀ hU₀ τ[z.val] Q hQ v hv)) g :=
  (pairFamily_spec χ K hK ψ hψ ψ' hψ' hδ A z _).eval_mul_sourceTestVector h₀ hU₀ (radical ψ')
    τ[z.val] Q hQ v hv (pairQuotientMeasure K hK ψ ψ') (levi_isClosed χ) g k

/-- **Value at one of the integral of the test vector.** If `Q` has an Iwahori factorization
with respect to `P_G(ψ)` and its opposite, the standard integral of the test vector of
`P_G(ψ)` on `Q` with value `v` has the value `ν(S) v` at `1`, where `S` is the image of
`Q ∩ U_G(ψ')` in `(U_G(ψ) ∩ U_G(ψ')) \ U_G(ψ')` and `ν = pairQuotientMeasure K hK ψ ψ'`. -/
theorem pairFamily_sourceTestVector_eval_one (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set Γ)) (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ))
    (hfac : HasOppositeIwahoriFactorization ψ Q) (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU₀ τ[z.val])
      (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup) :
    eval (parabolic ψ') (leviInflatedInducingRepresentation h₁ hU₁ τ[z.val])
        (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z (sourceTestVector h₀ hU₀ τ[z.val] Q hQ v hv)) 1 =
      ((pairQuotientMeasure K hK ψ ψ' (sourceTestOrbit (radical ψ) (radical ψ') Q)).toReal : ℂ) •
        v :=
  (pairFamily_spec χ K hK ψ hψ ψ' hψ' hδ A z _).eval_one_sourceTestVector h₀ hU₀ (radical ψ')
    τ[z.val] Q hQ v hv (pairQuotientMeasure K hK ψ ψ') (levi_isClosed χ)
    (hasSourceLocalProduct_of_commonCentralizer χ hG ψ hψ ψ' hψ' Q hfac)
    ((pairQuotientMeasure_isCompatible K hK ψ ψ').compactOpenQuotientOrbit_mass
      (targetCompactOpen (radical ψ') Q)
      (targetCompactOpen_isCompact (radical ψ') (radical_isClosed ψ') Q hQ)).2.ne

/-- **Support of the integral of the test vector on a Levi subgroup.** Let `P_b = M_b ⋉ U_b` be a
semidirect decomposition with `U_b ≤ P_G(ψ) ≤ P_b`, and `Ū` a subgroup normalized by `M_b`
with `P_b ∩ Ū = 1`, such that `Q = (Q ∩ P_b)(Q ∩ Ū)`, the projection of `Q ∩ P_b` to `M_b` lies
in `Q`, and `U_G(ψ') ⊆ P_G(ψ) Ū`. Then the standard integral of the test vector of `P_G(ψ)` on
`Q` vanishes at every `m ∈ M_b` outside `(P_G(ψ) ∩ M_b)(Q ∩ M_b)`. -/
theorem pairFamily_sourceTestVector_eval_eq_zero_of_levi (hK : IsCompact (K : Set Γ))
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ)) (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU₀ τ[z.val])
      (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup)
    {Pb Mb Ub Ubar : Subgroup Γ}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : parabolic ψ ≤ Pb) (hUbP : Ub ≤ parabolic ψ)
    (hdisj : ∀ x : Γ, x ∈ Pb → x ∈ Ubar → x = 1)
    (hnorm : ∀ m ∈ Mb, ∀ u ∈ Ubar, m⁻¹ * u * m ∈ Ubar)
    (hQf : ∀ k ∈ Q, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ ∃ k₂ ∈ Q, k₂ ∈ Ubar ∧ k = k₁ * k₂)
    (hQM : ∀ k : Pb, (k : Γ) ∈ Q → ((hb.projection k : Mb) : Γ) ∈ Q)
    (hU' : ∀ x ∈ radical ψ', ∃ n ∈ parabolic ψ, ∃ u ∈ Ubar, x = n * u)
    {m : Γ} (hm : m ∈ Mb)
    (hmQ : ¬ ∃ p ∈ parabolic ψ, p ∈ Mb ∧ ∃ k ∈ Q, k ∈ Mb ∧ m = p * k) :
    eval (parabolic ψ') (leviInflatedInducingRepresentation h₁ hU₁ τ[z.val])
      (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z (sourceTestVector h₀ hU₀ τ[z.val] Q hQ v hv)) m = 0 :=
  (pairFamily_spec χ K hK ψ hψ ψ' hψ' hδ A z _).eval_eq_zero_sourceTestVector_of_levi h₀ hU₀
    (radical ψ') τ[z.val] Q hQ v hv (pairQuotientMeasure K hK ψ ψ') (levi_isClosed χ) hb hPPb
    hUbP hdisj hnorm hQf hQM hU' hm hmQ

end TestVector

section Equivariance

/-- The compact picture intertwines right translation by `k ∈ K` on the twisted induction with
right translation by `k` on the compact picture. -/
theorem compactEquiv_translate (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hψK : Iw[parabolic ψ]) (z : unramifiedCharacters (normCharacters χ)) (k : K)
    (F : UnramifiedLeviInduction h₀ hU₀ (leviNormCharacters χ) (parameterTransport χ z) A) :
    compactEquiv χ hG K hK ψ hψ hψK z A
        ((UnramifiedLeviInduction h₀ hU₀ (leviNormCharacters χ) (parameterTransport χ z)
          A).representation (k : Γ) F) =
      compactPictureAction h₀ K A k (compactEquiv χ hG K hK ψ hψ hψK z A F) :=
  Subtype.ext (Subtype.ext (funext fun _ => rfl))

/-- The compact family is the compact picture of the standard integral applied to the inverse
compact picture. -/
theorem compactFamily_eq_compactEquiv (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hψK : Iw[parabolic ψ]) (hψ'K : Iw[parabolic ψ'])
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A) (f : CompactInductionPicture h₀ K A) :
    compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z f =
      compactEquiv χ hG K hK ψ' hψ' hψ'K z.val A
        (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z
          ((compactEquiv χ hG K hK ψ hψ hψK z.val A).symm f)) :=
  Subtype.ext (Subtype.ext (funext fun _ => rfl))

/-- **The compact family commutes with right translation by `K`.** -/
theorem compactFamily_compactPictureAction (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set Γ)) (hψK : Iw[parabolic ψ]) (hψ'K : Iw[parabolic ψ'])
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A) (k : K) (f : CompactInductionPicture h₀ K A) :
    compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z (compactPictureAction h₀ K A k f) =
      compactPictureAction h₁ K A k (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z f) := by
  have h1 : (compactEquiv χ hG K hK ψ hψ hψK z.val A).symm (compactPictureAction h₀ K A k f) =
      (UnramifiedLeviInduction h₀ hU₀ (leviNormCharacters χ) (parameterTransport χ z.val)
        A).representation (k : Γ) ((compactEquiv χ hG K hK ψ hψ hψK z.val A).symm f) := by
    apply (compactEquiv χ hG K hK ψ hψ hψK z.val A).injective
    rw [LinearEquiv.apply_symm_apply, compactEquiv_translate χ A K ψ hψ hG hK hψK z.val k,
      LinearEquiv.apply_symm_apply]
  rw [compactFamily_eq_compactEquiv χ A K ψ hψ ψ' hψ' hG hK hψK hψ'K hδ z,
    compactFamily_eq_compactEquiv χ A K ψ hψ ψ' hψ' hG hK hψK hψ'K hδ z, h1,
    Representation.IntertwiningMap.isIntertwining]
  exact compactEquiv_translate χ A K ψ' hψ' hG hK hψ'K z.val k _

/-- **Right invariance passes through the compact family.** If a compact-picture section `f` is
right invariant under a subgroup `Q` of `K`, so is its image under the compact family. -/
theorem compactFamily_eval_mul_of_eval_mul (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set Γ)) (hψK : Iw[parabolic ψ]) (hψ'K : Iw[parabolic ψ'])
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A) (Q : Subgroup K)
    (f : CompactInductionPicture h₀ K A)
    (hf : ∀ (q : Q) (k : K), eval _ _ f (k * q) = eval _ _ f k) (q : Q) (k : K) :
    eval _ _ (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z f) (k * q) =
      eval _ _ (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z f) k := by
  have hfix : compactPictureAction h₀ K A (q : K) f = f :=
    Subtype.ext (Subtype.ext (funext fun k' => hf q k'))
  have h := compactFamily_compactPictureAction χ A K ψ hψ ψ' hψ' hG hK hψK hψ'K hδ z q f
  rw [hfix] at h
  exact (congrArg (fun w : CompactInductionPicture h₁ K A => eval _ _ w k) h).symm

end Equivariance

end Langlands.Plancherel.ActualCommonLeviV3

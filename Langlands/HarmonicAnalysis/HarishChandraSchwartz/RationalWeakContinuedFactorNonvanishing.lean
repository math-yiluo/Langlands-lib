import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorJacquet
import Langlands.Representation.Plancherel.ActualCommonLeviNonvanishing
import Langlands.Representation.CompactCoefficient.AdmissibleLifting

/-! # Nonvanishing of the descended continued weak-expansion factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uH uA uB uC uD uE uW

section Generic

variable {H : Type uH} [Monoid H]
  {V₀ : Type uA} {V₁ : Type uB} {V₂ : Type uC} {V₃ : Type uD} {V₄ : Type uE} {V₅ : Type uW}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  [AddCommGroup V₄] [Module ℂ V₄] [AddCommGroup V₅] [Module ℂ V₅]
  {ρ₀ : Representation ℂ H V₀} {ρ₁ : Representation ℂ H V₁} {ρ₂ : Representation ℂ H V₂}
  {ρ₃ : Representation ℂ H V₃} {ρ₄ : Representation ℂ H V₄} {ρ₅ : Representation ℂ H V₅}

/-- Composing a nonzero intertwiner with an injective one on the left keeps it nonzero. -/
theorem intertwiningMap_comp_ne_zero_of_injective (f : ρ₁.IntertwiningMap ρ₂)
    (hf : Function.Injective f) {g : ρ₀.IntertwiningMap ρ₁} (hg : g ≠ 0) : f.comp g ≠ 0 := by
  intro h
  apply hg
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply hf
  exact (DFunLike.congr_fun h v).trans (map_zero f).symm

/-- Composing a nonzero intertwiner with a surjective one on the right keeps it nonzero. -/
theorem intertwiningMap_comp_ne_zero_of_surjective {f : ρ₁.IntertwiningMap ρ₂} (hf : f ≠ 0)
    (g : ρ₀.IntertwiningMap ρ₁) (hg : Function.Surjective g) : f.comp g ≠ 0 := by
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hg w
  exact DFunLike.congr_fun h v

/-- Conjugating a nonzero intertwiner by equivalences of representations keeps it nonzero. -/
theorem equiv_conj_ne_zero (e₀ : ρ₀.Equiv ρ₁) {J : ρ₁.IntertwiningMap ρ₂} (hJ : J ≠ 0)
    (e₁ : ρ₃.Equiv ρ₂) : e₁.symm.toIntertwiningMap.comp (J.comp e₀.toIntertwiningMap) ≠ 0 :=
  intertwiningMap_comp_ne_zero_of_injective _ e₁.symm.injective
    (intertwiningMap_comp_ne_zero_of_surjective hJ _ e₀.surjective)

/-- The shape of the staged intertwiner: an injective map after the inverse of an equivalence,
a nonzero intertwiner and two equivalences. -/
theorem staged_comp_ne_zero (t : ρ₀.Equiv ρ₁) (a : ρ₁.Equiv ρ₂) {J : ρ₂.IntertwiningMap ρ₃}
    (hJ : J ≠ 0) (o : ρ₄.Equiv ρ₃) (S : ρ₄.IntertwiningMap ρ₅) (hS : Function.Injective S) :
    S.comp (o.symm.toIntertwiningMap.comp (J.comp (a.toIntertwiningMap.comp
      t.toIntertwiningMap))) ≠ 0 :=
  intertwiningMap_comp_ne_zero_of_injective _ hS
    (intertwiningMap_comp_ne_zero_of_injective _ o.symm.injective
      (intertwiningMap_comp_ne_zero_of_surjective hJ _ (a.surjective.comp t.surjective)))

omit [AddCommGroup V₀] [Module ℂ V₀] in
/-- If a descended map `JH` has a nonzero value, `q` is surjective, `E` is injective with
`E 0 = 0`, and `E (JH (q v)) = f v` for all `v`, then `f` has a nonzero value. -/
theorem exists_ne_zero_of_descent {Q : Type uB} {W : Type uC} {W' : Type uD} [Zero W] [Zero W']
    (q : V₀ → Q) (hq : Function.Surjective q) (JH : Q → W) (hJH : ∃ x, JH x ≠ 0)
    (E : W → W') (hE : Function.Injective E) (hE0 : E 0 = 0) (f : V₀ → W')
    (hmk : ∀ v, E (JH (q v)) = f v) : ∃ v, f v ≠ 0 := by
  obtain ⟨x, hx⟩ := hJH
  obtain ⟨v, rfl⟩ := hq x
  exact ⟨v, fun h0 => hx (hE (((hmk v).trans h0).trans hE0.symm))⟩

end Generic

section SmoothGeneric

variable {H : Type uH} [Group H] [TopologicalSpace H]

/-- The underlying map of an isomorphism of smooth representations is injective. -/
theorem smoothRep_hom_iso_injective {A B : SmoothRep.{0, uH, uV} ℂ H} (e : A ≅ B) :
    Function.Injective (SmoothRep.hom e.hom) := by
  intro x y hxy
  have h := congrArg (SmoothRep.hom e.inv) hxy
  change SmoothRep.hom (e.hom ≫ e.inv) x = SmoothRep.hom (e.hom ≫ e.inv) y at h
  rwa [e.hom_inv_id] at h

variable [IsTopologicalGroup H]

/-- If compact open subgroups are cofinal, the smooth contragredient of a smooth
representation with nontrivial carrier has a nontrivial carrier. -/
theorem nontrivial_contragredient (hcof : CompactOpenCofinal H) (A : SmoothRep.{0, uH, uV} ℂ H)
    [Nontrivial A] : Nontrivial A.contragredient := by
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  obtain ⟨ℓ, hℓ, hℓv⟩ :=
    CompactSplitting.exists_smooth_functional_ne_zero hcof A.representation A.isSmooth hv
  let l : SmoothDual A.representation := ⟨ℓ, hℓ⟩
  exact ⟨⟨l, 0, fun h => hℓv (congrArg (fun m : SmoothDual A.representation => m.val v) h)⟩⟩

end SmoothGeneric

section FirstAdjointnessGeneric

variable {H : Type uH} [Group H] [TopologicalSpace H]
  [LocallyCompactSpace H] [NonarchimedeanGroup H]
  {P M U : Subgroup H}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set H))
  (hδ : IsUnimodularModulus U hU)
  (A : SmoothRep.{0, uH, uV} ℂ H) (σ : SmoothRep.{0, uH, uW} ℂ M)

/-- Normalized first adjointness sends a nonzero intertwiner into an induced representation to
a nonzero intertwiner on the Jacquet module. -/
theorem firstAdjointness_forward_ne_zero
    {Fm : A.representation.IntertwiningMap
      ((normalizedInductionFunctor h hU).obj σ).representation} (hF : Fm ≠ 0) :
    FirstAdjointness.forward h hU hδ A σ Fm ≠ 0 := fun h0 =>
  hF ((LinearEquiv.map_eq_zero_iff (FirstAdjointness.equiv h hU hδ A σ) (x := Fm)).mp h0)

end FirstAdjointnessGeneric

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance]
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
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I))
  (isClosed_standardUnipotentPoints i ν (rootSet i ν I))
set_option hygiene false in
local notation "d₀" => commonDecomposition ψ θs hθψ
set_option hygiene false in
local notation "d₁" => commonDecomposition ψ ψ rfl
set_option hygiene false in
local notation "u₀" => radical_isClosed θs
set_option hygiene false in
local notation "u₁" => radical_isClosed ψ
set_option hygiene false in
local notation "Bconj(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "SLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₀ u₀).obj (Bconj(B))
set_option hygiene false in
local notation "TLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₁ u₁).obj (Bconj(B))
set_option hygiene false in
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv (decomposition χs) (radical_isClosed χs)
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)

section Descent

variable (B : SmoothRep.{0, u, uV} ℂ M₁)
  {J : (SLevi(B)).representation.IntertwiningMap (TLevi(B)).representation}

/-- The staged intertwiner of a nonzero auxiliary intertwiner is nonzero: apart from the
auxiliary intertwiner it is a composite of equivalences and of the injective induction in
stages. -/
theorem cFactorStagedIntertwinerOfMap_ne_zero (hJ : J ≠ 0) :
    cFactorStagedIntertwinerOfMap hG hi hν I I' hζ n hn α hα B J ≠ 0 :=
  staged_comp_ne_zero _ _ hJ _ _ (smoothRep_hom_iso_injective _)

/-- The Jacquet descent of a nonzero auxiliary intertwiner is nonzero. -/
theorem cFactorJacquetHomOfMap_ne_zero (hJ : J ≠ 0) :
    cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J ≠ 0 :=
  firstAdjointness_forward_ne_zero _ _ _ _ _
    (cFactorStagedIntertwinerOfMap_ne_zero hG hi hν I I' hζ n hn α hα B hJ)

set_option maxHeartbeats 1000000 in
/-- The vector map of a nonzero auxiliary intertwiner is nonzero: some vector of the source
induced representation has a nonzero image. -/
theorem exists_cFactorOfMap_ne_zero (hJ : J ≠ 0) :
    ∃ v : (Source).obj B, cFactorOfMap hG hi hν I I' hζ n hn α hα B J v ≠ 0 :=
  exists_ne_zero_of_descent
    (Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1)
    (Jacquet.Localization.mk_surjective ((Source).obj B).representation (radical θ) 1)
    (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J)
    (DFunLike.ne_iff.mp (cFactorJacquetHomOfMap_ne_zero hG hi hν I I' hζ n hn α hα B hJ))
    (StageChange(B)) (StageChange(B)).injective (map_zero (StageChange(B)))
    (cFactorOfMap hG hi hν I I' hζ n hn α hα B J)
    (cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J)

/-- The vector map of a nonzero auxiliary intertwiner is a nonzero linear map. -/
theorem cFactorOfMap_ne_zero (hJ : J ≠ 0) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B J ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_cFactorOfMap_ne_zero hG hi hν I I' hζ n hn α hα B hJ
  exact fun h0 => hv (LinearMap.congr_fun h0 v)

end Descent

section Continuation

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (B : SmoothRep.{0, u, uV} ℂ M₁)

set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "X" => unramifiedCharacters (fun a => (rationalNormCharacters M₀ a).toMul)
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I)
  (fun a => (rationalNormCharacters M₀ a).toMul)
set_option hygiene false in
local notation "par" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "Bz(" z ")" => B.twist (Φ z).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ z))
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ)

section Regular

variable (p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)))
  (z : X) (hz : par z ∈ p.regularRegion) [Nontrivial B]

/-- At a regular parameter the continued auxiliary intertwiner is nonzero, for a nonzero
inducing representation (the compact test vector of `continuedPair_operator_ne_zero`). -/
theorem cFactorContinuedIntertwiner_ne_zero :
    cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz ≠ 0 := by
  have : Nontrivial (Bconj(B)) := ‹Nontrivial B›
  exact equiv_conj_ne_zero _
    (continuedPair_operator_ne_zero ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)) p ⟨par z, hz⟩) _

/-- **Nonvanishing of the descended continued factor.** At a regular parameter, the continued
factor on the ordinary normalized Jacquet module along the outer parabolic is nonzero. -/
theorem cFactorContinuedJacquetHom_ne_zero :
    cFactorContinuedJacquetHom hG hi hν I I' hζ n hn α hα K hK hPK B p z hz ≠ 0 :=
  cFactorJacquetHomOfMap_ne_zero hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)

/-- At a regular parameter some vector of the twisted source induced representation has a
nonzero image under the continued factor. -/
theorem exists_cFactorOfMap_continued_ne_zero :
    ∃ v : (Source).obj (Bz(z)), cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
      (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) v ≠ 0 :=
  exists_cFactorOfMap_ne_zero hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)

/-- At a regular parameter the continued factor on vectors is a nonzero linear map. -/
theorem cFactorOfMap_continued_ne_zero :
    cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
      (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) ≠ 0 :=
  cFactorOfMap_ne_zero hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)

end Regular

/-- **Nonvanishing of the descended continued factors** (Waldspurger, proof of Proposition
V.1.1, assertion (1), printed p. 289). If the carrier of `B` is nontrivial, then for every
continued pair `p` of the auxiliary standard intertwiner for the conjugate of `B` and every
unramified character `z` whose transported parameter lies in the regular region of `p`, the
continued factor on the ordinary normalized Jacquet module along the outer parabolic is nonzero,
and so is the continued factor on vectors of the twisted source induced representation. -/
def CFactorContinuedNonvanishingStatement : Prop :=
  Nontrivial B →
  ∀ (p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B))) (z : X)
    (hz : par z ∈ p.regularRegion),
    cFactorContinuedJacquetHom hG hi hν I I' hζ n hn α hα K hK hPK B p z hz ≠ 0 ∧
      cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
        (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) ≠ 0

/-- Proof of `CFactorContinuedNonvanishingStatement`. -/
theorem cFactorContinuedNonvanishing :
    CFactorContinuedNonvanishingStatement hG hi hν I I' hζ n hn α hα K hK hPK B :=
  fun _ p z hz =>
    ⟨cFactorContinuedJacquetHom_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz,
      cFactorOfMap_continued_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz⟩

end Continuation

end Langlands.HarishChandraSchwartz.WeakExpansion

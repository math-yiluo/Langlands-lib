import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsJacquet
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorNonvanishing

/-! # The continued factor on the ordinary Jacquet module of the standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor Langlands.Jacquet

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uW

section Generic

variable {H Γ : Type*} [Monoid H] [Monoid Γ] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}

/-- An intertwiner of representations of `Γ` is an intertwiner of their pullbacks along two
pointwise equal monoid homomorphisms `H →* Γ`. -/
def intertwiningPullbackOfEq {f g : H →* Γ} (hfg : ∀ h, f h = g h)
    (S : ρ.IntertwiningMap σ) : Representation.IntertwiningMap (ρ.comp f) (σ.comp g) where
  toLinearMap := S.toLinearMap
  isIntertwining' h := by
    change S.toLinearMap ∘ₗ ρ (f h) = σ (g h) ∘ₗ S.toLinearMap
    rw [← hfg h]
    exact S.isIntertwining' (f h)

@[simp]
theorem intertwiningPullbackOfEq_apply {f g : H →* Γ} (hfg : ∀ h, f h = g h)
    (S : ρ.IntertwiningMap σ) (v : V) : intertwiningPullbackOfEq hfg S v = S v :=
  rfl

/-- An intertwiner of representations of `Γ` is an intertwiner from the pullback along a
composite `H →* H₁ →* Γ` to the pullback along a homomorphism `H →* Γ` agreeing with it
pointwise. -/
def intertwiningPullbackCompOfEq {H₁ : Type*} [Monoid H₁] {k₁ : H₁ →* Γ} {k₂ : H →* H₁}
    {g : H →* Γ} (hfg : ∀ h, k₁ (k₂ h) = g h) (S : ρ.IntertwiningMap σ) :
    Representation.IntertwiningMap ((ρ.comp k₁).comp k₂) (σ.comp g) where
  toLinearMap := S.toLinearMap
  isIntertwining' h := by
    change S.toLinearMap ∘ₗ ρ (k₁ (k₂ h)) = σ (g h) ∘ₗ S.toLinearMap
    rw [← hfg h]
    exact S.isIntertwining' (k₁ (k₂ h))

@[simp]
theorem intertwiningPullbackCompOfEq_apply {H₁ : Type*} [Monoid H₁] {k₁ : H₁ →* Γ}
    {k₂ : H →* H₁} {g : H →* Γ} (hfg : ∀ h, k₁ (k₂ h) = g h) (S : ρ.IntertwiningMap σ)
    (v : V) : intertwiningPullbackCompOfEq hfg S v = S v :=
  rfl

/-- Compose two intertwiners through a map `c` between the codomain of the first and the domain
of the second which is additive, homogeneous and equivariant. -/
def intertwiningCompOfApply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] {ρ₁ : Representation ℂ Γ V₁} {ρ₂ : Representation ℂ Γ V₂}
    (f : ρ.IntertwiningMap ρ₁) (g : ρ₂.IntertwiningMap σ) (c : V₁ → V₂)
    (hadd : ∀ x y, c (x + y) = c x + c y) (hsmul : ∀ (a : ℂ) x, c (a • x) = a • c x)
    (hc : ∀ t x, c (ρ₁ t x) = ρ₂ t (c x)) : ρ.IntertwiningMap σ where
  toFun x := g (c (f x))
  map_add' x y := by rw [map_add, hadd, map_add]
  map_smul' a x := by rw [map_smul, hsmul, map_smul]; rfl
  isIntertwining' t := by
    apply LinearMap.ext
    intro x
    change g (c (f (ρ t x))) = σ t (g (c (f x)))
    rw [f.isIntertwining, hc, g.isIntertwining]

@[simp]
theorem intertwiningCompOfApply_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {ρ₁ : Representation ℂ Γ V₁} {ρ₂ : Representation ℂ Γ V₂}
    (f : ρ.IntertwiningMap ρ₁) (g : ρ₂.IntertwiningMap σ) (c : V₁ → V₂)
    (hadd : ∀ x y, c (x + y) = c x + c y) (hsmul : ∀ (a : ℂ) x, c (a • x) = a • c x)
    (hc : ∀ t x, c (ρ₁ t x) = ρ₂ t (c x)) (x : V) :
    intertwiningCompOfApply f g c hadd hsmul hc x = g (c (f x)) :=
  rfl

end Generic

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
  (hα' : IsStandardCocharacter i ν (rootSet i ν I') α)

set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "j" => Standard.leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hj" => outer_isRepresentedBy (i := i) (ν := ν) I' α hα
set_option hygiene false in
local notation "hc" => Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I))
  (isClosed_standardUnipotentPoints i ν (rootSet i ν I))
set_option hygiene false in
local notation "Bconj(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv (decomposition χs) (radical_isClosed χs)
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)
set_option hygiene false in
local notation "Jord" => normalizedActionOfModulus ρ.representation
  (standardUnipotentPoints i ν (rootSet i ν I')) (standardLeviPoints i ν (rootSet i ν I'))
  (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν (rootSet i ν I'))
  (standardRadicalModulus i ν (rootSet i ν I'))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- **The two identifications of the standard Levi `M'(F)` with the rational points of the
Levi scheme agree.** Reading a point of `M'(F)` in the dynamic Levi of a standard cocharacter
of `I'` and then in the rational points of the Levi scheme through the represented-subgroup
homeomorphism gives the inverse of `leviRationalPointHomeomorph`. -/
theorem pointEquiv_symm_subgroupCongr_standardLevi
    (m : standardLeviPoints i ν (rootSet i ν I')) :
    (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).symm
        (MulEquiv.subgroupCongr (standardLeviPoints_eq_levi hG hi hν I' hα') m) =
      (leviRationalPointHomeomorph i ν I').symm m := by
  apply (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [RepresentedDynamicTransport.pointEquiv_apply_coe]
  exact (congrArg Subtype.val ((leviRationalPointHomeomorph i ν I').apply_symm_apply m)).symm

set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "d₀" => commonDecomposition ψ θs hθψ
set_option hygiene false in
local notation "d₁" => commonDecomposition ψ ψ rfl
set_option hygiene false in
local notation "u₀" => radical_isClosed θs
set_option hygiene false in
local notation "u₁" => radical_isClosed ψ
set_option hygiene false in
local notation "SLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₀ u₀).obj (Bconj(B))
set_option hygiene false in
local notation "TLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₁ u₁).obj (Bconj(B))

section Descent

variable (B : SmoothRep.{0, u, uV} ℂ M₁)
  (J : (SLevi(B)).representation.IntertwiningMap (TLevi(B)).representation)

set_option maxHeartbeats 4000000 in
/-- **The descended factor in the lower inducing model.** The descent
`cFactorJacquetHomOfMap` of an auxiliary intertwiner `J`, followed by the change of inner
inducing model `restrictedConjugateEquiv`: an intertwiner from the normalized Jacquet module of
the source induced representation along the dynamic radical of `θ` into the lower normalized
induction of `B ∘ e⁻¹`, pulled back to the dynamic Levi of `θ`. -/
def stagedJacquetHomOfMap :
    Representation.IntertwiningMap
      ((jacquetFunctor (decomposition θ) (radical_isClosed θ)).obj ((Source).obj B)).representation
      (((normalizedInductionFunctor (decomposition χs) (radical_isClosed χs)).obj
          (SmoothRep.pullback (eₛ).symm B)).representation.comp
        (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).symm.toMonoidHom) :=
  intertwiningCompOfApply (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J)
    (intertwiningPullbackOfEq
      (f := (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).symm.toMonoidHom)
      (g := (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).symm.toMonoidHom)
      (fun _ => rfl) (StageChange(B)).toIntertwiningMap)
    (fun y => y) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
/-- On the class of `v`, `stagedJacquetHomOfMap` is the factor map `cFactorOfMap` at `v`. -/
theorem stagedJacquetHomOfMap_mk (v : (Source).obj B) :
    stagedJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J
        (Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v) =
      cFactorOfMap hG hi hν I I' hζ n hn α hα B J v :=
  cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J v

set_option maxHeartbeats 8000000 in
/-- `stagedJacquetHomOfMap` is nonzero when the descended map `cFactorJacquetHomOfMap` is: the
change of inner inducing model is injective. -/
theorem stagedJacquetHomOfMap_ne_zero
    (h : cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J ≠ 0) :
    stagedJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J ≠ 0 := by
  intro h0
  apply h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact (StageChange(B)).injective
    ((congrArg (fun f => f x) h0).trans (map_zero (StageChange(B))).symm)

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
set_option hygiene false in
local notation "Jc" => cFactorContinuedJacquetHom hG hi hν I I' hζ n hn α hα K hK hPK B p z hz

variable (p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)))
  (z : X) (hz : par z ∈ p.regularRegion)
  (ρ : SmoothRep.{0, u, max u uV} ℂ (rationalPoints G))
  (E : ρ.representation.Equiv ((Source).obj (Bz(z))).representation)
  {Y : SmoothRep.{0, u, uW} ℂ (RationalPoint F (lowerAmbient i ν (rootSet i ν I')).X)}
  (S : ((normalizedInductionFunctor (decomposition χs) (radical_isClosed χs)).obj
      (SmoothRep.pullback (eₛ).symm (Bz(z)))).representation.IntertwiningMap Y.representation)

set_option maxHeartbeats 1000000 in
/-- The ordinary Jacquet module of `ρ` along `U'(F)`, read in the dynamic model and mapped by
`E` to the dynamic Jacquet module of the source induced representation. -/
def forwardJacquetStepOne :=
  let eM := standardLeviPoints_eq_levi hG hi hν I' hα'
  let sc := (MulEquiv.subgroupCongr eM).toMonoidHom
  let JF := jacquetFunctor (decomposition θ) (radical_isClosed θ)
  let jacE : (JF.obj ρ).representation.IntertwiningMap
      (JF.obj ((Source).obj (Bz(z)))).representation :=
    SmoothRep.hom (JF.map (SmoothRep.ofHom (A := ρ) (B := (Source).obj (Bz(z)))
      E.toIntertwiningMap))
  (intertwiningPullbackOfEq (ρ := (JF.obj ρ).representation)
    (σ := (JF.obj ((Source).obj (Bz(z)))).representation) (f := sc) (g := sc) (fun _ => rfl)
    jacE).comp (standardOrdinaryJacquetEquivDynamic hG hi hν I' hα' ρ).toIntertwiningMap

set_option maxHeartbeats 4000000 in
/-- **The continued factor on the ordinary Jacquet module of the standard Levi.** For a smooth
representation `ρ` of `G(F)` identified by `E` with the source induced representation of the
twist `B_z`, and an intertwiner `S` out of the lower normalized induction of `B_z ∘ e⁻¹`: the
normalized Jacquet module of `ρ` along `U'(F)`, read in the dynamic model, mapped by `E`, by the
descended continued factor `cFactorContinuedJacquetHom` and the change of inner inducing model,
and finally by `S`, as an intertwiner of representations of `M'(F)`. -/
def continuedForwardJacquetMap :
    Representation.IntertwiningMap Jord
      (Y.representation.comp (leviRationalPointHomeomorph i ν I').symm.toMonoidHom) :=
  let eM := standardLeviPoints_eq_levi hG hi hν I' hα'
  let sc := (MulEquiv.subgroupCongr eM).toMonoidHom
  let JF := jacquetFunctor (decomposition θ) (radical_isClosed θ)
  let St := stagedJacquetHomOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)
  let St' := intertwiningPullbackOfEq (ρ := (JF.obj ((Source).obj (Bz(z)))).representation)
    (f := sc) (g := sc) (fun _ => rfl) St
  let S'' := intertwiningPullbackCompOfEq
      (k₁ := (RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ) j hj hc).symm.toMonoidHom)
      (k₂ := sc) (g := (leviRationalPointHomeomorph i ν I').symm.toMonoidHom)
      (fun m => pointEquiv_symm_subgroupCongr_standardLevi hG hi hν I' α hα hα' m) S
  S''.comp (St'.comp (forwardJacquetStepOne hG hi hν I I' α hα' B z ρ E))

set_option maxHeartbeats 4000000 in
/-- On the class of `v` along `U'(F)`, `continuedForwardJacquetMap` is `S` applied to the
factor map `cFactorOfMap` of the continued intertwiner at `E v`. -/
theorem continuedForwardJacquetMap_mk (v : ρ) :
    continuedForwardJacquetMap hG hi hν I I' hζ n hn α hα hα' K hK hPK B p z hz ρ E S
        (Jacquet.mk ρ.representation (standardUnipotentPoints i ν (rootSet i ν I')) v) =
      S (cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
        (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) (E v)) :=
  let St := stagedJacquetHomOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)
  let jacE := SmoothRep.hom ((jacquetFunctor (decomposition θ) (radical_isClosed θ)).map
    (SmoothRep.ofHom (A := ρ) (B := (Source).obj (Bz(z))) E.toIntertwiningMap))
  (congrArg (fun q => S (St (jacE q)))
      (standardOrdinaryJacquetEquivDynamic_mk hG hi hν I' hα' ρ v)).trans
    (congrArg S (stagedJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα (Bz(z))
      (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) (E v)))

set_option maxHeartbeats 8000000 in
/-- **Nonvanishing of `continuedForwardJacquetMap`.** If the carrier of `B` is nontrivial and
`S` is injective, then the continued factor on the ordinary Jacquet module is nonzero
at every parameter of the regular region. -/
theorem continuedForwardJacquetMap_ne_zero [Nontrivial B] (hS : Function.Injective S) :
    continuedForwardJacquetMap hG hi hν I I' hζ n hn α hα hα' K hK hPK B p z hz ρ E S ≠ 0 := by
  have hSt := stagedJacquetHomOfMap_ne_zero hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)
    (cFactorContinuedJacquetHom_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)
  intro h0
  apply hSt
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro q
  obtain ⟨w, rfl⟩ := Jacquet.Localization.mk_surjective
    ((Source).obj (Bz(z))).representation (radical θ) 1 q
  have h := congrArg (fun f => f (Jacquet.mk ρ.representation
    (standardUnipotentPoints i ν (rootSet i ν I')) (E.symm w))) h0
  have h' := (continuedForwardJacquetMap_mk hG hi hν I I' hζ n hn α hα hα' K hK hPK B p z hz ρ E S
    (E.symm w)).symm.trans h
  have h'' := hS (h'.trans (map_zero S).symm)
  have hw : E (E.symm w) = w := E.apply_symm_apply w
  exact (stagedJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) w).trans
    ((congrArg (fun x => cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
      (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) x) hw.symm).trans h'')

end Continuation

end Langlands.HarishChandraSchwartz.WeakExpansion

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueVectorForm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorNonvanishing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardOppositeJacquetComparison

/-! # The opposite component map of the continued weak-expansion factors -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uW uH uX

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.Aubert.General

section JacquetLevi

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- The closed half modulus and the closed inverse half modulus multiply to one. -/
theorem closedHalfCharacter_mul_closedInverseHalfCharacter (U M : Subgroup G)
    (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G)) (m : M) :
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) = 1 := by
  rw [← Units.val_mul]
  change ((Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter U hU M hMU)) m *
    (Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter U hU M hMU)))⁻¹ m : ℂˣ) : ℂ) = 1
  rw [MonoidHom.inv_apply, mul_inv_cancel, Units.val_one]

/-- In the normalized Jacquet module, the class of `m · v` is `δ^{1/2}(m)` times the normalized
action of `m` on the class of `v`. -/
theorem normalizedJacquetFunctor_mk_levi (U M : Subgroup G) (hU : IsClosed (U : Set G))
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) (A : SmoothRep.{0, uG, uW} ℂ G) (m : M) (v : A) :
    Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
      ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
        ((normalizedJacquetFunctor U M hU hMU).obj A).representation m
          (Jacquet.Localization.mk A.representation U 1 v) := by
  rw [normalizedJacquetFunctor_obj_apply]
  change Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
      (((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
        Jacquet.Localization.mk A.representation U 1 (A.representation m v))
  rw [smul_smul, closedHalfCharacter_mul_closedInverseHalfCharacter, one_smul]

/-- If the closed restricted modulus at `m` is the inverse of a positive character `d` at `h`,
the closed half modulus at `m` is the inverse half character of `d` at `h`. -/
theorem closedHalfCharacter_eq_of_restrict_eq_inv {H : Type uH} [Group H] (U M : Subgroup G)
    (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G)) (m : M)
    (d : H →* ℝ≥0ˣ) (h : H) (hd : HaarModulus.closedRestrictCharacter U hU M hMU m = d⁻¹ h) :
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) =
      ((Jacquet.inverseHalfCharacter d h : ℂˣ) : ℂ) := by
  change ((Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
    (HaarModulus.closedRestrictCharacter U hU M hMU)) m : ℂˣ) : ℂ) = _
  rw [Jacquet.complexCharacter_apply, Jacquet.positiveHalfCharacter_apply, hd,
    Jacquet.inverseHalfCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    NNReal.sqrt_inv, NNReal.coe_inv, Complex.ofReal_inv]

end JacquetLevi

section TwistedLift

variable {G : Type uG} [Group G] {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Multiplying by the inverse character cancels a character scalar. -/
theorem inv_character_smul_of_eq_smul {M : Type uH} [Group M] (χ : M →* ℂˣ) (m : M) {x y : W}
    (h : x = ((χ m : ℂˣ) : ℂ) • y) : ((χ⁻¹ m : ℂˣ) : ℂ) • x = y := by
  rw [h, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one,
    one_smul]

/-- A linear map constant on the orbits of `N` and covariant under `M` with the character `χ`
descends to an intertwiner from the `χ`-twisted Jacquet action of `M`. -/
def twistedLiftIntertwining (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) :
    (Jacquet.characterTwistedAction ρ N M hMN χ).IntertwiningMap σ where
  toLinearMap := Jacquet.lift ρ N L hN
  isIntertwining' m := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    change Jacquet.lift ρ N L hN (((χ m : ℂˣ) : ℂ) • Jacquet.mk ρ N (ρ m v)) = σ m (L v)
    rw [map_smul]
    exact hM m v

theorem twistedLiftIntertwining_mk (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) (v : V) :
    twistedLiftIntertwining ρ N M hMN χ σ L hN hM (Jacquet.mk ρ N v) = L v :=
  rfl

/-- The descended intertwiner is nonzero as soon as the linear map is nonzero at some vector. -/
theorem twistedLiftIntertwining_ne_zero (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) {v : V}
    (hv : L v ≠ 0) : twistedLiftIntertwining ρ N M hMN χ σ L hN hM ≠ 0 := by
  intro h
  apply hv
  have h2 : twistedLiftIntertwining ρ N M hMN χ σ L hN hM (Jacquet.mk ρ N v) = 0 := by
    rw [h]
    rfl
  exact h2

/-- A factorization through subgroup elements gives a factorization by members. -/
theorem exists_mem_mul_of_exists {H : Type uH} [Group H] [TopologicalSpace H] {P : Subgroup H}
    {K : OpenSubgroup H} (h : ∀ g : H, ∃ q : P, ∃ k : K, g = (q : H) * (k : H)) :
    ∀ g : H, ∃ q ∈ P, ∃ k ∈ K, g = q * k := fun g => by
  obtain ⟨q, k, hg⟩ := h g
  exact ⟨q, q.property, k, k.property, hg⟩

end TwistedLift

section DualPullback

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A smooth functional of `ρ` is a smooth functional of the pullback of `ρ` along a topological
group isomorphism. -/
def smoothDualPullbackLinearEquiv (ρ : Representation ℂ G V) (e : H ≃ₜ* G) :
    SmoothDual ρ ≃ₗ[ℂ] SmoothDual (ρ.comp e.toMonoidHom) where
  toFun ℓ := ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ e ℓ.val).mpr ℓ.property⟩
  invFun ℓ := ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ e ℓ.val).mp ℓ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem smoothDualPullbackLinearEquiv_val (ρ : Representation ℂ G V) (e : H ≃ₜ* G)
    (ℓ : SmoothDual ρ) : (smoothDualPullbackLinearEquiv ρ e ℓ).val = ℓ.val :=
  rfl

/-- The identification intertwines the contragredient of `ρ` at `e h` with the contragredient
of the pullback at `h`. -/
theorem smoothDualPullbackLinearEquiv_map (ρ : Representation ℂ G V) (e : H ≃ₜ* G) (h : H)
    (ℓ : SmoothDual ρ) :
    smoothDualPullbackLinearEquiv ρ e (smoothContragredient ρ (e h) ℓ) =
      smoothContragredient (ρ.comp e.toMonoidHom) h (smoothDualPullbackLinearEquiv ρ e ℓ) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change ℓ.val (ρ ((e h)⁻¹) v) = ℓ.val (ρ (e h⁻¹) v)
  rw [map_inv e h]

end DualPullback

end Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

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
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "X" => unramifiedCharacters ν₀
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor dM uM
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "pL" => parabolic_isClosed χs
set_option hygiene false in
local notation "rL" => projection_continuous χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
set_option hygiene false in
local notation "lrph" => leviRationalPointHomeomorph i ν I'

local instance cOppositePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

section Descent

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "pe" => RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ)
  (Standard.leviHom i ν (rootSet i ν I')) (outer_isRepresentedBy (i := i) (ν := ν) I' α hα)
  (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I'))
set_option hygiene false in
local notation "Lθ" => DynamicOppositeStandardIntertwining.levi θ
set_option hygiene false in
local notation "cθ(" m ")" => ((HaarModulus.closedHalfCharacter (radical θ) (radical_isClosed θ)
  (Lθ) (decomposition θ).levi_le_normalizer m : ℂˣ) : ℂ)
set_option hygiene false in
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv dL uL
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)

include hα in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- The standard Levi points of `M'` are the Levi points of the outer cocharacter. -/
theorem standardLeviPoints_eq_levi :
    standardLeviPoints i ν (rootSet i ν I') = (Lθ) :=
  congrArg (fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _))) hα.symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- On the standard Levi points, the inverse of the point identification of the outer centralizer
is the inverse of `leviRationalPointHomeomorph`. -/
theorem pointEquiv_symm_standardLevi (m : standardLeviPoints i ν (rootSet i ν I')) :
    (pe).symm ⟨m, (standardLeviPoints_eq_levi I' α hα).le m.2⟩ = (lrph).symm m := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  exact Subtype.ext (congrArg Subtype.val ((lrph).apply_symm_apply m)).symm

variable (B : SmoothRep.{0, u, uV} ℂ M₁)
  (J : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i) θs
        (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm)
      (radical_isClosed θs)).obj (conjugateRep hG hi hν I I' hζ n hn α hα B)).representation.IntertwiningMap
    ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i)
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i) rfl)
      (radical_isClosed (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i))).obj
      (conjugateRep hG hi hν I I' hζ n hn α hα B)).representation)

set_option maxHeartbeats 1000000 in
/-- The descended map on vectors is invariant under the unipotent radical of the outer
parabolic. -/
theorem cFactorOfMap_radical (u : radical θ) (v : (Source).obj B) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B J (((Source).obj B).representation u v) =
      cFactorOfMap hG hi hν I I' hζ n hn α hα B J v := by
  have hmk : Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1
      (((Source).obj B).representation u v) =
      Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v := by
    rw [Jacquet.Localization.mk_apply_subgroup, MonoidHom.one_apply, Units.val_one, one_smul]
  exact (cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J _).symm.trans
    ((congrArg (fun q => (StageChange(B))
      (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J q)) hmk).trans
      (cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J v))

set_option maxHeartbeats 4000000 in
/-- The descended map on vectors is covariant under the Levi of the outer parabolic, with the
half modulus of its radical. -/
theorem cFactorOfMap_levi (m : (Lθ)) (v : (Source).obj B) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B J (((Source).obj B).representation m v) =
      cθ(m) •
        ((normalizedInductionFunctor dL uL).obj (SmoothRep.pullback (eₛ).symm B)).representation
          ((pe).symm m) (cFactorOfMap hG hi hν I I' hζ n hn α hα B J v) := by
  have hmk := normalizedJacquetFunctor_mk_levi (radical θ) ((Lθ)) (radical_isClosed θ)
    (decomposition θ).levi_le_normalizer ((Source).obj B) m v
  have hJ := (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J).isIntertwining _ _ m
    (Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v)
  have hS := (StageChange(B)).toIntertwiningMap.isIntertwining _ _ ((pe).symm m)
    (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J
      (Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v))
  have h1 := (cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J
    (((Source).obj B).representation m v)).symm
  have h2 := congrArg (fun q => (StageChange(B))
    (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J q)) hmk
  have h3 := congrArg (fun q => (StageChange(B)) q)
    ((map_smul (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J) cθ(m) _).trans
      (congrArg (fun y => cθ(m) • y) hJ))
  have h4 := (map_smul (StageChange(B)).toIntertwiningMap cθ(m) _).trans
    (congrArg (fun y => cθ(m) • y)
      (hS.trans (congrArg (fun y =>
        ((normalizedInductionFunctor dL uL).obj (SmoothRep.pullback (eₛ).symm B)).representation
          ((pe).symm m) y) (cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J v))))
  exact h1.trans (h2.trans (h3.trans h4))

end Descent

section Opposite

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  (K' : OpenSubgroup (rationalPoints 𝐋))
  (hK' : IsCompact (K' : Set (rationalPoints 𝐋)))
  (hPK' : ∀ g : rationalPoints 𝐋, ∃ q : parabolic χs, ∃ k : K', g = (q : _) * (k : _))

set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "θm" => CommGroupScheme.groupHom (-ζ') ≫ i
set_option hygiene false in
local notation "ψ(" a ")" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i a (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁(" a ")" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ(a))
set_option hygiene false in
local notation "Pair₋" => ContinuedPair ψ(-ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') α₋).symm f₀ ψ(-ζ') rfl f₁(-ζ')
  (conjugateRep hG hi hν I I' hζ n hn (-ζ') α₋ π.obj.contragredient)
set_option hygiene false in
local notation "par₋" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn (-ζ') α₋).symm
set_option hygiene false in
local notation "Aₛ" => SmoothRep.pullback (eₛ).symm π.obj
set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "Bπᵛ(" y ")" => π.obj.contragredient.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
set_option hygiene false in
local notation "IndL(" w ")" => (normalizedInductionFunctor dL uL).obj (Bₛ(w))
set_option hygiene false in
local notation "τ(" z ")" => (IndL(σ z₁(z))).representation.comp (lrph).symm.toMonoidHom
set_option hygiene false in
local notation "Nbar" => standardOppositeUnipotentPoints i ν (rootSet i ν I')
set_option hygiene false in
local notation "Mstd" => standardLeviPoints i ν (rootSet i ν I')
set_option hygiene false in
local notation "δN" => standardRadicalModulus i ν (rootSet i ν I')
set_option hygiene false in
local notation "Fneg(" z ", " p ", " hp ")" => cFactorContinuedIntertwiner hG hi hν I I' hζ n hn
  (-ζ') α₋ K hK hPK π.obj.contragredient p (x(z))⁻¹ hp
set_option hygiene false in
local notation "cFm(" z ", " p ", " hp ")" => cFactorOfMap hG hi hν I I' hζ n hn (-ζ') α₋
  (Bπᵛ((x(z))⁻¹)) Fneg(z, p, hp)
set_option hygiene false in
local notation "vDSE(" z ")" => vectorDualSourceEquiv hG hi hν I K hK hPK π z
set_option hygiene false in
local notation "vDLE(" z ")" => vectorDualLowerEquiv hG hi hν I I' hζ n hn π z
set_option hygiene false in
local notation "mneg(" m ")" => (⟨(m : rationalPoints G),
  (standardLeviPoints_eq_levi I' (-ζ') α₋).le (m).2⟩ : DynamicOppositeStandardIntertwining.levi θm)

include hG hi hν hζ' in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- The opposite standard unipotent points of `P'` are the radical of the negated cocharacter. -/
theorem standardOppositeUnipotentPoints_eq_radical_neg : Nbar = radical θm :=
  (Jacquet.standardOppositeUnipotentPoints_eq_dynamic i ν hG hi hν hζ').trans
    (congrArg (fun χ => (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
      (groupHom_neg_comp_eq_oppositeCocharacter i ζ').symm)

set_option maxHeartbeats 1000000 in
/-- The half modulus of the radical of the negated cocharacter at a standard Levi point is the
inverse half modulus of the standard radical. -/
theorem closedHalfCharacter_neg_eq (m : Mstd) :
    ((HaarModulus.closedHalfCharacter (radical θm) (radical_isClosed θm)
        (DynamicOppositeStandardIntertwining.levi θm) (decomposition θm).levi_le_normalizer
        mneg(m) : ℂˣ) : ℂ) = ((Jacquet.inverseHalfCharacter δN m : ℂˣ) : ℂ) :=
  closedHalfCharacter_eq_of_restrict_eq_inv _ _ _ _ _ δN m
    ((Jacquet.closedRestrictCharacter_congr
      (standardOppositeUnipotentPoints_eq_radical_neg hG hi hν I' hζ').symm
      (radical_isClosed θm)
      (by rw [standardOppositeUnipotentPoints_eq_radical_neg hG hi hν I' hζ']
          exact radical_isClosed θm)
      (decomposition θm).levi_le_normalizer
      (standardLeviPoints_le_normalizer_standardOppositeUnipotentPoints hG hi hν hζ')
      (m' := m) rfl).trans
      (DFunLike.congr_fun (standardOppositeRadicalModulus_eq_inv hG hi hν I' hζ') m))

/-- **The integral duality on the lower induced representation.** For the compact open subgroup
`K'` of `M'(F)` meeting every coset of the lower parabolic, the equivalence of the smooth dual of
the normalized induction of `sπ ⊗ σ z` with the normalized induction of its smooth dual, with the
pairing given by the `K'`-integral (`CompactInduction.integralDualEquiv`). -/
def lowerDualEquiv (z : unitaryUnramifiedCharacters νM) :
    (IndL(σ z₁(z))).contragredient.representation.Equiv
      ((normalizedInductionFunctor dL uL).obj (Bₛ(σ z₁(z))).contragredient).representation :=
  CompactInduction.integralDualEquiv dL uL pL rL K' hK' (exists_mem_mul_of_exists hPK')
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F 𝐋 hM' standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hM' χs) (Bₛ(σ z₁(z)))
    ((SmoothRep.isAdmissible_twist_iff _ _ _).mpr
      (lowerRepresentation hG hi hν I I' hζ n hn π).property.2)

set_option hygiene false in
local notation "Eₗ(" z ")" => lowerDualEquiv hG hi hν I I' hζ n hn π K' hK' hPK' z
set_option hygiene false in
local notation "IndL'(" z ")" =>
  (normalizedInductionFunctor dL uL).obj (SmoothRep.pullback (eₛ).symm (Bπᵛ((x(z))⁻¹)))
set_option hygiene false in
local notation "Pτ(" z ")" =>
  smoothDualPullbackLinearEquiv (IndL(σ z₁(z))).representation (lrph).symm

/-- **The opposite lower identification.** From the normalized induction of the pullback of the
twist of the smooth dual of `π` by `Φ (x⁻¹)` to the smooth dual of the lower induced
representation `τ(z)` of the standard Levi points: the dual lower transport, the inverse of the
integral duality, and the pullback of smooth functionals along `leviRationalPointHomeomorph`. -/
def oppositeLowerEquiv (z : unitaryUnramifiedCharacters νM) :
    IndL'(z) ≃ₗ[ℂ] SmoothDual τ(z) :=
  ((vDLE(z)).toLinearEquiv.trans (Eₗ(z)).symm.toLinearEquiv).trans (Pτ(z))

set_option hygiene false in
local notation "oLE(" z ")" => oppositeLowerEquiv hG hi hν I I' hζ n hn π K' hK' hPK' z

theorem oppositeLowerEquiv_apply (z : unitaryUnramifiedCharacters νM) (w : IndL'(z)) :
    oLE(z) w = Pτ(z) ((Eₗ(z)).symm (vDLE(z) w)) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The opposite lower identification intertwines the action of `leviRationalPointHomeomorph⁻¹ m`
with the smooth contragredient of `τ(z)` at `m`. -/
theorem oppositeLowerEquiv_levi (z : unitaryUnramifiedCharacters νM) (m : Mstd) (w : IndL'(z)) :
    oLE(z) ((IndL'(z)).representation ((lrph).symm m) w) =
      smoothContragredient τ(z) m (oLE(z) w) := by
  have h1 := (vDLE(z)).toIntertwiningMap.isIntertwining _ _ ((lrph).symm m) w
  have h2 := (Eₗ(z)).symm.toIntertwiningMap.isIntertwining _ _ ((lrph).symm m)
    ((vDLE(z)).toIntertwiningMap w)
  exact (congrArg (fun y => Pτ(z) ((Eₗ(z)).symm.toIntertwiningMap y)) h1).trans
    ((congrArg (fun y => Pτ(z) y) h2).trans
      (smoothDualPullbackLinearEquiv_map (IndL(σ z₁(z))).representation (lrph).symm m _))

/-- **The opposite map on smooth functionals.** The dual source transport, the descended map of
the negative continued intertwiner at `x⁻¹`, and the opposite lower identification. -/
def oppositeDualMap (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) :
    SmoothDual (induced z).representation →ₗ[ℂ] SmoothDual τ(z) :=
  (oLE(z)).toLinearMap ∘ₗ cFm(z, p, hp) ∘ₗ (vDSE(z)).toLinearMap

set_option hygiene false in
local notation "oDM(" z ", " p ", " hp ")" =>
  oppositeDualMap hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z p hp
set_option hygiene false in
local notation "cm(" m ")" => ((HaarModulus.closedHalfCharacter (radical θm) (radical_isClosed θm)
  (DynamicOppositeStandardIntertwining.levi θm) (decomposition θm).levi_le_normalizer
  mneg(m) : ℂˣ) : ℂ)
set_option hygiene false in
local notation "Aneg(" z ", " p ", " hp ", " ℓ ")" => vDLE(z) (cFm(z, p, hp) (vDSE(z) ℓ))

theorem oppositeDualMap_apply (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (ℓ : SmoothDual (induced z).representation) :
    oDM(z, p, hp) ℓ = Pτ(z) ((Eₗ(z)).symm Aneg(z, p, hp, ℓ)) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The opposite map on smooth functionals is invariant under the opposite standard unipotent
radical. -/
theorem oppositeDualMap_radical (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (u : Nbar) :
    oDM(z, p, hp) ∘ₗ smoothContragredient (induced z).representation (u : rationalPoints G) =
      oDM(z, p, hp) := by
  apply LinearMap.ext
  intro ℓ
  have h1 := (vDSE(z)).toIntertwiningMap.isIntertwining _ _ (u : rationalPoints G) ℓ
  have h2 := cFactorOfMap_radical hG hi hν I I' hζ n hn (-ζ') α₋ (Bπᵛ((x(z))⁻¹)) Fneg(z, p, hp)
    ⟨(u : rationalPoints G), (standardOppositeUnipotentPoints_eq_radical_neg hG hi hν I' hζ').le u.2⟩
    ((vDSE(z)).toIntertwiningMap ℓ)
  exact congrArg (fun y => oLE(z) y) ((congrArg (fun y => cFm(z, p, hp) y) h1).trans h2)

set_option maxHeartbeats 4000000 in
/-- The opposite map on smooth functionals is covariant under the standard Levi points, with the
inverse half modulus of the standard radical. -/
theorem oppositeDualMap_levi (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (m : Mstd) (ℓ : SmoothDual (induced z).representation) :
    oDM(z, p, hp) (smoothContragredient (induced z).representation (m : rationalPoints G) ℓ) =
      ((Jacquet.inverseHalfCharacter δN m : ℂˣ) : ℂ) •
        smoothContragredient τ(z) m (oDM(z, p, hp) ℓ) := by
  have h1 := (vDSE(z)).toIntertwiningMap.isIntertwining _ _ (m : rationalPoints G) ℓ
  have h2 := cFactorOfMap_levi hG hi hν I I' hζ n hn (-ζ') α₋ (Bπᵛ((x(z))⁻¹)) Fneg(z, p, hp)
    mneg(m) ((vDSE(z)).toIntertwiningMap ℓ)
  have h3 := pointEquiv_symm_standardLevi I' (-ζ') α₋ m
  have h4 := oppositeLowerEquiv_levi hG hi hν I I' hζ n hn π K' hK' hPK' z m
    (cFm(z, p, hp) ((vDSE(z)).toIntertwiningMap ℓ))
  have h5 := closedHalfCharacter_neg_eq hG hi hν I' hζ' m
  have e1 := congrArg (fun y => oLE(z) (cFm(z, p, hp) y)) h1
  have e2 := congrArg (fun y => oLE(z) y) h2
  have e3 := congrArg (fun g => oLE(z) (cm(m) • (IndL'(z)).representation g
    (cFm(z, p, hp) ((vDSE(z)).toIntertwiningMap ℓ)))) h3
  have e4 := LinearEquiv.map_smul (oLE(z)) cm(m) ((IndL'(z)).representation ((lrph).symm m)
    (cFm(z, p, hp) ((vDSE(z)).toIntertwiningMap ℓ)))
  have e5 := congrArg (fun y => cm(m) • y) h4
  have e6 := congrArg (fun c : ℂ => c • smoothContragredient τ(z) m
    (oLE(z) (cFm(z, p, hp) ((vDSE(z)).toIntertwiningMap ℓ)))) h5
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

/-- **The opposite component map** (Waldspurger, proof of Proposition V.1.1, assertion (1): the
map `v̌ ↦ v̌_s` factors through the Jacquet module along `P̄'`). Under any normalizer hypothesis
`hMN`, the intertwiner from the opposite normalized Jacquet module of the smooth dual of the
induced representation (the coinvariants of the opposite standard unipotent radical, twisted by
the inverse of the inverse half modulus) to the smooth dual of `τ(z)`, descended from the
opposite map on smooth functionals. -/
def oppositeContinuedFactor (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (hMN : Mstd ≤ Subgroup.normalizer Nbar) :
    (Jacquet.characterTwistedAction (smoothContragredient (induced z).representation) Nbar Mstd
      hMN (Jacquet.inverseHalfCharacter δN)⁻¹).IntertwiningMap (smoothContragredient τ(z)) :=
  twistedLiftIntertwining (smoothContragredient (induced z).representation) Nbar Mstd hMN
    (Jacquet.inverseHalfCharacter δN)⁻¹ (smoothContragredient τ(z)) oDM(z, p, hp)
    (oppositeDualMap_radical hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z p hp)
    (fun m ℓ => inv_character_smul_of_eq_smul _ m
      (oppositeDualMap_levi hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z p hp m ℓ))

set_option hygiene false in
local notation "βopp(" z ", " p ", " hp ", " hMN ")" =>
  oppositeContinuedFactor hG hi hν I I' hζ n hn hζ' K hK hPK π K' hK' hPK' z p hp hMN

/-- On the class of a smooth functional `ℓ`, the opposite component map is the opposite map on
smooth functionals. -/
theorem oppositeContinuedFactor_mk_eq (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (hMN : Mstd ≤ Subgroup.normalizer Nbar)
    (ℓ : SmoothDual (induced z).representation) :
    βopp(z, p, hp, hMN) (Jacquet.mk (smoothContragredient (induced z).representation) Nbar ℓ) =
      oDM(z, p, hp) ℓ :=
  rfl

set_option maxHeartbeats 1600000 in
/-- **The opposite component map on classes, as a `K'`-integral.** On the class of `ℓ`, the value
of the opposite component map at a vector `w` of the lower induced representation is the
integral over `K'` of the pairing of `A₋(ℓ) (k)` with `w (k)`, where `A₋(ℓ)` is the dual lower
transport of the descended map of the negative continued intertwiner at the dual source
transport of `ℓ`. -/
theorem oppositeContinuedFactor_mk (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (hMN : Mstd ≤ Subgroup.normalizer Nbar)
    (ℓ : SmoothDual (induced z).representation) (w : IndL(σ z₁(z))) :
    (βopp(z, p, hp, hMN) (Jacquet.mk (smoothContragredient (induced z).representation) Nbar ℓ)).val
        w =
      ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient) Aneg(z, p, hp, ℓ) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z)))) w k)
        ∂CompactInduction.measure K' hK' :=
  (CompactInduction.integralDualEquiv_pairing dL uL pL rL K' hK' (exists_mem_mul_of_exists hPK')
      (fun g => RationalPointFamily.rationalReductiveUnimodularity F 𝐋 hM' standardCocharacter g)
      (DynamicInducedOrbit.parabolic_modularCharacter_eq hM' χs) (Bₛ(σ z₁(z)))
      ((SmoothRep.isAdmissible_twist_iff _ _ _).mpr
        (lowerRepresentation hG hi hν I I' hζ n hn π).property.2)
      ((Eₗ(z)).symm Aneg(z, p, hp, ℓ)) w).trans
    (congrArg (fun a => ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient) a k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z)))) w k)
        ∂CompactInduction.measure K' hK') ((Eₗ(z)).apply_symm_apply Aneg(z, p, hp, ℓ)))

set_option maxHeartbeats 1600000 in
/-- **Nonvanishing of the opposite component map.** At a regular parameter the opposite
component map is nonzero. -/
theorem oppositeContinuedFactor_ne_zero (z : unitaryUnramifiedCharacters νM) (p : Pair₋)
    (hp : par₋ (x(z))⁻¹ ∈ p.regularRegion) (hMN : Mstd ≤ Subgroup.normalizer Nbar) :
    βopp(z, p, hp, hMN) ≠ 0 := by
  have : Nontrivial π.obj :=
    Langlands.CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible π.obj.representation π.property.1
  have : Nontrivial π.obj.contragredient :=
    nontrivial_contragredient (compactOpenCofinal_of_isClosed
      (isClosed_standardLeviPoints i ν (rootSet i ν I))) π.obj
  have hex := exists_cFactorOfMap_continued_ne_zero hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK
    π.obj.contragredient p (x(z))⁻¹ hp
  obtain ⟨v, hv⟩ := hex
  have h1 := (congrArg (fun y => cFm(z, p, hp) y) ((vDSE(z)).apply_symm_apply v)).trans_ne hv
  have h2 := (LinearEquiv.map_ne_zero_iff (oLE(z))).mpr h1
  exact twistedLiftIntertwining_ne_zero _ _ _ _ _ _ _ _ _ h2

end Opposite

end Langlands.HarishChandraSchwartz.WeakExpansion

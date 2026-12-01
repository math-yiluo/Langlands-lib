import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularContinuity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitWeakTermContinuityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTwistDensityProof
import Langlands.Representation.Plancherel.CompactCoefficientTwistContinuity
import Langlands.Representation.Plancherel.RationalUnramifiedScalarCancellation

/-! # Proof of the regular-point weak expansion from a dense open set of twists -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily Langlands.Jacquet

section Generic

variable {X : Type*} [TopologicalSpace X]

/-- Two functions continuous at a point of the closure of a set on which they agree take the
same value at that point. -/
theorem eq_of_continuousAt_of_eqOn_closure {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} {S : Set X} {x : X} (hx : x ∈ closure S) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : Set.EqOn f g S) : f x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    (Tendsto.congr' (eventually_nhdsWithin_of_forall h) (hf.tendsto.mono_left nhdsWithin_le_nhds))
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- A point of an open set `S` lies in the closure of `S ∩ U ∩ D` when `U` is open and dense and
`D` is dense. -/
theorem mem_closure_inter_inter_of_dense {S U D : Set X} {x : X} (hS : IsOpen S) (hx : x ∈ S)
    (hU : IsOpen U) (hUd : Dense U) (hD : Dense D) : x ∈ closure (S ∩ U ∩ D) :=
  closure_minimal (hD.open_subset_closure_inter (hS.inter hU)) isClosed_closure
    (hUd.open_subset_closure_inter hS hx)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A family of functionals continuous at `x₀` on each fixed vector is continuous at `x₀` on
finite combinations with coefficients continuous at `x₀`. -/
theorem continuousAt_apply_sum_smul (Λ : X → W →ₗ[ℂ] ℂ) {x₀ : X}
    (hΛ : ∀ w, ContinuousAt (fun x => Λ x w) x₀) {n : ℕ} (b : Fin n → X → ℂ)
    (hb : ∀ j, ContinuousAt (b j) x₀) (w : Fin n → W) :
    ContinuousAt (fun x => Λ x (∑ j, b j x • w j)) x₀ := by
  have h : (fun x => Λ x (∑ j, b j x • w j)) = fun x => ∑ j, b j x * Λ x (w j) := by
    funext x
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h]
  exact tendsto_finsetSum _ fun j _ => (hb j).mul (hΛ (w j))

/-- The same continuity after a family of operators with finite expansions on each vector. -/
theorem continuousAt_apply_operator_sum_smul (Λ : X → W →ₗ[ℂ] ℂ) {x₀ : X}
    (hΛ : ∀ w, ContinuousAt (fun x => Λ x w) x₀) (N : X → V →ₗ[ℂ] W)
    (hN : ∀ v, ∃ (k : ℕ) (b : Fin k → X → ℂ) (w : Fin k → W),
      (∀ j, ContinuousAt (b j) x₀) ∧ ∀ x, N x v = ∑ j, b j x • w j)
    {n : ℕ} (a : Fin n → X → ℂ) (ha : ∀ i, ContinuousAt (a i) x₀) (v : Fin n → V) :
    ContinuousAt (fun x => Λ x (N x (∑ i, a i x • v i))) x₀ := by
  have h : (fun x => Λ x (N x (∑ i, a i x • v i))) = fun x => ∑ i, a i x * Λ x (N x (v i)) := by
    funext x
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h]
  refine tendsto_finsetSum _ fun i _ => (ha i).mul ?_
  obtain ⟨k, b, w, hb, hw⟩ := hN (v i)
  have h' : (fun x => Λ x (N x (v i))) = fun x => Λ x (∑ j, b j x • w j) :=
    funext fun x => by rw [hw x]
  rw [h']
  exact continuousAt_apply_sum_smul Λ hΛ b hb w

end Generic


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

variable {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'

omit [LocallyOfFiniteType G.X.hom] in
include hG hi hν in
/-- The unitary unramified characters of `M_I(F)` are first countable: they are homeomorphic to
a finite product of circles by `leviRationalUnitaryCoordinates`. -/
theorem firstCountableTopology_unitaryUnramifiedCharacters :
    FirstCountableTopology (unitaryUnramifiedCharacters νM) :=
  (leviRationalUnitaryCoordinates hG hi hν I).toHomeomorph.isInducing.firstCountableTopology

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

section Lower

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn

set_option maxHeartbeats 1600000 in
/-- **The lower compact coefficient is continuous in the unitary twist.** For a fixed lower
compact picture `ψ` and a fixed `m' ∈ M'(F)`, `z ↦ (E^{M'} Ψ_z)(m')` is continuous, where `Ψ_z`
has compact picture `ψ` at the conjugate character `sz`. -/
theorem continuous_lowerCompactCoefficient
    (ψ : ProductInducedCompactPicture (decomposition χs)
      (lowerK hG hi hν I I' hζ n hn hRefl hCST π PM) (SmoothRep.pullback (eₛ).symm π.obj))
    (m : RationalPoint F 𝐋.X) :
    Continuous (fun z : unitaryUnramifiedCharacters νM =>
      lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π PM z ψ m) := by
  have := firstCountableTopology_unitaryUnramifiedCharacters hG hi hν I
  have hc : Continuous (fun z : unitaryUnramifiedCharacters νM =>
      lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn ⟨z.val, z.property.1⟩) :=
    (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn).continuous.comp
      (continuous_subtype_val.subtype_mk _)
  have hunit : ∀ (z : unitaryUnramifiedCharacters νM) (m' : levi χs),
      ‖((lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
        ⟨z.val, z.property.1⟩).val m' : ℂ)‖ = 1 := fun z m' => by
    have h := z.property.2 ((eₛ).symm m')
    exact h
  have h := continuous_compactCoefficient_comp_twist (G := RationalPoint F 𝐋.X) (decomposition χs)
    (radical_isClosed χs)
    (leviNormCharacters χs) (lowerK hG hi hν I I' hζ n hn hRefl hCST π PM)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed χs)
    (lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM)
    (DynamicInducedOrbit.leviNormCharacters_continuous χs)
    (DynamicOppositeCanonicalScalar.projection_continuous χs)
    (lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM)
    (SmoothRep.pullback (eₛ).symm π.obj)
    (fun g => by
      obtain ⟨p, k, hg⟩ := lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM g
      exact ⟨p, p.property, k, k.property, hg⟩)
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F 𝐋 hM' standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hM' χs)
    (fun z : unitaryUnramifiedCharacters νM =>
      lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn ⟨z.val, z.property.1⟩)
    hc hunit
    (fun z => (SmoothRep.isAdmissible_twist_iff _ _ _).mpr
      ((lowerRepresentation hG hi hν I I' hζ n hn π).property.2))
    ψ m
  unfold lowerCompactCoefficient
  convert h using 3

end Lower

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option hygiene false in
local notation "orbitMap" => discreteSeriesOrbitMap CM hCM mu νM
  (discreteSeriesClass CM hCM mu π hsq)
set_option hygiene false in
local notation "nₛ" => R.normalizer
set_option hygiene false in
local notation "hnₛ" => R.levi_le
set_option hygiene false in
local notation "Indices" => WeylIndex i ν (rootSet i ν I) (rootSet i ν I')
set_option hygiene false in
local notation "eM" => (leviRationalUnitaryCoordinates hG hi hν I).toMulEquiv

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- **Proposition V.1.1 at every regular point from a dense open set of twists.** Both sides of
the identity are continuous near a regular point `χ₀` at which the extensions `C_s` are regular,
and they agree on a set whose closure contains `χ₀`. -/
theorem unweightedRegularPointIdentityContinuity [BorelSpace (𝐌 ⧸ CM)] :
    UnweightedRegularPointIdentityContinuityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
      hRefl hCST PG hA R PM := by
  intro Q hQ hOn hprop hspec hlift hN χ₀ hχ₀ C q m
  obtain ⟨U, hUo, hUd, hUQ⟩ := hQ
  let : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  let incl : unitaryUnramifiedCharacters νM → unramifiedCharacters νM := fun χ =>
    ⟨χ.val, χ.property.1⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  let d : Indices → unitaryUnramifiedCharacters νM → ℂ := fun s χ =>
    (C s).denominator.val (incl χ)
  have hd : ∀ s, Continuous (d s) := fun s =>
    (continuous_unramifiedRegularFunction νM (C s).denominator).comp hincl
  let S : Set (unitaryUnramifiedCharacters νM) := ⋂ s, (d s) ⁻¹' {0}ᶜ
  have hSo : IsOpen S := isOpen_iInter_of_finite fun s => isOpen_compl_singleton.preimage (hd s)
  have hχ₀S : χ₀ ∈ S := Set.mem_iInter.mpr fun s => (C s).regular
  have hreg : Dense (regularUnitaryTwists i ν I π.obj) := by
    obtain ⟨-, c, -⟩ := hsq
    let := π.property.1
    let : Nontrivial π.obj :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ 𝐌) π.obj.representation.asModule
    exact regularUnitaryTwistDense i ν I hG hi hν π.obj c.character c.acts
  have hcl := mem_closure_inter_inter_of_dense hSo hχ₀S hUo hUd hreg
  -- the two sides of the identity as functions of the twist
  let f : unitaryUnramifiedCharacters νM → ℂ := fun χ =>
    rationalOrbitWeakConstantTerm hG hi hν I hKc hPK π CM hCM mu hsq I' hA q (orbitMap χ)
      (leviRationalPointHomeomorph i ν I' m)
  let g : unitaryUnramifiedCharacters νM → ℂ := fun χ =>
    ∑ s, lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
      ((d s χ)⁻¹ • (C s).numerator (incl χ) (sectionCompactPicture hG hi hν I hKc hPK π q χ)) m
  have hf : Continuous f :=
    (rationalOrbitWeakTermContinuity hG hi hν I I' hKc hPK π CM hCM mu hsq hA q
      (leviRationalPointHomeomorph i ν I' m)).comp (continuous_discreteSeriesOrbitMap CM hCM mu νM _)
  obtain ⟨r, a, v, ha⟩ := (mem_finiteSmoothFamilies_iff _ _ _).mp q.property.2
  have hφ : ∀ χ, sectionCompactPicture hG hi hν I hKc hPK π q χ = ∑ j, (a j).val (eM χ) • v j :=
    fun χ => ha (eM χ)
  have hterm : ∀ s, ContinuousAt (fun χ =>
      lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
        ((d s χ)⁻¹ • (C s).numerator (incl χ) (sectionCompactPicture hG hi hν I hKc hPK π q χ)) m)
      χ₀ := by
    intro s
    let Λ := fun χ => (LocallyConstant.evalₗ ℂ m) ∘ₗ
      lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
    have hΛ : ∀ ψ, ContinuousAt (fun χ => Λ χ ψ) χ₀ := fun ψ =>
      (continuous_lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s)
        ψ m).continuousAt
    have heq : (fun χ => lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π
        (PM s) χ ((d s χ)⁻¹ • (C s).numerator (incl χ)
          (sectionCompactPicture hG hi hν I hKc hPK π q χ)) m) =
        fun χ => (d s χ)⁻¹ * Λ χ ((C s).numerator (incl χ) (∑ j, (a j).val (eM χ) • v j)) := by
      funext χ
      rw [← hφ χ]
      exact map_smul (Λ χ) _ _
    rw [heq]
    refine ((hd s).continuousAt.inv₀ (C s).regular).mul ?_
    refine continuousAt_apply_operator_sum_smul Λ hΛ (fun χ => (C s).numerator (incl χ)) ?_
      (fun j χ => (a j).val (eM χ)) (fun j => ?_) v
    · intro w
      obtain ⟨k, b, u, hb⟩ := (C s).polynomial w
      exact ⟨k, fun j χ => (b j).val (incl χ), u,
        fun j => ((continuous_unramifiedRegularFunction νM (b j)).comp hincl).continuousAt,
        fun χ => hb ⟨incl χ, Set.mem_univ _⟩⟩
    · exact ((IsSmoothFiniteTorusFunction.continuous (f := (a j).val) (a j).property).comp
        (leviRationalUnitaryCoordinates hG hi hν I).continuous).continuousAt
  have hg : ContinuousAt g χ₀ := tendsto_finsetSum _ fun s _ => hterm s
  have hfg : Set.EqOn f g (S ∩ U ∩ regularUnitaryTwists i ν I π.obj) := by
    rintro χ ⟨⟨hχS, hχU⟩, hχr⟩
    exact hOn hprop hspec hlift hN χ hχr (hUQ χ hχU)
      (fun s => { C s with regular := Set.mem_iInter.mp hχS s }) q m
  exact eq_of_continuousAt_of_eqOn_closure hcl hf.continuousAt hg hfg

end Langlands.HarishChandraSchwartz.WeakExpansion

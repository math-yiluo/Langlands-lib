import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOnPredicate
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTestVectors
import Langlands.Representation.Plancherel.RationalSourceGammaAmbientHaar

/-! # The constants of the regular-point weak expansion from test vectors -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

/-- **Separation of one term of a finite expansion by coefficients.** Let `W` and `L t` (`t` in
a finite index type) be complex functions of `(v, ℓ, x)` with `W = Σ_t c_t L_t`. Suppose that
`P t ℓ x (E v t) = κ L t v ℓ x` for a nonzero constant `κ` and a surjective map `E` to a product
of additive monoids, where `P t ℓ x 0 = 0` for all `t, ℓ, x` and, for each `t`, `P t ℓ x w ≠ 0`
for some `ℓ, x, w`. If, whenever `L s` does not vanish identically, some `ℓ` satisfies
`W(·, ℓ, ·) = L_s(·, ℓ, ·)` with `L_s(v, ℓ, x) ≠ 0` for some `v, x`, then `c_s = 1`. -/
theorem eq_one_of_coefficient_testVector {J V Λ X : Type*} [Fintype J]
    {Wt : J → Type*} [∀ t, AddCommMonoid (Wt t)]
    (E : V → ∀ t, Wt t) (hE : Function.Surjective E)
    (P : ∀ t, Λ → X → Wt t → ℂ) (hP0 : ∀ t ℓ x, P t ℓ x 0 = 0)
    (hPne : ∀ t, ∃ ℓ x w, P t ℓ x w ≠ 0)
    {L : J → V → Λ → X → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hcoef : ∀ v ℓ x t, P t ℓ x (E v t) = κ * L t v ℓ x)
    {W : V → Λ → X → ℂ} (c : J → ℂ)
    (hc : ∀ v ℓ x, W v ℓ x = ∑ t, c t * L t v ℓ x) (s : J)
    (htest : (∃ v ℓ x, L s v ℓ x ≠ 0) →
      ∃ ℓ, (∀ v x, W v ℓ x = L s v ℓ x) ∧ ∃ v x, L s v ℓ x ≠ 0) :
    c s = 1 := by
  classical
  have hsep : ∀ v₀, ∃ v, (∀ t, t ≠ s → ∀ ℓ x, L t v ℓ x = 0) ∧
      ∀ ℓ x, L s v ℓ x = L s v₀ ℓ x := by
    intro v₀
    obtain ⟨v, hv⟩ := hE (Pi.single s (E v₀ s))
    refine ⟨v, fun t ht ℓ x => ?_, fun ℓ x => ?_⟩
    · have h := hcoef v ℓ x t
      rw [hv, Pi.single_eq_of_ne ht, hP0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hκ
    · have h := hcoef v ℓ x s
      rw [hv, Pi.single_eq_same, hcoef v₀ ℓ x s] at h
      exact (mul_left_cancel₀ hκ h).symm
  have hne : ∃ v ℓ x, L s v ℓ x ≠ 0 := by
    obtain ⟨ℓ, x, w, hw⟩ := hPne s
    obtain ⟨v, hv⟩ := hE (Pi.single s w)
    refine ⟨v, ℓ, x, fun h => hw ?_⟩
    have h' := hcoef v ℓ x s
    rw [hv, Pi.single_eq_same, h, mul_zero] at h'
    exact h'
  obtain ⟨ℓ, hW, v₀, x, hne₀⟩ := htest hne
  obtain ⟨v, h0, hs⟩ := hsep v₀
  have h := hc v ℓ x
  rw [hW, Finset.sum_eq_single s (fun t _ ht => by rw [h0 t ht ℓ x, mul_zero])
    (fun h => absurd (Finset.mem_univ s) h), hs ℓ x] at h
  have h' : (c s - 1) * L s v₀ ℓ x = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hne₀)

/-- **Separation of one term of a finite expansion by a decomposition into irreducibles.** Let
`τ_t` (`t` in a finite index type) be smooth irreducible representations of a topological group
`M` with a cofinal family of compact open subgroups, let `E` and `Ed` be surjective maps to the
products of the spaces of the `τ_t` and of their smooth duals, and suppose that
`⟨Ed(ℓ)_t, τ_t(g x) E(v)_t⟩ = κ L t v ℓ x` for a nonzero constant `κ` and a map `g` taking the
value `1`. If `W = Σ_t c_t L_t` and, whenever `L s` does not vanish identically, some `ℓ`
satisfies `W(·, ℓ, ·) = L_s(·, ℓ, ·)` with `L_s(v, ℓ, x) ≠ 0` for some `v, x`, then `c_s = 1`. -/
theorem eq_one_of_decomposition_testVector {J V Λ X M : Type*} [Fintype J]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {Wt : J → Type*} [∀ t, AddCommGroup (Wt t)] [∀ t, Module ℂ (Wt t)]
    {τ : ∀ t, Representation ℂ M (Wt t)} {g : X → M} {E : V → ∀ t, Wt t}
    {Ed : Λ → ∀ t, SmoothDual (τ t)} {L : J → V → Λ → X → ℂ} {κ : ℂ}
    (hcoef : ∀ v ℓ x t, (Ed ℓ t).val (τ t (g x) (E v t)) = κ * L t v ℓ x)
    (hcof : ∀ K : OpenSubgroup M, ∃ K' : OpenSubgroup M, IsCompact (K' : Set M) ∧ K' ≤ K)
    (hτ : ∀ t, IsSmooth (τ t)) (hτirr : ∀ t, (τ t).IsIrreducible) (hg : ∃ x, g x = 1)
    (hE : Function.Surjective E) (hEd : Function.Surjective Ed) (hκ : κ ≠ 0)
    {W : V → Λ → X → ℂ} (c : J → ℂ)
    (hc : ∀ v ℓ x, W v ℓ x = ∑ t, c t * L t v ℓ x) (s : J)
    (htest : (∃ v ℓ x, L s v ℓ x ≠ 0) →
      ∃ ℓ, (∀ v x, W v ℓ x = L s v ℓ x) ∧ ∃ v x, L s v ℓ x ≠ 0) :
    c s = 1 := by
  classical
  refine eq_one_of_coefficient_testVector E hE (fun t ℓ x w => (Ed ℓ t).val (τ t (g x) w))
    (fun t ℓ x => by simp only [map_zero]) (fun t => ?_) hκ hcoef c hc s htest
  have : IsSimpleModule (MonoidAlgebra ℂ M) (τ t).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule (τ t)).mp (hτirr t)
  have : Nontrivial (Wt t) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) (τ t).asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : Wt t)
  obtain ⟨y, hy⟩ : ∃ y : SmoothDual (τ t), y.1 w ≠ 0 := by
    by_contra! h
    apply hw
    apply smoothBidual_injective_of_compact_cofinal hcof (τ t) (hτ t)
    apply Subtype.ext
    apply LinearMap.ext
    intro ℓ
    change ℓ.1 w = ℓ.1 0
    rw [h ℓ, map_zero]
  obtain ⟨ℓ, hℓ⟩ := hEd (Pi.single t y)
  obtain ⟨x, hx⟩ := hg
  refine ⟨ℓ, x, w, ?_⟩
  simpa only [hℓ, Pi.single_eq_same, hx, map_one, Module.End.one_apply] using hy

section Projection

variable {M : Type*} [Group M] [TopologicalSpace M] [NonarchimedeanGroup M]
  [WeaklyLocallyCompactSpace M] {A : Type*} [CommGroup A]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (j : A →* M) (hj : ∀ a, j a ∈ Subgroup.center M)

/-- The projection of an admissible representation onto its unitary part is onto: it fixes
every vector of the unitary part. -/
theorem unitaryWeightProjection_surjective (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ) :
    Function.Surjective (unitaryWeightProjection j hj ρ hρ) :=
  fun x => ⟨x, Subtype.ext (by
    rw [unitaryWeightProjection, subrepresentationProjection_apply]
    exact Submodule.projection_apply_left _ x)⟩

variable {G : Type*} [Group G] (π : Representation ℂ G V) (N : Subgroup G)
  (σ : Representation ℂ M (Jacquet.Coinvariants π N)) (hσ : IsAdmissible σ)

/-- The Jacquet quotient followed by projection onto the unitary weight part
of the given action on the coinvariants. -/
def unitaryJacquetProjection : V →ₗ[ℂ] (unitaryWeightPart j hj σ).toSubmodule :=
  (unitaryWeightProjection j hj σ hσ).toLinearMap.comp (Jacquet.mk π N)

private theorem unitaryJacquetProjection_surjective :
    Function.Surjective (unitaryJacquetProjection j hj π N σ hσ) :=
  (unitaryWeightProjection_surjective j hj σ hσ).comp (Jacquet.mk_surjective π N)

end Projection


open DynamicOppositeStandardIntertwining RationalPointFamily Langlands.Jacquet
open Langlands.Aubert.FiniteProduct (representation)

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
local notation "nₛ" => R.normalizer
set_option hygiene false in
local notation "hnₛ" => R.levi_le
set_option hygiene false in
local notation "decomp" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "closedU" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ =>
  (normalizedInductionFunctor decomp closedU).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "compactTensor" χ => rationalCompactCoefficientTensorEquiv hG hi hν I hKc hPK π χ
set_option hygiene false in
local notation "Indices" => WeylIndex i ν (rootSet i ν I) (rootSet i ν I')
set_option hygiene false in
local notation "Extensions" χ => ∀ s : Indices,
  CExtensionAt hG hi hν I I' hζ hζ' (nₛ s) (hnₛ s) K hKc hRefl hCST hPK π (PM s) χ
set_option hygiene false in
local notation "Jord" => normalizedActionOfModulus (induced χ).representation D.Nbar D.M D.hMNbar
  (standardRadicalModulus i ν (rootSet i ν I'))
set_option hygiene false in
local notation "Jopp" => D.oppositeNormalizedAction (induced χ).representation
  (standardRadicalModulus i ν (rootSet i ν I'))
set_option hygiene false in
local notation "γG" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i)
  K hKc : ℝ) : ℂ)

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 400000 in
/-- **The constants of the weak expansion from the decompositions and the test vectors**, at the
regular points of a set `Q`: if the weak Jacquet decompositions and the test vectors exist at the
regular unitary twists satisfying `Q`, then every family `c_s` expanding the weak coefficients of
pure tensors along the lower coefficients there is `1`. -/
theorem weakExpansionRegularConstantsOn_of_steps [BorelSpace (𝐌 ⧸ CM)]
    (Q : unitaryUnramifiedCharacters νM → Prop)
    (hDec : WeakJacquetRegularDecompositionOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q)
    (hTest : WeakExpansionRegularTestVectorOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q) :
    WeakExpansionRegularConstantsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
      hCST PG hA R PM Q := by
  intro hsq hprop hspec hlift hN χ hχ hQ C K₀ B hB hmem hρ D b hb c hc s
  let : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  have decomposition := hDec hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ
  refine decomposition.elim fun W additiveStructures => ?_
  refine additiveStructures.elim fun _ moduleStructures => ?_
  refine moduleStructures.elim fun _ representations => ?_
  refine representations.elim fun τ hτ => ?_
  have hτadm := hτ.1
  have hτirr := hτ.2.1
  refine hτ.2.2.2.elim fun e duals => ?_
  refine duals.elim fun eDual hcoef => ?_
  let : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
  have hcof : ∀ L : OpenSubgroup D.M, ∃ L' : OpenSubgroup D.M,
      IsCompact (L' : Set D.M) ∧ L' ≤ L := by
    let := (isClosed_standardLeviPoints i ν (rootSet i ν I')).locallyCompactSpace
    exact openSubgroupContainsCompactOpen D.M
  have hγ : γG ≠ 0 := by
    let := hG.smooth
    exact_mod_cast (RationalDynamicSource.gammaReal_pos_of_smooth K hKc
      (CommGroupScheme.groupHom ζ' ≫ i)).ne'
  let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
  have hj (a : rationalPoints A.toGrp) : j a ∈ Subgroup.center D.M :=
    Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
  have hadm := standardCasselmanPairingData_normalizedActions_isAdmissible
    hG hi hν hζ' hB hA hmem (induced χ) hρ
  have hv := unitaryJacquetProjection_surjective j hj (induced χ).representation D.Nbar Jord hadm.1
  have hd := unitaryJacquetProjection_surjective j hj (smoothContragredient (induced χ).representation)
    D.N Jopp hadm.2
  have ht := hTest hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ b hb s
  have sep := eq_one_of_decomposition_testVector (J := Indices) (M := D.M) (Wt := W) (τ := τ)
    (V := ↑(induced χ)) (Λ := SmoothDual (induced χ).representation) (X := RationalPoint F 𝐋.X)
    (g := leviRationalPointHomeomorph i ν I') (κ := γG) hcoef hcof (fun t => (hτadm t).1) hτirr
  have atOne := sep ⟨(leviRationalPointHomeomorph i ν I').symm 1,
    ContinuousMulEquiv.apply_symm_apply _ _⟩
  have he := e.toLinearEquiv.surjective.comp hv
  have heDual := eDual.toLinearEquiv.surjective.comp hd
  have separated := atOne he heDual hγ
    (W := fun v ℓ m => weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m
      (v ⊗ₜ[ℂ] ℓ)) c hc
  refine separated s ?_
  with_unfolding_none exact ht

end Langlands.HarishChandraSchwartz.WeakExpansion

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOnPredicate
import Langlands.Representation.CompactCoefficient.AdmissibleRetraction
import Langlands.Representation.Exponents.ScalarTargetWeightRestriction
import Langlands.Representation.Smooth.Contragredient.Equivalence
import Langlands.Representation.Smooth.MultiplicityFreeProductMap

/-! # Reduction of the weak Jacquet decompositions at a regular point to component maps and a
length bound -/

noncomputable section

namespace Langlands.HarishChandraSchwartz

open Langlands.Aubert.FiniteProduct (representation)

universe uM uA uX uY uI uW

section Generic

variable {M : Type uM} [Group M] [TopologicalSpace M] [NonarchimedeanGroup M]
  [WeaklyLocallyCompactSpace M]

/-- In a weakly locally compact nonarchimedean group the compact open subgroups are cofinal
among the open subgroups. -/
theorem compactOpenCofinal_of_nonarchimedean :
    ∀ K : OpenSubgroup M, ∃ L : OpenSubgroup M, IsCompact (L : Set M) ∧ L ≤ K := by
  intro K
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : M)
  obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (Filter.inter_mem hCn (K.isOpen.mem_nhds K.one_mem))
  exact ⟨L, hC.of_isClosed_subset L.isClosed (fun x hx => (hL hx).1),
    fun x hx => (hL hx).2⟩

variable {ι : Type uI} [Fintype ι] {W : ι → Type uW} [∀ s, AddCommGroup (W s)]
  [∀ s, Module ℂ (W s)]

omit [Fintype ι] in
/-- Smooth contragredients of a family of admissible, irreducible and pairwise inequivalent
representations are irreducible and pairwise inequivalent. -/
theorem smoothContragredient_family_irreducible_inequivalent
    (τ : ∀ s, Representation ℂ M (W s)) (hadm : ∀ s, IsAdmissible (τ s))
    (hirr : ∀ s, (τ s).IsIrreducible) (hne : ∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t))) :
    (∀ s, (smoothContragredient (τ s)).IsIrreducible) ∧
      ∀ s t, s ≠ t → IsEmpty ((smoothContragredient (τ s)).Equiv (smoothContragredient (τ t))) := by
  have hcof := compactOpenCofinal_of_nonarchimedean (M := M)
  refine ⟨fun s => CompactSplitting.isIrreducible_smoothContragredient hcof (τ s) (hadm s)
    (hirr s), fun s t hst => ⟨fun e => ?_⟩⟩
  let bs := (smoothBidual (hadm s).1).ofBijective
    (CompactSplitting.smoothBidual_bijective_of_compact_cofinal hcof (τ s) (hadm s))
  let bt := (smoothBidual (hadm t).1).ofBijective
    (CompactSplitting.smoothBidual_bijective_of_compact_cofinal hcof (τ t) (hadm t))
  exact (hne t s hst.symm).false ((bt.trans (smoothContragredientEquiv e)).trans bs.symm)

variable {A : Type uA} [CommGroup A] (j : A →* M) (hj : ∀ a, j a ∈ Subgroup.center M)
  {V : Type uX} [AddCommGroup V] [Module ℂ V]

omit [WeaklyLocallyCompactSpace M] in
/-- The smooth contragredient of a representation on which the component group acts by a
character `ψ` is acted on by `ψ⁻¹`; unitarity is preserved. -/
theorem smoothContragredient_scalar {Y : Type uW} [AddCommGroup Y]
    [Module ℂ Y] (σ : Representation ℂ M Y) (ψ : A →* ℂˣ)
    (hscalar : ∀ a y, σ (j a) y = ((ψ a : ℂˣ) : ℂ) • y) (a : A) (ℓ : SmoothDual σ) :
    smoothContragredient σ (j a) ℓ = ((ψ⁻¹ a : ℂˣ) : ℂ) • ℓ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have hinv : (j a)⁻¹ = j a⁻¹ := (map_inv j a).symm
  change ℓ.val (σ (j a)⁻¹ y) = ((ψ⁻¹ a : ℂˣ) : ℂ) • ℓ.val y
  rw [hinv, hscalar, map_smul, map_inv, MonoidHom.inv_apply]

/-- The inverse of a unitary character is unitary. -/
theorem norm_inv_character_eq_one (ψ : A →* ℂˣ) (hψ : ∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1) (a : A) :
    ‖((ψ⁻¹ a : ℂˣ) : ℂ)‖ = 1 := by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hψ a, inv_one]

/-- An intertwiner into a representation on which the component group acts by a unitary
character factors through the unitary weight projection. -/
theorem intertwiner_unitaryWeightProjection (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ)
    {Y : Type uW} [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ M Y)
    (ψ : A →* ℂˣ) (hψ : ∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ a y, σ (j a) y = ((ψ a : ℂˣ) : ℂ) • y)
    (f : ρ.IntertwiningMap σ) (x : V) :
    f (unitaryWeightProjection j hj ρ hρ x : V) = f x := by
  have hsum := subrepresentationProjection_add (unitaryWeightPart j hj ρ)
    (nonunitaryWeightPart j hj ρ) (isCompl_unitaryWeightPart j hj ρ hρ) x
  have hzero : f (subrepresentationProjection (nonunitaryWeightPart j hj ρ)
      (unitaryWeightPart j hj ρ) (isCompl_unitaryWeightPart j hj ρ hρ).symm x : V) = 0 :=
    intertwiner_eq_zero_on_excludedWeights ρ σ j hj ψ hscalar
      (fun χ => ∀ a, ‖(χ a : ℂ)‖ = 1) hψ f (Subtype.property _)
  calc f (unitaryWeightProjection j hj ρ hρ x : V)
      = f (unitaryWeightProjection j hj ρ hρ x : V) +
          f (subrepresentationProjection (nonunitaryWeightPart j hj ρ)
            (unitaryWeightPart j hj ρ) (isCompl_unitaryWeightPart j hj ρ hρ).symm x : V) := by
        rw [hzero, add_zero]
    _ = f x := by rw [← map_add]; exact congrArg f hsum

/-- **Multiplicity-free identification of a unitary weight part.** Nonzero intertwiners from an
admissible representation into a finite family of irreducible, pairwise inequivalent
representations with unitary component characters identify the unitary weight part with the
product of the family, provided that part has length at most the number of indices. Through the
identification, the coordinates of the unitary projection of a vector are its images under the
given intertwiners. -/
theorem exists_unitaryWeightPart_equiv_product (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ)
    (τ : ∀ s, Representation ℂ M (W s)) (hirr : ∀ s, (τ s).IsIrreducible)
    (hne : ∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t)))
    (ψ : ι → A →* ℂˣ) (hψ : ∀ s a, ‖((ψ s a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ s a w, τ s (j a) w = ((ψ s a : ℂˣ) : ℂ) • w)
    (f : ∀ s, ρ.IntertwiningMap (τ s)) (hf : ∀ s, f s ≠ 0)
    (hlen : Module.length (MonoidAlgebra ℂ M)
      (unitaryWeightPart j hj ρ).toRepresentation.asModule ≤ Fintype.card ι) :
    ∃ e : (unitaryWeightPart j hj ρ).toRepresentation.Equiv (representation τ),
      ∀ x s, e (unitaryWeightProjection j hj ρ hρ x) s = f s x := by
  let P : (A →* ℂˣ) → Prop := fun χ => ∀ a, ‖(χ a : ℂ)‖ = 1
  let f' : ∀ s, (unitaryWeightPart j hj ρ).toRepresentation.IntertwiningMap (τ s) :=
    fun s => scalarTargetWeightRestriction ρ (τ s) j hj P (f s)
  have hf' (s : ι) : f' s ≠ 0 := by
    intro h0
    apply hf s
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have h1 := intertwiner_unitaryWeightProjection j hj ρ hρ (τ s) (ψ s) (hψ s) (hscalar s)
      (f s) x
    change f s x = 0
    rw [← h1]
    exact congrArg (fun T => T (unitaryWeightProjection j hj ρ hρ x)) h0
  let F : (unitaryWeightPart j hj ρ).toRepresentation.IntertwiningMap (representation τ) :=
    { toLinearMap := LinearMap.pi fun s => (f' s).toLinearMap
      isIntertwining' := fun m => by
        ext x s
        exact LinearMap.congr_fun ((f' s).isIntertwining' m) x }
  have hbij : Function.Bijective F :=
    ((multiplicityFreeProductMap (unitaryWeightPart j hj ρ).toRepresentation τ) hirr hne f'
      hf').2 hlen
  refine ⟨F.ofBijective hbij, fun x s => ?_⟩
  exact intertwiner_unitaryWeightProjection j hj ρ hρ (τ s) (ψ s) (hψ s) (hscalar s) (f s) x

/-- **Multiplicity-free identification of two unitary weight parts and their coefficients.**
Let `α_s` be nonzero intertwiners from an admissible representation `ρ` into a finite family of
admissible, irreducible, pairwise inequivalent representations `τ_s` on which the component
group acts by unitary characters, and `β_s` nonzero intertwiners from an admissible
representation `ρ'` into the smooth contragredients of the `τ_s`. If the unitary weight parts of
`ρ` and `ρ'` have length at most the number of indices, they are identified with the product of
the `τ_s` and with the product of their smooth contragredients, and through these identifications
the matrix coefficients of the unitary projections are those of the images under `α_s` and
`β_s`. -/
theorem exists_unitaryWeightPart_pair_equiv_product {V' : Type uY} [AddCommGroup V']
    [Module ℂ V'] (ρ : Representation ℂ M V) (hρ : IsAdmissible ρ)
    (ρ' : Representation ℂ M V') (hρ' : IsAdmissible ρ')
    (τ : ∀ s, Representation ℂ M (W s)) (hτ : ∀ s, IsAdmissible (τ s))
    (hirr : ∀ s, (τ s).IsIrreducible) (hne : ∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t)))
    (ψ : ι → A →* ℂˣ) (hψ : ∀ s a, ‖((ψ s a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ s a w, τ s (j a) w = ((ψ s a : ℂˣ) : ℂ) • w)
    (α : ∀ s, ρ.IntertwiningMap (τ s)) (hα : ∀ s, α s ≠ 0)
    (β : ∀ s, ρ'.IntertwiningMap (smoothContragredient (τ s))) (hβ : ∀ s, β s ≠ 0)
    (hlen : Module.length (MonoidAlgebra ℂ M)
      (unitaryWeightPart j hj ρ).toRepresentation.asModule ≤ Nat.card ι)
    (hlen' : Module.length (MonoidAlgebra ℂ M)
      (unitaryWeightPart j hj ρ').toRepresentation.asModule ≤ Nat.card ι) :
    ∃ (e : (unitaryWeightPart j hj ρ).toRepresentation.Equiv (representation τ))
      (eDual : (unitaryWeightPart j hj ρ').toRepresentation.Equiv
        (representation (fun s => smoothContragredient (τ s)))),
      ∀ (x : V) (x' : V') (s : ι) (g : M),
        (eDual (unitaryWeightProjection j hj ρ' hρ' x') s).val
            (τ s g (e (unitaryWeightProjection j hj ρ hρ x) s)) =
          (β s x').val (τ s g (α s x)) := by
  rw [Nat.card_eq_fintype_card] at hlen hlen'
  obtain ⟨e, he⟩ := exists_unitaryWeightPart_equiv_product j hj ρ hρ τ hirr hne ψ hψ hscalar
    α hα hlen
  obtain ⟨hirr', hne'⟩ := smoothContragredient_family_irreducible_inequivalent τ hτ hirr hne
  obtain ⟨eDual, heDual⟩ := exists_unitaryWeightPart_equiv_product j hj ρ' hρ'
    (fun s => smoothContragredient (τ s)) hirr' hne' (fun s => (ψ s)⁻¹)
    (fun s => norm_inv_character_eq_one (ψ s) (hψ s))
    (fun s => smoothContragredient_scalar j (τ s) (ψ s) (hscalar s)) β hβ hlen'
  exact ⟨e, eDual, fun x x' s g => by rw [he, heDual]⟩

end Generic

end Langlands.HarishChandraSchwartz

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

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

variable (Q : unitaryUnramifiedCharacters νM → Prop)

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
set_option maxHeartbeats 3000000 in
/-- **The component maps at the regular points of a set `Q`** (Waldspurger V.1.1, proof,
assertion (1) and the definition of `c_{P'|P}(s, ω)`). Under the hypotheses of
`WeakJacquetRegularDecompositionOnStatement` there are a finite family of admissible,
irreducible, pairwise inequivalent representations `τ_s` of `M'(F)` indexed by the Weyl indices,
on which the split component `A(F)` of `M'` acts by unitary characters, and nonzero intertwiners
`α_s` from the ordinary normalized Jacquet module of the induced representation to `τ_s` and
`β_s` from the opposite normalized Jacquet module of its smooth dual to the smooth dual of
`τ_s`, such that the matrix coefficient of `α_s` of the Jacquet class of `v` and `β_s` of the
Jacquet class of `ℓ` at `m'` is `γ(G|M')` times the lower coefficient at `m'` of the value of
`C s` on the compact picture of `v ⊗ ℓ`. -/
def WeakJacquetRegularMapsOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  letI : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : Extensions χ) {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (_ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
    ∃ (W : Indices → Type (max u uV)) (_ : ∀ s, AddCommGroup (W s)) (_ : ∀ s, Module ℂ (W s))
      (τ : ∀ s, Representation ℂ D.M (W s)),
      (∀ s, IsAdmissible (τ s)) ∧ (∀ s, (τ s).IsIrreducible) ∧
      (∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t))) ∧
      ∃ ψ : Indices → rationalPoints A.toGrp →* ℂˣ,
        (∀ s a, ‖((ψ s a : ℂˣ) : ℂ)‖ = 1) ∧
        (∀ s a (w : W s), τ s (j a) w = ((ψ s a : ℂˣ) : ℂ) • w) ∧
      ∃ (α : ∀ s, Representation.IntertwiningMap Jord (τ s))
        (β : ∀ s, Representation.IntertwiningMap Jopp (smoothContragredient (τ s))),
        (∀ s, α s ≠ 0) ∧ (∀ s, β s ≠ 0) ∧
        ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation) (m : RationalPoint F 𝐋.X)
          (s : Indices),
          (β s (Jacquet.mk _ D.N ℓ)).val
              (τ s (leviRationalPointHomeomorph i ν I' m)
                (α s (Jacquet.mk (induced χ).representation D.Nbar v))) =
            γG * lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
              ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **The length of the unitary weight parts at a regular point** (Waldspurger V.1.1, proof,
with Lemmas III.3.2 and III.3.3). For `π` square integrable modulo the split centre, a regular
unitary twist `χ`, an adapted compact-open normal basis and admissibility of the induced
representation, the unitary weight parts of the ordinary normalized Jacquet module of the induced
representation and of the opposite normalized Jacquet module of its smooth dual, for
`standardCasselmanPairingData`, have length at most the number of Weyl indices as modules over
the group algebra of `M'(F)`. -/
def WeakJacquetRegularLengthStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj,
  ∀ {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (_ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    letI : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
    let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
    have hj (a : rationalPoints A.toGrp) : j a ∈ Subgroup.center D.M :=
      Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
    Module.length (MonoidAlgebra ℂ D.M) (unitaryWeightPart j hj Jord).toRepresentation.asModule ≤
        Nat.card Indices ∧
      Module.length (MonoidAlgebra ℂ D.M) (unitaryWeightPart j hj Jopp).toRepresentation.asModule ≤
        Nat.card Indices

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 2000000 in
/-- The component maps and the length bound give the weak Jacquet decompositions at the regular
points of `Q`: the multiplicity-free product argument, applied to the restrictions of `α_s` and
of `β_s` to the unitary weight parts, identifies these parts with the product of the `τ_s` and
with the product of their smooth duals. -/
theorem weakJacquetRegularDecompositionOn_of_maps_length [BorelSpace (𝐌 ⧸ CM)]
    (hMaps : WeakJacquetRegularMapsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q)
    (hLen : WeakJacquetRegularLengthStatement hG hi hν I I' hζ' sc hs π mu hA) :
    WeakJacquetRegularDecompositionOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q := by
  intro hsq hprop hspec hlift hN χ hχ hQ C K₀ B hB hmem hρ D hadm j hj
  let : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
  let : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  -- Destructuring an application directly is slow here; name each result first.
  have hM := hMaps hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ
  obtain ⟨W, i1, i2, τ, hrest⟩ := hM
  obtain ⟨hτadm, hirr, hne, hrest2⟩ := hrest
  obtain ⟨ψ, hψ, hscalar, hrest3⟩ := hrest2
  obtain ⟨α, β, hα, hβ, hcoef⟩ := hrest3
  have hlen := hLen hsq χ hχ hB hmem hρ
  have hP := exists_unitaryWeightPart_pair_equiv_product j hj Jord hadm.1
    Jopp hadm.2 τ hτadm hirr hne ψ hψ hscalar α hα β hβ hlen.1 hlen.2
  obtain ⟨e, hP2⟩ := hP
  obtain ⟨eDual, hpair⟩ := hP2
  refine ⟨W, i1, i2, τ, hτadm, hirr, hne, e, eDual, ?_⟩
  intro v ℓ m s
  exact (hpair (Jacquet.mk (induced χ).representation D.Nbar v) (Jacquet.mk _ D.N ℓ) s
    (leviRationalPointHomeomorph i ν I' m)).trans (hcoef v ℓ m s)

end Langlands.HarishChandraSchwartz.WeakExpansion

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitDensitySymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDensitySignProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacket
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierTransform
import Langlands.Representation.Plancherel.DiscreteSeriesOrbitSymmetry
import Langlands.Representation.Unitary.CentralSubgroupForm

/-! # The orbit comparisons of VIII.2.2 at the source compact -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV uX uD

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.Plancherel

/-! ### Orbit classes under an equivariant permutation -/

section OrbitClassEquiv

variable {X : Type uX} {D : Type uD} [Group X] [MulAction X D]
  (Ψ : D ≃ D) (τ : X ≃* X) (hΨ : ∀ (z : X) (x : D), Ψ (z • x) = τ z • Ψ x)

include hΨ in
/-- A permutation that is equivariant over an automorphism of the acting group preserves the
orbit relation. -/
theorem orbitRel_iff_of_equivariant (x y : D) :
    MulAction.orbitRel X D x y ↔ MulAction.orbitRel X D (Ψ x) (Ψ y) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨τ z, (hΨ z y).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨τ.symm z, Ψ.injective ?_⟩
    rw [hΨ, τ.apply_symm_apply]
    exact hz

/-- The permutation of the orbit classes induced by an equivariant permutation. -/
def orbitClassEquiv : MulAction.orbitRel.Quotient X D ≃ MulAction.orbitRel.Quotient X D :=
  Quotient.congr Ψ (orbitRel_iff_of_equivariant Ψ τ hΨ)

theorem orbitClassEquiv_mk (x : D) :
    orbitClassEquiv Ψ τ hΨ (Quotient.mk _ x) = Quotient.mk _ (Ψ x) :=
  rfl

/-- If the induced permutation sends the class of `x` to the class of `y`, then `Ψ x` lies in
the orbit of `y`. -/
theorem mem_orbit_of_orbitClassEquiv (x y : D)
    (h : orbitClassEquiv Ψ τ hΨ (Quotient.mk _ x) = Quotient.mk _ y) :
    Ψ x ∈ MulAction.orbit X y :=
  MulAction.orbitRel_apply.mp (Quotient.exact ((orbitClassEquiv_mk Ψ τ hΨ x).symm.trans h))

end OrbitClassEquiv

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

local instance properOrbitLeviLocallyCompact (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (levi p) :=
  (isClosed_levi_of_model (chosenLeviModel p)).locallyCompactSpace

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ t, IsAffine (T t).X.left]
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (muM : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (muM t).IsHaarMeasure] [∀ t, (muM t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)

set_option hygiene false in
local notation "Orb(" p ")" =>
  OrbitClass.{u, uV} (chosenLeviModel (p)) (a (p)) (ha (p)) (muM (p))
set_option hygiene false in
local notation "CM(" p ")" => (chosenLeviModel (p)).splitCenter (a (p))
set_option hygiene false in
local notation "hCM(" p ")" => (chosenLeviModel (p)).splitCenter_le_center (a (p)) (ha (p))
set_option hygiene false in
local notation "νM(" p ")" => (chosenLeviModel (p)).normCharacters
set_option hygiene false in
local notation "DS(" p ")" => DiscreteSeriesClass.{u, uV} (CM(p)) (hCM(p)) (muM (p))
set_option hygiene false in
local notation "XM(" p ")" => unitaryUnramifiedCharacters (νM(p))
set_option hygiene false in
local notation "hcof(" p ")" => RationalSemistandard.compactOpenCofinal (p) (d (p))
set_option hygiene false in
local notation "lam(" p ")" =>
  SourceMeasure.unitaryCharacterHaar (chosenLeviModel (p)) (a (p)) (ha (p)) (hindex (p))

/-- The discrete-series class of the chosen representative of an orbit class. -/
abbrev orbitBase (p : SemistandardSpectralIndex i) (O : Orb(p)) : DS(p) :=
  discreteSeriesClass (CM(p)) (hCM(p)) (muM p)
    (orbitRepresentative (chosenLeviModel p) (a p) (ha p) (muM p) O)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel p) (a p) (ha p) (muM p) O)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
theorem mk_orbitBase (p : SemistandardSpectralIndex i) (O : Orb(p)) :
    (Quotient.mk _ (orbitBase a ha muM p O) : Orb(p)) = O :=
  mk_discreteSeriesClass_orbitRepresentative (chosenLeviModel p) (a p) (ha p) (muM p) O

/-! ### Transport of orbit measures -/

omit [∀ t, (muM t).IsInvInvariant] in
/-- An orbit homeomorphism built from an equivariant permutation of the classes preserves the
normalized orbit measures once the character Haar measure is invariant under the induced
affine maps of the character group. -/
theorem measurePreserving_orbitHomeomorph (p : SemistandardSpectralIndex i) (O O' : Orb(p))
    (Ψ : DS(p) ≃ DS(p)) (τ : XM(p) ≃* XM(p)) (hτ : Continuous τ) (hτ' : Continuous τ.symm)
    (hΨ : ∀ (z : XM(p)) (x : DS(p)), Ψ (z • x) = τ z • Ψ x)
    (hω : Ψ (orbitBase a ha muM p O) ∈
      discreteSeriesOrbit (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O'))
    (hlam : ∀ s : XM(p), Measure.map (fun z => τ z * s) (lam(p)) = lam(p)) :
    MeasurePreserving
      (discreteSeriesOrbitHomeomorph' (CM(p)) (hCM(p)) (muM p) Ψ τ hτ hτ' hΨ
        (orbitBase a ha muM p O) (orbitBase a ha muM p O') hω)
      (componentOrbitMeasure a ha muM hindex ⟨p, O⟩)
      (componentOrbitMeasure a ha muM hindex ⟨p, O'⟩) := by
  have : Finite (discreteSeriesStabilizer (CM(p)) (hCM(p)) (muM p) (νM(p))
      (orbitBase a ha muM p O)) :=
    SourceMeasure.finite_literalDiscreteSeriesStabilizer (chosenLeviModel p) (a p) (ha p)
      (hindex p) (muM p) (orbitBase a ha muM p O)
  have : Finite (discreteSeriesStabilizer (CM(p)) (hCM(p)) (muM p) (νM(p))
      (orbitBase a ha muM p O')) :=
    SourceMeasure.finite_literalDiscreteSeriesStabilizer (chosenLeviModel p) (a p) (ha p)
      (hindex p) (muM p) (orbitBase a ha muM p O')
  obtain ⟨s, hs⟩ : ∃ s : XM(p), s • orbitBase a ha muM p O' = Ψ (orbitBase a ha muM p O) :=
    id hω
  unfold componentOrbitMeasure
  rw [SourceMeasure.normalizedOrbitMeasure_eq, SourceMeasure.normalizedOrbitMeasure_eq]
  exact measurePreserving_discreteSeriesOrbitTransport (CM(p)) (hCM(p)) (muM p) Ψ τ.toMonoidHom
    hΨ hτ _ _ hω
    (nat_card_discreteSeriesStabilizer_eq (CM(p)) (hCM(p)) (muM p) Ψ τ hΨ _ _ hω) _ s hs
    (hlam s)

omit [LocallyOfFiniteType G.X.hom] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsHaarMeasure] in
/-- The source character measure is invariant under `z ↦ z⁻¹ s`. -/
theorem map_inv_mul_unitaryCharacterHaar (p : SemistandardSpectralIndex i) (s : XM(p)) :
    Measure.map (fun z => (MulEquiv.inv (XM(p))) z * s) (lam(p)) = lam(p) := by
  have : CompactSpace (XM(p)) :=
    (chosenLeviModel p).unitaryCoordinates.symm.toHomeomorph.compactSpace
  have h1 : (fun z => (MulEquiv.inv (XM(p))) z * s) = (fun z => z * s) ∘ (fun z => z⁻¹) := rfl
  rw [h1, ← Measure.map_map (continuous_mul_const s).measurable continuous_inv.measurable,
    Measure.map_inv_eq_self, map_mul_right_eq_self]

omit [LocallyOfFiniteType G.X.hom] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsHaarMeasure] in
/-- The source character measure is invariant under translations. -/
theorem map_mul_unitaryCharacterHaar (p : SemistandardSpectralIndex i) (s : XM(p)) :
    Measure.map (fun z => (MulEquiv.refl (XM(p))) z * s) (lam(p)) = lam(p) :=
  map_mul_right_eq_self _ s

/-! ### The contragredient -/

/-- The smooth contragredient on the discrete-series classes at `p`. -/
abbrev checkClass (p : SemistandardSpectralIndex i) : DS(p) ≃ DS(p) :=
  DiscreteSeriesClass.contragredientEquiv (CM(p)) (hCM(p)) (muM p) (hcof(p))

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem checkClass_smul (p : SemistandardSpectralIndex i) (z : XM(p)) (x : DS(p)) :
    checkClass a ha muM d p (z • x) = (MulEquiv.inv (XM(p))) z • checkClass a ha muM d p x :=
  DiscreteSeriesClass.contragredient_smul (CM(p)) (hCM(p)) (muM p) (hcof(p)) (νM(p)) z x

/-- The contragredient permutation of the orbit classes at `p`. -/
def checkOrbitEquiv (p : SemistandardSpectralIndex i) : Orb(p) ≃ Orb(p) :=
  orbitClassEquiv (checkClass a ha muM d p) (MulEquiv.inv _) (checkClass_smul a ha muM d p)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem checkClass_mem_orbit (p : SemistandardSpectralIndex i) (O : Orb(p)) :
    checkClass a ha muM d p (orbitBase a ha muM p O) ∈
      discreteSeriesOrbit (CM(p)) (hCM(p)) (muM p) (νM(p))
        (orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O)) := by
  have h1 := mk_orbitBase a ha muM p O
  have h2 := mk_orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O)
  exact mem_orbit_of_orbitClassEquiv _ _ (checkClass_smul a ha muM d p) _ _ (by
    rw [h1, h2]
    rfl)

/-- The contragredient homeomorphism between the orbit of `O` and the orbit of its image. -/
def checkPointEquiv (p : SemistandardSpectralIndex i) (O : Orb(p)) :
    GlobalForm.OrbitPoint a ha muM ⟨p, O⟩ ≃ₜ
      GlobalForm.OrbitPoint a ha muM ⟨p, checkOrbitEquiv a ha muM d p O⟩ :=
  discreteSeriesOrbitHomeomorph' (CM(p)) (hCM(p)) (muM p) (checkClass a ha muM d p)
    (MulEquiv.inv _) continuous_inv continuous_inv (checkClass_smul a ha muM d p) _ _
    (checkClass_mem_orbit a ha muM d p O)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem checkPointEquiv_orbitMap (p : SemistandardSpectralIndex i) (O : Orb(p)) (s : XM(p))
    (hs : s • orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O) =
      checkClass a ha muM d p (orbitBase a ha muM p O)) (z : XM(p)) :
    checkPointEquiv a ha muM d p O
        (discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O) z) =
      discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p))
        (orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O)) (z⁻¹ * s) :=
  Subtype.ext (by
    change checkClass a ha muM d p (z • orbitBase a ha muM p O) =
      (z⁻¹ * s) • orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O)
    rw [checkClass_smul, mul_smul, hs]
    rfl)

/-- The smooth contragredient of an actual representative, in the image orbit. -/
def checkRepresentative (p : SemistandardSpectralIndex i) (O : Orb(p))
    (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    ComponentOrbitRepresentative a ha muM ⟨p, checkOrbitEquiv a ha muM d p O⟩ :=
  ⟨IrreducibleAdmissibleRep.contragredient (hcof(p)) A.val, by
    obtain ⟨z, hz⟩ :=
      (checkPointEquiv a ha muM d p O (componentOrbitPoint a ha muM ⟨p, O⟩ A)).property
    exact ⟨z, congrArg Subtype.val hz⟩⟩

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem checkPointEquiv_componentOrbitPoint (p : SemistandardSpectralIndex i) (O : Orb(p))
    (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    checkPointEquiv a ha muM d p O (componentOrbitPoint a ha muM ⟨p, O⟩ A) =
      componentOrbitPoint a ha muM ⟨p, checkOrbitEquiv a ha muM d p O⟩
        (checkRepresentative a ha muM d p O A) :=
  rfl

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem componentFormalDegree_checkRepresentative (p : SemistandardSpectralIndex i)
    (O : Orb(p)) (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    componentFormalDegree a ha muM d ⟨p, O⟩ A =
      componentFormalDegree a ha muM d ⟨p, checkOrbitEquiv a ha muM d p O⟩
        (checkRepresentative a ha muM d p O A) :=
  (representationFormalDegree_smoothContragredient (CM(p)) (hCM(p)) (muM p) (hcof(p))
    _ _ _ _).symm

section Density

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {K : OpenSubgroup (rationalPoints G)} (hKs : WeakExpansion.IsSpecialVertexCompact ν hi K)
  (rs : ∀ t : SemistandardSpectralIndex i, CocharacterPresentation hG t)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha muM,
    OrbitPacketData (rs t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2))
  (hQ : ∀ t, (Q t).compact = K)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
include hν hKs hQ in
/-- The density at the contragredient orbit point equals the density at the original point. -/
theorem componentDensity_checkPointEquiv (p : SemistandardSpectralIndex i) (O : Orb(p))
    (omega : GlobalForm.OrbitPoint a ha muM ⟨p, O⟩) :
    GlobalForm.componentDensity hG a ha muM rs Q ⟨p, checkOrbitEquiv a ha muM d p O⟩
        (checkPointEquiv a ha muM d p O omega) =
      GlobalForm.componentDensity hG a ha muM rs Q ⟨p, O⟩ omega := by
  obtain ⟨s, hs⟩ : ∃ s : XM(p), s • orbitBase a ha muM p (checkOrbitEquiv a ha muM d p O) =
      checkClass a ha muM d p (orbitBase a ha muM p O) :=
    checkClass_mem_orbit a ha muM d p O
  obtain ⟨z, rfl⟩ : ∃ z : XM(p),
      discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O) z =
        omega := by
    obtain ⟨z, hz⟩ := omega.property
    exact ⟨z, Subtype.ext hz⟩
  rw [checkPointEquiv_orbitMap a ha muM d p O s hs z]
  unfold GlobalForm.componentDensity
  exact SourceForm.orbitDensity_contragredient hG (chosenLeviModel p) (rs p) (a p) (ha p) (muM p)
    _ _ (Q ⟨p, O⟩) (hcof(p))
    (fun x hx => by
      rw [hQ] at hx ⊢
      exact specialVertexCompact_parabolic_split hG hi hν hKs (rs p).cocharacter x hx)
    (fun x hx => by
      rw [hQ] at hx ⊢
      exact specialVertexCompact_oppositeParabolic_split hG hi hν hKs (rs p).cocharacter x hx)
    _ _ (Q ⟨p, checkOrbitEquiv a ha muM d p O⟩) ((hQ _).trans (hQ _).symm) s hs z

/-- The contragredient orbit symmetry, for any relation satisfied by a square-integrable
representative and its smooth contragredient. -/
def checkSymmetry (rel : ∀ p : SemistandardSpectralIndex i,
      IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p) →
        IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p) → Prop)
    (hrel : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup (CM(p)) (hCM(p)) A.obj.representation (muM p) →
        rel p A (IrreducibleAdmissibleRep.contragredient (hcof(p)) A)) :
    ProperOrbitSymmetry a ha muM d hindex hG rs Q (checkOrbitEquiv a ha muM d) rel where
  pointEquiv p _ O := checkPointEquiv a ha muM d p O
  measurePreserving p _ O :=
    measurePreserving_orbitHomeomorph a ha muM hindex p O _ (checkClass a ha muM d p)
      (MulEquiv.inv _) continuous_inv continuous_inv (checkClass_smul a ha muM d p)
      (checkClass_mem_orbit a ha muM d p O) (map_inv_mul_unitaryCharacterHaar a ha hindex p)
  representative p _ O A :=
    ⟨checkRepresentative a ha muM d p O A, checkPointEquiv_componentOrbitPoint a ha muM d p O A,
      hrel p A.val (unitaryOrbitRepresentative_isDiscreteSeries (νM(p))
        (orbitRepresentative (chosenLeviModel p) (a p) (ha p) (muM p) O) (CM(p)) (hCM(p))
        (muM p) (orbitRepresentative_isSquareIntegrable (chosenLeviModel p) (a p) (ha p)
          (muM p) O) A),
      componentFormalDegree_checkRepresentative a ha muM d p O A⟩
  density_eq p _ O omega :=
    componentDensity_checkPointEquiv a ha muM d hG hi hν hKs rs Q hQ p O omega

end Density

/-! ### The complex conjugate -/

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (muM t).IsInvInvariant] in
/-- The conjugate of a square-integrable irreducible representation is equivalent to its
smooth contragredient. -/
theorem nonempty_conjEquiv_contragredient (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (hsq : IsSquareIntegrableModCentralSubgroup (CM(p)) (hCM(p)) A.obj.representation
      (muM p)) :
    Nonempty ((ConjSpace.rep A.obj.representation).Equiv
      (IrreducibleAdmissibleRep.contragredient (hcof(p)) A).obj.representation) := by
  have : SecondCountableTopology (levi p) :=
    TopologicalSpace.Subtype.secondCountableTopology (levi p : Set (rationalPoints G))
  let : MeasurableSpace (levi p ⧸ Subgroup.center (levi p)) := borel _
  have : BorelSpace (levi p ⧸ Subgroup.center (levi p)) := ⟨rfl⟩
  exact ⟨conjEquivSmoothContragredient (hcof(p))
    (squareIntegrableCentralSubgroupForm (CM(p)) (hCM(p)) (hcof(p))
      (levi_modularCharacter (chosenLeviModel p)) A.property.1 (muM p) hsq) hsq.1⟩

/-! ### Ambient twists -/

/-- The restriction of an ambient unitary unramified character to the literal Levi at `p`. -/
abbrev twistCharacter (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) : XM(p) :=
  SourceForm.ambientCharacterRestrict (chosenLeviModel p) χ0

omit [LocallyOfFiniteType G.X.hom] in
theorem twistCharacter_toMonoidHom (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) :
    (twistCharacter χ0 p).val.toMonoidHom = χ0.val.toMonoidHom.comp (levi p).subtype :=
  MonoidHom.ext fun x => SourceForm.ambientCharacterRestrict_apply (chosenLeviModel p) χ0 x

theorem twistCharacter_isOpen_ker (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) :
    IsOpen ((χ0.val.toMonoidHom.comp (levi p).subtype).ker : Set (levi p)) := by
  rw [← twistCharacter_toMonoidHom]
  exact unramifiedCharacter_isOpen_ker (νM(p))
    ⟨(twistCharacter χ0 p).val, (twistCharacter χ0 p).property.1⟩

/-- Translation by the restricted ambient character on the discrete-series classes. -/
abbrev twistClass (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) : DS(p) ≃ DS(p) :=
  MulAction.toPerm (twistCharacter χ0 p)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
theorem twistClass_smul (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (z : XM(p)) (x : DS(p)) :
    twistClass a ha muM χ0 p (z • x) = (MulEquiv.refl (XM(p))) z • twistClass a ha muM χ0 p x := by
  change twistCharacter χ0 p • z • x = z • twistCharacter χ0 p • x
  rw [smul_smul, smul_smul, mul_comm]

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
theorem twistClass_mem_orbit (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p)) :
    twistClass a ha muM χ0 p (orbitBase a ha muM p O) ∈
      discreteSeriesOrbit (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O) :=
  ⟨twistCharacter χ0 p, rfl⟩

/-- Translation by the restricted ambient character, as a homeomorphism of an orbit. -/
def twistPointEquiv (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p)) :
    GlobalForm.OrbitPoint a ha muM ⟨p, O⟩ ≃ₜ GlobalForm.OrbitPoint a ha muM ⟨p, O⟩ :=
  discreteSeriesOrbitHomeomorph' (CM(p)) (hCM(p)) (muM p) (twistClass a ha muM χ0 p)
    (MulEquiv.refl _) continuous_id continuous_id (twistClass_smul a ha muM χ0 p) _ _
    (twistClass_mem_orbit a ha muM χ0 p O)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
theorem twistPointEquiv_orbitMap (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p)) (z : XM(p)) :
    twistPointEquiv a ha muM χ0 p O
        (discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O) z) =
      discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O)
        (z * twistCharacter χ0 p) :=
  Subtype.ext (by
    change twistCharacter χ0 p • z • orbitBase a ha muM p O =
      (z * twistCharacter χ0 p) • orbitBase a ha muM p O
    rw [smul_smul, mul_comm])

/-- The twist of an actual representative by the ambient character restricted to the Levi. -/
def twistRepresentative (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p))
    (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    ComponentOrbitRepresentative a ha muM ⟨p, O⟩ :=
  ⟨IrreducibleAdmissibleRep.twist (χ0.val.toMonoidHom.comp (levi p).subtype)
      (twistCharacter_isOpen_ker χ0 p) A.val, by
    obtain ⟨z, hz⟩ :=
      (twistPointEquiv a ha muM χ0 p O (componentOrbitPoint a ha muM ⟨p, O⟩ A)).property
    refine ⟨z, (congrArg Subtype.val hz).trans ?_⟩
    show SmoothDualClass.twist (twistCharacter χ0 p).val.toMonoidHom _ (Quotient.mk _ A.val) =
      SmoothDualClass.twist _ (twistCharacter_isOpen_ker χ0 p) (Quotient.mk _ A.val)
    exact SmoothDualClass.twist_congr (twistCharacter_toMonoidHom χ0 p) _ _ _⟩

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
theorem twistPointEquiv_componentOrbitPoint (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p))
    (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    twistPointEquiv a ha muM χ0 p O (componentOrbitPoint a ha muM ⟨p, O⟩ A) =
      componentOrbitPoint a ha muM ⟨p, O⟩ (twistRepresentative a ha muM χ0 p O A) :=
  Subtype.ext (Subtype.ext (by
    show SmoothDualClass.twist (twistCharacter χ0 p).val.toMonoidHom _ (Quotient.mk _ A.val) =
      SmoothDualClass.twist _ (twistCharacter_isOpen_ker χ0 p) (Quotient.mk _ A.val)
    exact SmoothDualClass.twist_congr (twistCharacter_toMonoidHom χ0 p) _ _ _))

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal] in
theorem componentFormalDegree_twistRepresentative (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p))
    (A : ComponentOrbitRepresentative a ha muM ⟨p, O⟩) :
    componentFormalDegree a ha muM d ⟨p, O⟩ A =
      componentFormalDegree a ha muM d ⟨p, O⟩ (twistRepresentative a ha muM χ0 p O A) :=
  (representationFormalDegree_unitaryTwist (CM(p)) (hCM(p)) (muM p) (hcof(p))
    (χ0.val.toMonoidHom.comp (levi p).subtype) (twistCharacter_isOpen_ker χ0 p)
    (fun g => χ0.property.2 (g : rationalPoints G)) _ _).symm

section Twist

variable (hG : IsConnectedReductive G)
  (rs : ∀ t : SemistandardSpectralIndex i, CocharacterPresentation hG t)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha muM,
    OrbitPacketData (rs t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2))

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
/-- The density is invariant under translation by a restricted ambient character. -/
theorem componentDensity_twistPointEquiv (χ0 : rationalUnitaryUnramifiedCharacters G)
    (p : SemistandardSpectralIndex i) (O : Orb(p))
    (omega : GlobalForm.OrbitPoint a ha muM ⟨p, O⟩) :
    GlobalForm.componentDensity hG a ha muM rs Q ⟨p, O⟩ (twistPointEquiv a ha muM χ0 p O omega) =
      GlobalForm.componentDensity hG a ha muM rs Q ⟨p, O⟩ omega := by
  obtain ⟨z, rfl⟩ : ∃ z : XM(p),
      discreteSeriesOrbitMap (CM(p)) (hCM(p)) (muM p) (νM(p)) (orbitBase a ha muM p O) z =
        omega := by
    obtain ⟨z, hz⟩ := omega.property
    exact ⟨z, Subtype.ext hz⟩
  rw [twistPointEquiv_orbitMap a ha muM χ0 p O z]
  unfold GlobalForm.componentDensity
  exact SourceForm.orbitDensity_ambient hG (chosenLeviModel p) (rs p) (a p) (ha p) (muM p)
    _ _ (Q ⟨p, O⟩) χ0 z

/-- The orbit symmetry of an ambient unitary unramified twist. -/
def twistSymmetry (χ0 : rationalUnitaryUnramifiedCharacters G) :
    ProperOrbitSymmetry a ha muM d hindex hG rs Q (fun _ => Equiv.refl _) fun p A B =>
      Nonempty ((Langlands.twist (χ0.val.toMonoidHom.comp (levi p).subtype)
        A.obj.representation).Equiv B.obj.representation) where
  pointEquiv p _ O := twistPointEquiv a ha muM χ0 p O
  measurePreserving p _ O :=
    measurePreserving_orbitHomeomorph a ha muM hindex p O O (twistClass a ha muM χ0 p)
      (MulEquiv.refl _) continuous_id continuous_id (twistClass_smul a ha muM χ0 p)
      (twistClass_mem_orbit a ha muM χ0 p O) (map_mul_unitaryCharacterHaar a ha hindex p)
  representative p _ O A :=
    ⟨twistRepresentative a ha muM χ0 p O A, twistPointEquiv_componentOrbitPoint a ha muM χ0 p O A,
      ⟨Representation.Equiv.refl _⟩, componentFormalDegree_twistRepresentative a ha muM d χ0 p O A⟩
  density_eq p _ O omega := componentDensity_twistPointEquiv a ha muM hG rs Q χ0 p O omega

end Twist

/-! ### Assembly -/

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {K : OpenSubgroup (rationalPoints G)} (hKs : WeakExpansion.IsSpecialVertexCompact ν hi K)
  (rs : ∀ t : SemistandardSpectralIndex i, CocharacterPresentation hG t)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha muM,
    OrbitPacketData (rs t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2))
  (hQ : ∀ t, (Q t).compact = K)

omit [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, (muM t).IsInvInvariant] in
include hi in
/-- The density is real: it is even nonnegative. -/
theorem properOrbitDensityReal : ProperOrbitDensityRealStatement a ha muM hG rs Q := by
  intro t _ omega
  obtain ⟨b, -, hb⟩ := (rationalSemistandardDensitySign hG hi a ha muM rs Q).1 t omega
  rw [hb, Complex.conj_ofReal]

include hν hKs hQ in
/-- The orbit comparisons of VIII.2.2 on the proper components, when every packet uses one
special-vertex compact. -/
theorem properOrbitSymmetry : ProperOrbitSymmetryStatement a ha muM d hindex hG rs Q :=
  ⟨⟨checkOrbitEquiv a ha muM d,
      ⟨checkSymmetry a ha muM d hindex hG hi hν hKs rs Q hQ _
        (fun _ _ _ => ⟨Representation.Equiv.refl _⟩)⟩⟩,
    ⟨checkOrbitEquiv a ha muM d,
      ⟨checkSymmetry a ha muM d hindex hG hi hν hKs rs Q hQ _
        (fun p A hsq => nonempty_conjEquiv_contragredient a ha muM d p A hsq)⟩⟩,
    fun χ0 => ⟨twistSymmetry a ha muM d hindex hG rs Q χ0⟩,
    properOrbitDensityReal a ha muM hG hi rs Q⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- **Remarque VIII.2.2 at the source compact.** On the proper components the smooth
contragredient, the complex conjugate and every ambient unitary unramified twist act on the
orbits compatibly with the normalized orbit measures, the formal degrees and the density, and
the density is real. -/
theorem rationalSourceProperOrbitSymmetry :
    RationalSourceProperOrbitSymmetryStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hK _ hKs T _ a ha _ _ _ _ mu _ _ d _ _ hindex rs Q hQ
  exact GlobalSynthesis.properOrbitSymmetry a ha mu d hindex hG hi hν hKs rs Q hQ

end Langlands.HarishChandraSchwartz

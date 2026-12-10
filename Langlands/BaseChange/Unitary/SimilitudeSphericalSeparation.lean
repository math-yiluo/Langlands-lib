import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Elementary traces and spherical separation for unitary similitude groups -/

noncomputable section

open CategoryTheory MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Group.RelativeWeyl
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] (B : BorelData G)

/-- The level saturation of the compact torus coset `t (T ∩ K)` in the `σ`-component.
The identity automorphism gives the ordinary saturation. -/
def elementarySupport (σ : MulAut G) (t : B.borel.M) : Set G :=
  {g | ∃ (k : B.level.subgroup) (m : B.torusLevel.subgroup),
    (k : G)⁻¹ * (t : G) * ((m : B.borel.M) : G) * σ k = g}

/-- A compact open elementary support in the group. -/
def IsElementarySupport (σ : MulAut G) (t : B.borel.M) : Prop :=
  IsOpen (elementarySupport B σ t) ∧ IsCompact (elementarySupport B σ t)

variable [T2Space G]

/-- Labesse's elementary test with Haar measure assigning volume one to `K`. -/
def elementaryTest {σ : MulAut G} {t : B.borel.M}
    (h : IsElementarySupport B σ t) : SchwartzBruhat G :=
  Hecke.TestFunction.characteristic ⟨h.2.isClosed, h.1⟩ h.2

@[simp]
theorem elementaryTest_apply {σ : MulAut G} {t : B.borel.M}
    (h : IsElementarySupport B σ t) (g : G) :
    elementaryTest B h g = (elementarySupport B σ t).indicator (fun _ => (1 : ℂ)) g :=
  Hecke.TestFunction.characteristic_apply _ _ _

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

local instance levelHaar_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts B.levelHaar := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

local instance levelHaar_isMulLeftInvariant : B.levelHaar.IsMulLeftInvariant := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

omit [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
theorem levelHaar_level : B.levelHaar (B.level.subgroup : Set G) = 1 :=
  Measure.haarMeasure_self

variable {B} {T : TorusCoordinates B} (R : RootData T)

/-- A torus point whose valuation pairs strictly positively with all positive roots. -/
def IsRegularTorusPoint (t : B.borel.M) : Prop :=
  R.IsRegularPositive (T.valuation t).toAdd

/-- The factor left by the elementary trace density after normalized induction. -/
def elementaryFactor (t : B.borel.M) : ℂ :=
  ((T.q : ℝ) ^ R.rho (T.valuation t).toAdd : ℝ)

/-- Every subquotient has a single choice of Weyl labels for all ordinary regular
elementary traces. The labels also count the actual unnormalized Jacquet weights. -/
def ElementaryTraceWeights : Prop :=
  ∀ (χ : B.UnramifiedCharacter) (V : SmoothRep.{0, u, u} ℂ G),
    V.IsSubquotient (B.principalSeries χ) →
    ∃ (hV : V.IsAdmissible) (labels : Finset B.W),
      B.HasWeylWeights χ V labels ∧
      ∀ t : B.borel.M, IsRegularTorusPoint R t →
        ∃ h : IsElementarySupport B 1 t,
          Character.distribution B.levelHaar V.representation hV (elementaryTest B h) =
            elementaryFactor R t * ∑ w ∈ labels, (χ.weylCharacter w t : ℂ)

/-- The characteristic weight of an antidominant induction belongs only to its
spherical constituent. The spherical Jacquet module retains the multiplicity
from each Weyl label in the absolute-value stabilizer. -/
def SphericalWeightSeparation : Prop :=
  ∀ χ : B.UnramifiedCharacter, R.IsAntidominant χ →
    ∃ (V : SmoothRep.{0, u, u} ℂ G) (labels : Finset B.W),
      B.IsSphericalConstituent χ V ∧ V.IsSubrepresentation (B.principalSeries χ) ∧
      B.HasWeylWeights χ V labels ∧ χ.absoluteStabilizer ⊆ (labels : Set B.W) ∧
      ∀ (V' : SmoothRep.{0, u, u} ℂ G), V'.IsIrreducible →
        V'.IsSubquotient (B.principalSeries χ) → IsEmpty (V' ≅ V) →
        ∃ labels' : Finset B.W, B.HasWeylWeights χ V' labels' ∧
          ∀ S : Set B.W, B.HasWeylWeights χ V' S →
            ∀ w ∈ S, χ.weylCharacter w ≠ χ.toMonoidHom

section Cyclic

variable (B)

/-- The action of a cyclic generator on the Borel data and on its Weyl quotient.
The torus action identifies the latter with conjugation by the ambient automorphism. -/
structure CyclicBorelAction where
  automorphism : MulAut G
  degree : ℕ
  degree_pos : 0 < degree
  period : automorphism ^ degree = 1
  preserves_torus : ∀ t : G, automorphism t ∈ B.borel.M ↔ t ∈ B.borel.M
  preserves_radical : ∀ x : G, automorphism x ∈ B.borel.U ↔ x ∈ B.borel.U
  preserves_level : ∀ k : G, automorphism k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup
  weyl : MulAut B.W
  weyl_action : ∀ w : B.W, ∀ t : B.borel.M,
    automorphism (torusAction B.borel.M w t : G) =
      (torusAction B.borel.M (weyl w)
        ⟨automorphism t, (preserves_torus t).mpr t.property⟩ : G)

namespace CyclicBorelAction

variable {B} (σ : CyclicBorelAction B)

/-- The restriction of the generator to the field torus. -/
def torusAutomorphism : MulAut B.borel.M where
  toFun t := ⟨σ.automorphism t, (σ.preserves_torus t).mpr t.property⟩
  invFun t := ⟨σ.automorphism.symm t, (σ.preserves_torus (σ.automorphism.symm t)).mp
    (by simp)⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp
  map_mul' x y := by ext; simp

/-- The actual Weyl labels fixed by the generator. -/
def fixedWeyl : Subgroup B.W where
  carrier := {w | σ.weyl w = w}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := by
    change σ.weyl (x * y) = x * y
    rw [map_mul, show σ.weyl x = x from hx, show σ.weyl y = y from hy]
  inv_mem' {x} hx := by
    change σ.weyl x⁻¹ = x⁻¹
    rw [map_inv, show σ.weyl x = x from hx]

/-- An action of the cyclic generator on a smooth representation. -/
structure Intertwiner (V : SmoothRep.{0, u, u} ℂ G) where
  equiv : V.representation.Equiv (V.representation.comp σ.automorphism.toMonoidHom)
  period : equiv.toLinearMap ^ σ.degree = 1

/-- The extension of induction by pullback through the inverse generator. -/
def IsCanonical {χ : B.UnramifiedCharacter}
    (A : σ.Intertwiner (B.principalSeries χ)) : Prop :=
  ∀ f g, B.eval χ (A.equiv f) g = B.eval χ f (σ.automorphism.symm g)

/-- A subquotient in the cyclic category, using actual intertwiners commuting with
the chosen action of the generator. -/
def IsCyclicSubquotient {V I : SmoothRep.{0, u, u} ℂ G}
    (A : σ.Intertwiner V) (AI : σ.Intertwiner I) : Prop :=
  ∃ (S : SmoothRep.{0, u, u} ℂ G) (AS : σ.Intertwiner S)
    (i : S ⟶ I) (p : S ⟶ V),
    Function.Injective (SmoothRep.hom i) ∧ Function.Surjective (SmoothRep.hom p) ∧
    ∀ x : S, SmoothRep.hom i (AS.equiv x) = AI.equiv (SmoothRep.hom i x) ∧
      SmoothRep.hom p (AS.equiv x) = A.equiv (SmoothRep.hom p x)

/-- The action on unnormalized Jacquet coinvariants induced by the given
operator on the smooth representation. -/
def IsJacquetAction {V : SmoothRep.{0, u, u} ℂ G} (A : σ.Intertwiner V)
    (J : Module.End ℂ (B.jacquet V)) : Prop :=
  let q := Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta
  ∀ x : V, J (q x) = q (A.equiv x)

/-- A simultaneous generalized weight space for the unnormalized torus action,
specified by the character after removing the half-modulus. -/
def jacquetWeightSpace (V : SmoothRep.{0, u, u} ℂ G) (η : B.borel.M →* ℂˣ) :
    Submodule ℂ (B.jacquet V) :=
  ⨅ t : B.borel.M,
    Module.End.maxGenEigenspace ((B.jacquet V).ρ t)
      ((B.borel.halfModulus t * η t : ℂˣ) : ℂ)

/-- A filtration with Weyl-indexed graded lines and the permutation action on
their graded basis. The stage is constant on each orbit of labels. -/
def HasPermutedJacquetGrading (χ : B.UnramifiedCharacter) {V : SmoothRep.{0, u, u} ℂ G}
    (A : σ.Intertwiner V) (labels : Finset B.W) : Prop :=
  ∃ (h : ∀ w ∈ labels, σ.weyl w ∈ labels)
    (J : Module.End ℂ (B.jacquet V)) (b : Module.Basis (↥labels) ℂ (B.jacquet V))
    (stage : ↥labels → ℕ),
    σ.IsJacquetAction A J ∧
    ∀ w : ↥labels,
      let sw : ↥labels := ⟨σ.weyl w.val, h w.val w.property⟩
      let earlier := Submodule.span ℂ (b '' {v | stage v < stage w})
      stage sw = stage w ∧
      (∀ t : B.borel.M, (B.jacquet V).ρ t (b w) -
        (((B.borel.halfModulus * χ.weylCharacter w.val) t : ℂˣ) : ℂ) • b w ∈ earlier) ∧
      J (b w) - b sw ∈ earlier

variable {H : Type v} [Group H] [TopologicalSpace H] {B₀ : BorelData H}

/-- The torus norm and the identification of the base Weyl group with the
fixed part of the upper Weyl group. -/
structure NormComparison (B₀ : BorelData H) where
  norm : B.borel.M →* B₀.borel.M
  maps_level : B.torusLevel.subgroup ≤ B₀.torusLevel.subgroup.comap norm
  norm_invariant : norm.comp σ.torusAutomorphism.toMonoidHom = norm
  fixedEquiv : B₀.W ≃* σ.fixedWeyl
  equivariant : ∀ (w : B₀.W) (t : B.borel.M),
    norm (torusAction B.borel.M (fixedEquiv w : B.W) t) =
      torusAction B₀.borel.M w (norm t)

variable {σ} (N : σ.NormComparison B₀)

/-- Pull back a base unramified character along the actual torus norm. -/
def NormComparison.pullback (χ : B₀.UnramifiedCharacter) : B.UnramifiedCharacter where
  toMonoidHom := χ.toMonoidHom.comp N.norm
  trivial_on_level _ ht := χ.trivial_on_level (N.maps_level ht)

/-- For a permuted Weyl grading, sum the characters of the fixed labels
at the base norm. -/
def NormComparison.fixedWeightSum (χ : B₀.UnramifiedCharacter)
    (labels : Finset B.W) (t : B.borel.M) : ℂ := by
  classical
  let fixed := labels.filter fun w => w ∈ σ.fixedWeyl
  exact ∑ w : fixed, (χ.weylCharacter
    (N.fixedEquiv.symm ⟨w.val, (Finset.mem_filter.mp w.property).2⟩) (N.norm t) : ℂ)

/-- The distinct fixed normalized characters, allowing several Weyl labels
to contribute to one weight space. -/
def NormComparison.fixedJacquetCharacters (χ : B₀.UnramifiedCharacter)
    (labels : Finset B.W) : Finset (B.borel.M →* ℂˣ) := by
  classical
  exact ((labels.image (N.pullback χ).weylCharacter).filter
    fun η => η.comp σ.torusAutomorphism.toMonoidHom = η)

/-- The number of fixed Weyl labels having the specified normalized character. -/
def NormComparison.fixedWeightMultiplicity (χ : B₀.UnramifiedCharacter)
    (labels : Finset B.W) (η : B.borel.M →* ℂˣ) : ℕ := by
  classical
  exact (labels.filter fun w => w ∈ σ.fixedWeyl ∧ (N.pullback χ).weylCharacter w = η).card

variable {T₀ : TorusCoordinates B₀} (R₀ : RootData T₀)

/-- The elementary trace with coefficients from the actual cyclic action
on the generalized Jacquet weight spaces of a cyclic subquotient. -/
def NormComparison.HasTwistedTraceWeights (χ : B₀.UnramifiedCharacter)
    {V : SmoothRep.{0, u, u} ℂ G} (A : σ.Intertwiner V) (labels : Finset B.W)
    (coeff : (B.borel.M →* ℂˣ) → ℂ) : Prop :=
  B.HasWeylWeights (N.pullback χ) V labels ∧
  FiniteDimensional ℂ (B.jacquet V) ∧
  ∃ (J : Module.End ℂ (B.jacquet V)) (hV : V.IsAdmissible),
    σ.IsJacquetAction A J ∧
    (∀ η ∈ N.fixedJacquetCharacters χ labels,
      let E := jacquetWeightSpace (B := B) V η
      ∃ h : Set.MapsTo J E E, coeff η = LinearMap.trace ℂ E (J.restrict h)) ∧
    ∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∃ h : IsElementarySupport B σ.automorphism t,
        twistedDistribution B.levelHaar V.representation hV A.equiv.toLinearMap
            (elementaryTest B h) =
          elementaryFactor R₀ (N.norm t) *
            ∑ η ∈ N.fixedJacquetCharacters χ labels, coeff η * (η t : ℂ)

/-- The unweighted formula for a Jacquet grading with the permutation action,
expressed using base characters evaluated at the norm. -/
def NormComparison.HasFixedWeylTrace (χ : B₀.UnramifiedCharacter)
    {V : SmoothRep.{0, u, u} ℂ G} (A : σ.Intertwiner V) (labels : Finset B.W) : Prop :=
  ∃ hV : V.IsAdmissible,
    ∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∃ h : IsElementarySupport B σ.automorphism t,
        twistedDistribution B.levelHaar V.representation hV A.equiv.toLinearMap
            (elementaryTest B h) =
          elementaryFactor R₀ (N.norm t) * N.fixedWeightSum χ labels t

/-- Twisted trace weights for all cyclic subquotients of the canonically extended
induction, with the spherical line fixed and all fixed absolute-stabilizer
labels retained in the spherical trace. -/
def NormComparison.TwistedSphericalSeparation : Prop :=
  ∀ χ : B₀.UnramifiedCharacter,
    let χ' := N.pullback χ
    ∃ AI : σ.Intertwiner (B.principalSeries χ'),
      σ.IsCanonical AI ∧ (∀ f, B.IsStandardSphericalVector χ' f → AI.equiv f = f) ∧
      (∀ (V : SmoothRep.{0, u, u} ℂ G) (A : σ.Intertwiner V), σ.IsCyclicSubquotient A AI →
        ∃ labels coeff, N.HasTwistedTraceWeights R R₀ χ A labels coeff) ∧
      (∃ labels : Finset B.W, (labels : Set B.W) = Set.univ ∧
        σ.HasPermutedJacquetGrading χ' AI labels ∧ N.HasFixedWeylTrace R R₀ χ AI labels) ∧
      (∀ (V : SmoothRep.{0, u, u} ℂ G) (A : σ.Intertwiner V), σ.IsCyclicSubquotient A AI →
        ∀ labels, σ.HasPermutedJacquetGrading χ' A labels →
          N.HasFixedWeylTrace R R₀ χ A labels) ∧
      (R.IsAntidominant χ' →
        ∃ (V : SmoothRep.{0, u, u} ℂ G) (A : σ.Intertwiner V) (labels : Finset B.W)
          (coeff : (B.borel.M →* ℂˣ) → ℂ)
          (i : V ⟶ B.principalSeries χ'),
          B.IsSphericalConstituent χ' V ∧ Function.Injective (SmoothRep.hom i) ∧
          (∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x)) ∧
          (∀ x ∈ fixedVectors V.representation B.level.subgroup, A.equiv x = x) ∧
          N.HasTwistedTraceWeights R R₀ χ A labels coeff ∧
          χ'.absoluteStabilizer ⊆ (labels : Set B.W) ∧
          (∀ η ∈ N.fixedJacquetCharacters χ labels,
            (∀ t, ‖(η t : ℂ)‖ = ‖(χ'.toMonoidHom t : ℂ)‖) →
            coeff η = (N.fixedWeightMultiplicity χ labels η : ℂ)) ∧
          ∀ (V' : SmoothRep.{0, u, u} ℂ G) (A' : σ.Intertwiner V'),
            V'.IsIrreducible → σ.IsCyclicSubquotient A' AI → IsEmpty (V' ≅ V) →
            ∃ labels' coeff', N.HasTwistedTraceWeights R R₀ χ A' labels' coeff' ∧
              ∀ w ∈ labels', χ'.weylCharacter w ≠ χ'.toMonoidHom)

end CyclicBorelAction

end Cyclic

end PrincipalSeries

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

private local instance modelTotallyDisconnected : TotallyDisconnectedSpace C.G := by
  let (w : C.unitary.W) : TotallyDisconnectedSpace (C.unitary.B w) :=
    letI := (C.unitary.localData w).valuativeRel
    letI := (C.unitary.localData w).localField
    LocalFieldTopology.totallyDisconnectedSpace _
  let : TotallyDisconnectedSpace C.unitary.R :=
    inferInstanceAs (TotallyDisconnectedSpace
      (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))
  let : TotallyDisconnectedSpace C.H :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ⟨isTotallyDisconnected_of_image C.continuous_matrixUnit.continuousOn
    C.matrixUnit_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

private local instance leviBorelMeasurableSpace (P : StandardLeviShape C.unitary) :
    MeasurableSpace (C.standardLevi P) :=
  _root_.borel _

private local instance leviBorelSpace (P : StandardLeviShape C.unitary) :
    BorelSpace (C.standardLevi P) :=
  ⟨rfl⟩

/-- Ordinary elementary traces in the matrix group and in each standard Levi. -/
def ElementaryTraceWeights (q : ℕ) : Prop :=
  C.ForMatrixRootData C.principalSeriesBorel (MonoidHom.id C.T) none q
    (fun _ R => PrincipalSeries.ElementaryTraceWeights R) ∧
  ∀ P, C.ForMatrixRootData (C.standardLeviPrincipalSeriesBorel P)
    (C.standardLeviTorusInclusion P) (some P) q
    (fun _ R => PrincipalSeries.ElementaryTraceWeights R)

/-- Spherical weight separation in the matrix group and in each standard Levi. -/
def SphericalWeightSeparation (q : ℕ) : Prop :=
  C.ForMatrixRootData C.principalSeriesBorel (MonoidHom.id C.T) none q
    (fun _ R => PrincipalSeries.SphericalWeightSeparation R) ∧
  ∀ P, C.ForMatrixRootData (C.standardLeviPrincipalSeriesBorel P)
    (C.standardLeviTorusInclusion P) (some P) q
    (fun _ R => PrincipalSeries.SphericalWeightSeparation R)

end SimilitudeModel

section LocalField

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace SimilitudeModel.modelTotallyDisconnected
  SimilitudeModel.leviBorelMeasurableSpace SimilitudeModel.leviBorelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum F n)

/-- Labesse's ordinary elementary trace formula for the base and upper
similitude groups and their standard Levis. -/
def UnramifiedSimilitudeElementaryTraceWeights : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  D.base.ElementaryTraceWeights q ∧ D.upper.ElementaryTraceWeights q

/-- The inducing Jacquet weight separates the spherical constituent for the
base and upper similitude groups and their standard Levis. -/
def UnramifiedSimilitudeSphericalWeightSeparation : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  D.base.SphericalWeightSeparation q ∧ D.upper.SphericalWeightSeparation q

namespace UnramifiedSimilitudeDatum

omit [NeZero n] in
theorem componentSource_conj (w : D.upper.unitary.W) :
    D.componentSource (D.upper.unitary.bar w) = D.base.unitary.bar (D.componentSource w) := by
  classical
  by_contra hne
  let x : D.base.M := fun v => if v = D.componentSource (D.upper.unitary.bar w) then 1 else 0
  have h := congrFun (D.coefficientExtend_conj x) w
  change D.coefficientExtend (D.base.unitary.coefficientConjugation x) w =
    D.upper.unitary.c w (D.coefficientExtend x (D.upper.unitary.bar w)) at h
  rw [D.coefficientExtend_apply, D.coefficientExtend_apply] at h
  change D.componentExtend w
      (D.base.unitary.c (D.componentSource w) (x (D.base.unitary.bar (D.componentSource w)))) =
    D.upper.unitary.c w
      (D.componentExtend (D.upper.unitary.bar w) (x (D.componentSource (D.upper.unitary.bar w)))) at h
  have hne' : D.base.unitary.bar (D.componentSource w) ≠
      D.componentSource (D.upper.unitary.bar w) := fun h => hne h.symm
  simp [x, hne'] at h

/-- Scalar extension copies the base Levi blocks to the factors above them. -/
def extendStandardLeviShape (P : StandardLeviShape D.base.unitary) :
    StandardLeviShape D.upper.unitary where
  blocks w := P.blocks (D.componentSource w)
  reverseBlocks w := by rw [D.componentSource_conj, P.reverseBlocks]

end UnramifiedSimilitudeDatum

set_option maxHeartbeats 600000 in
/-- Labesse's twisted formula and spherical separation for the given generator
and its torus norm, in the full group and in each scalar-extended standard Levi. -/
def UnramifiedSimilitudeTwistedSphericalSeparation : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  let B₀ := D.base.principalSeriesBorel
  let B := D.upper.principalSeriesBorel
  (∃ (σ : PrincipalSeries.CyclicBorelAction B) (N : σ.NormComparison B₀),
    σ.automorphism = D.action ∧ σ.degree = D.degree ∧ N.norm = D.torusNorm ∧
    D.base.ForMatrixRootData B₀ (MonoidHom.id D.base.T) none q (fun _ R₀ =>
      D.upper.ForMatrixRootData B (MonoidHom.id D.upper.T) none q
        (fun _ R => N.TwistedSphericalSeparation R R₀))) ∧
  ∀ P : StandardLeviShape D.base.unitary,
    let P' := D.extendStandardLeviShape P
    ∃ (σ : PrincipalSeries.CyclicBorelAction (D.upper.standardLeviPrincipalSeriesBorel P'))
      (N : σ.NormComparison (D.base.standardLeviPrincipalSeriesBorel P)),
      (D.upper.standardLevi P').subtype.comp σ.automorphism.toMonoidHom =
        D.action.toMonoidHom.comp (D.upper.standardLevi P').subtype ∧
      σ.degree = D.degree ∧
      (∀ t, (D.base.standardLeviTorusInclusion P).toFun (N.norm.toFun t) =
        D.torusNorm ((D.upper.standardLeviTorusInclusion P').toFun t)) ∧
      D.base.ForMatrixRootData (D.base.standardLeviPrincipalSeriesBorel P)
        (D.base.standardLeviTorusInclusion P) (some P) q (fun _ R₀ =>
          D.upper.ForMatrixRootData (D.upper.standardLeviPrincipalSeriesBorel P')
            (D.upper.standardLeviTorusInclusion P') (some P') q
            (fun _ R => N.TwistedSphericalSeparation R R₀))

end LocalField

end Langlands.BaseChange.Unitary

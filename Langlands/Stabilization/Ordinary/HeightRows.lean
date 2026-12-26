import Langlands.Stabilization.Geometric.RealizedTransfers
import Langlands.Stabilization.Geometric.HeightDomainProducts
import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Ordinary.RealizedTarget

/-! # Rows of ordinary transfer on the height domain -/

noncomputable section

open CategoryTheory MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.HeightRows

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

section Realization

variable (T : TransferSetup R ζ) (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V)

/-- The point of the source group at a place of `V`, with its component label. -/
def sourceBlock : (b : Block F) → b ∈ blocks V → T.source.Local b →ₗ[ℂ] (Z.Domain V → ℂ)
  | none, _ =>
    { toFun := fun f x => (f (fun w => x.1 ⟨.inl w, harch w⟩)).val
        (fun w => x.2.val ⟨.inl w, harch w⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | some p, h =>
    { toFun := fun f x => (f (x.1 ⟨.inr p, (some_mem_blocks V p).mp h⟩)).val
        (x.2.val ⟨.inr p, (some_mem_blocks V p).mp h⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The source realization on the height domain. -/
def sourceRealize : T.source.At V →ₗ[ℂ] (Z.Domain V → ℂ) :=
  PiTensorProduct.lift (domainProduct fun i : ↥(blocks V) => sourceBlock T V harch i.val i.property)

theorem sourceRealize_tprod (f : ∀ i : ↥(blocks V), T.source.Local i) (x : Z.Domain V) :
    sourceRealize T V harch (PiTensorProduct.tprod ℂ f) x =
      ∏ i : ↥(blocks V), sourceBlock T V harch i.val i.property (f i) x := by
  simp [sourceRealize]

/-- Evaluate a target block after inclusion of its designated summand. -/
def targetBlock (b : Block F) (hb : b ∈ blocks V) :
    T.target.Local b →ₗ[ℂ] (T.central.torus.Domain V → ℂ) :=
  LinearMap.pi fun x =>
    (RealizedTests.LocalLabels.ofLevels T.targetLevels T.targetCharacter).block harch x.1 x.2.val
      ⟨b, hb⟩ ∘ₗ RealizedTests.TargetLevels.block T b

/-- Realize the connected target on the designated tuple and extend by zero. -/
def targetRealize : T.target.At V →ₗ[ℂ] (T.central.torus.Domain V → ℂ) :=
  RealizedTests.TargetLevels.geometric T harch

theorem targetRealize_tprod (f : ∀ i : ↥(blocks V), T.target.Local i)
    (x : T.central.torus.Domain V) :
    targetRealize T V harch (PiTensorProduct.tprod ℂ f) x =
      ∏ i : ↥(blocks V), targetBlock T V harch i.val i.property (f i) x := by
  rw [targetRealize, RealizedTests.TargetLevels.geometric_toLevels,
    RealizedTests.TargetLevels.toLevels, PiTensorProduct.map_tprod,
    RealizedTests.LocalLabels.geometric_tprod]
  rfl

/-- Support on the tuple of localizations of the designated component. -/
def OnTarget (φ : T.central.torus.Domain V → ℂ) : Prop :=
  ∀ x, x.1 ≠ T.aux.H.indices V T.aux.index → φ x = 0

theorem targetRealize_onTarget (g : T.target.At V) : OnTarget T V (targetRealize T V harch g) :=
  RealizedTests.TargetLevels.geometric_eq_zero T harch g

end Realization

section Orbital

attribute [local instance] Component.pointTopology
attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

/-- Extension by zero from the height domain to all tuples of local points. -/
def extendDomain {G : GlobalKGroup F} (Y : GlobalCentralTorus G) (V : Finset (Place F))
    (φ : Y.Domain V → ℂ) : G.Points V → ℂ :=
  fun y => if h : y.2 ∈ Y.domain V y.1 then φ ⟨y.1, ⟨y.2, h⟩⟩ else 0

@[simp] theorem extendDomain_zero {G : GlobalKGroup F} (Y : GlobalCentralTorus G)
    (V : Finset (Place F)) : extendDomain Y V 0 = 0 := by
  funext y
  unfold extendDomain
  split <;> rfl

variable (T : TransferSetup R ζ) (V : Finset (Place F))

/-- Strongly regular source points with their component labels at the places of `V`. -/
abbrev SourceTuple := ∀ v : V, (T.source v.val).Index

/-- The tuple of local points with their component labels. -/
def SourceTuple.points (x : SourceTuple T V) : S.G.Points V :=
  ⟨fun v => (x v).1, fun v => (x v).2.val⟩

/-- Products of the local centralizer quotients. -/
abbrev SourceCosets (x : SourceTuple T V) :=
  ∀ v : V, LeftQuotient ((T.source v.val).stabilizer (x v).1 (x v).2)

/-- The conjugate of a tuple by a tuple of cosets. -/
def sourceConj (x : SourceTuple T V) (q : SourceCosets T V x) : S.G.Points V :=
  ⟨fun v => (x v).1,
    fun v => ((T.source v.val).ordinary (x v).1).orbitFunction (x v).2.val id (q v)⟩

/-- The product of the local half-discriminants. -/
def sourceWeight (x : SourceTuple T V) : ℂ :=
  ∏ v : V, ((T.source v.val).weight (x v).1 (x v).2 : ℂ)

/-- The classical orbital integral of a function on the source height domain, with the
product of the local quotient measures of the source inputs. -/
def sourceClassical (a : T.source.Source) (x : SourceTuple T V) (φ : Z.Domain V → ℂ) : ℂ :=
  ∫ q, extendDomain Z V φ (sourceConj T V x q)
    ∂Measure.pi fun v : V => (a.atPlace v.val).measures.quotient (x v).1 (x v).2

/-- The normalized orbital integral on the source height domain. -/
def sourceOrbital (a : T.source.Source) (x : SourceTuple T V) (φ : Z.Domain V → ℂ) : ℂ :=
  sourceWeight T V x * sourceClassical T V a x φ

@[simp] theorem sourceOrbital_zero (a : T.source.Source) (x : SourceTuple T V) :
    sourceOrbital T V a x 0 = 0 := by
  simp [sourceOrbital, sourceClassical]

/-- Strongly regular points of the auxiliary group at the places of `V`. -/
abbrev TargetTuple := ∀ v : V, (T.target v.val).Index

/-- The tuple of local points in the components of the auxiliary group. -/
def TargetTuple.points (y : TargetTuple T V) : T.aux.H.Points V :=
  ⟨fun v => T.aux.localIndex v.val, fun v => (y v).2.val⟩

abbrev TargetCosets (y : TargetTuple T V) :=
  ∀ v : V, LeftQuotient ((T.target v.val).stabilizer (y v).1 (y v).2)

def targetConj (y : TargetTuple T V) (q : TargetCosets T V y) : T.aux.H.Points V :=
  ⟨fun v => T.aux.localIndex v.val,
    fun v => ((T.target v.val).ordinary (y v).1).orbitFunction (y v).2.val id (q v)⟩

def targetWeight (y : TargetTuple T V) : ℂ :=
  ∏ v : V, ((T.target v.val).weight (y v).1 (y v).2 : ℂ)

/-- The classical orbital integral on the height domain of the auxiliary group. -/
def targetClassical (b : T.target.Target) (y : TargetTuple T V)
    (φ : T.central.torus.Domain V → ℂ) : ℂ :=
  ∫ q, extendDomain T.central.torus V φ (targetConj T V y q)
    ∂Measure.pi fun v : V => (b.atPlace v.val).measures.quotient (y v).1 (y v).2

/-- Products of the local rational transversals of the stable inputs. -/
def targetReps (b : T.target.Target) (y : TargetTuple T V) : Finset (TargetTuple T V) :=
  (Fintype.piFinset fun v : V => ((b.atPlace v.val).R (y v).1 (y v).2).reps).image
    fun r v => ⟨(y v).1, r v⟩

/-- The stable orbital integral on the height domain of the auxiliary group, with the
discriminant of the original tuple. -/
def targetStable (b : T.target.Target) (y : TargetTuple T V)
    (φ : T.central.torus.Domain V → ℂ) : ℂ :=
  targetWeight T V y * ∑ r ∈ targetReps T V b y, targetClassical T V b r φ

/-- Points with the same centralizer have the same quotient measure: the identity on cosets
preserves the two quotient measures. Along a fixed torus the quotient measures are constant. -/
def TorusCoherent {v : Place F} {A : LocalTestData v} (m : A.Measures) : Prop :=
  ∀ i (s t : A.Reg i), A.stabilizer i s = A.stabilizer i t →
    ∃ e : LeftQuotient (A.stabilizer i s) ≃ᵐ LeftQuotient (A.stabilizer i t),
      MeasurePreserving e (m.quotient i s) (m.quotient i t) ∧
        ∀ y, e (Quotient.mk _ y) = Quotient.mk _ y

/-- Every local quotient measure is σ-finite. -/
def SigmaFiniteQuotients {v : Place F} {A : LocalTestData v} (m : A.Measures) : Prop :=
  ∀ s : A.Index, SigmaFinite (m.quotient s.1 s.2)

/-- On each strongly regular stable class of the auxiliary group, the sum of the normalized
lifts on tests supported on the designated tuple is a nonzero multiple of the stable
orbital integral on the height domain at one of the lifts on that tuple. -/
def StableNormalization (b : T.target.Target) {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} (N : B.RegularNormalization) : Prop :=
  ∀ δ : T.targetCharacter.RegularStableClass V,
    ∃ (a : ℂˣ) (c : ↥δ.orbits) (y : TargetTuple T V),
      y.points = ⟨(N.lifts δ).component c, ((N.lifts δ).point c).val⟩ ∧
        ∀ f : tests.space, OnTarget T V f.val →
          ∑ c', (N.lifts δ).value c' f = (a : ℂ) * targetStable T V b y f.val

end Orbital

section Rows

variable {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))

/-- The local row at a place of `V`, taken from the joint block at an infinite place. -/
def rowAt (j : Row D V) : ∀ v : V, (T.locus v.val).regular
  | ⟨.inl w, _⟩ => ⟨(j ⟨none, none_mem_blocks V⟩).val w, (j ⟨none, none_mem_blocks V⟩).property w⟩
  | ⟨.inr p, hp⟩ => j ⟨some p, (some_mem_blocks V p).mpr hp⟩

/-- The target points of a row. -/
def rowTarget (j : Row D V) : TargetTuple T V := fun v => (rowAt D V j v).val

/-- Rows whose target points lie in the height domain of the auxiliary group. -/
def relevant : Set (Row D V) :=
  {j | (rowTarget D V j).points.2 ∈ T.central.torus.domain V (rowTarget D V j).points.1}

/-- Products of the chosen rational source classes in the image of a row. -/
def sources (j : Row D V) : Finset (SourceTuple T V) :=
  Fintype.piFinset fun v : V => (D.classes v.val (rowAt D V j v)).reps

/-- The product of the local transfer factors. -/
def factor (j : Row D V) (x : SourceTuple T V) : ℂ :=
  ∏ v : V, (D.factors v.val).Δ (rowAt D V j v) (x v)

end Rows

section Statements

open AdelicGroupPoints

/-- A global pullback to the endoscopic group, compatible on the central torus and
on the local image relation after pullback through the auxiliary projection. -/
def IsCharacterMap (T : TransferSetup R ζ) (i : S.G.Index)
    (p : rationalCharacters (S.G.component i).G →+ rationalCharacters R.group.G) : Prop :=
  (∀ χ, characterRestrict T.central.embed (p χ) = characterRestrict (Z.embed i) χ) ∧
  ∀ (v : Place F) (y : (T.aux.localTarget v).points)
    (x : (S.localComponent v ((S.G.localization v).index i)).points),
    T.aux.IsImage v y ((S.G.localization v).index i) x →
    ∀ χ : rationalCharacters (S.G.component i).G,
      characterUnits F (S.G.component i).G χ.toMul _
        (((S.G.localization v).component i).toPlacePoints x) =
      characterUnits F T.aux.group.G
        (characterRestrict (T.aux.projection) (p χ)).toMul _
        (((T.aux.H.localization v).component T.aux.index).toPlacePoints y)

/-- The same character comparison works at every place for each global component. -/
def ImageCompatible (T : TransferSetup R ζ) : Prop :=
  ∀ i, ∃ p, IsCharacterMap T i p

/-- The reverse comparison also uses injectivity on endoscopic real character duals,
surjectivity on central real character duals, and exactness for the auxiliary kernel. -/
def EllipticImageCompatible (T : TransferSetup R ζ) : Prop :=
  (∀ i, ∃ p, IsCharacterMap T i p ∧
    Function.Injective (fun L : RealCharacterDual F R.group.G => L.comp p)) ∧
  Function.Surjective (realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.project)) ∧
  LinearMap.ker (realCharacterDualMap F _ _ (T.aux.projection)) ≤
    LinearMap.range (realCharacterDualMap F _ _ (T.aux.extension.globalKernel.embed T.aux.index))

attribute [local instance] Component.pointTopology
open scoped _root_.Topology

/-- Strongly `G`-regular points on the local torus, keeping the full centralizer fixed. -/
def regularOnTorus (T : TransferSetup R ζ) (v : Place F) (s : (T.target v).Reg ()) :
    Set ((T.target v).Reg ()) :=
  {t | T.regular v ⟨(), t⟩ ∧ (T.target v).stabilizer () t = (T.target v).stabilizer () s}

/-- Local geometric density in the fibre of the global characters. -/
def TorusDensity (T : TransferSetup R ζ) (v : Place F) : Prop :=
  ∀ s : (T.target v).Reg (), s ∈ closure
    {t ∈ regularOnTorus T v s |
      T.aux.H.localHeight T.aux.index v t.val = T.aux.H.localHeight T.aux.index v s.val}

/-- A continuous central correction of the local height preserving strong `G`-regularity
near the given point suffices to restrict ordinary torus density to the height fibre. -/
theorem torusDensity_of_correction (T : TransferSetup R ζ) (v : Place F)
    (hd : ∀ s : (T.target v).Reg (), s ∈ closure (regularOnTorus T v s))
    (hc : ∀ s : (T.target v).Reg (), ∃ c : (T.target v).Reg () → (T.target v).Reg (),
      ContinuousAt c s ∧ c s = s ∧
      ∀ᶠ t in 𝓝 s, t ∈ regularOnTorus T v s →
        T.regular v ⟨(), c t⟩ ∧
        (∃ z ∈ Subgroup.center (T.aux.localTarget v).points, (c t).val = z * t.val) ∧
        T.aux.H.localHeight T.aux.index v (c t).val = T.aux.H.localHeight T.aux.index v s.val) :
    TorusDensity T v := by
  intro s
  obtain ⟨c, hcont, he, hgood⟩ := hc s
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hu : c ⁻¹' U ∈ 𝓝 s := hcont.preimage_mem_nhds (by rwa [he])
  obtain ⟨t, ⟨htu, htc⟩, ht⟩ := mem_closure_iff_nhds.mp (hd s) _ (Filter.inter_mem hu hgood)
  obtain ⟨hr, ⟨z, hz, hz'⟩, hh⟩ := htc ht
  refine ⟨c t, htu, ⟨hr, ?_⟩, hh⟩
  rw [← ht.2]
  ext x
  change x⁻¹ * (c t).val * x = (c t).val ↔ x⁻¹ * t.val * x = t.val
  rw [hz', ← mul_assoc, Subgroup.mem_center_iff.mp hz x⁻¹, mul_assoc z, mul_assoc z,
    mul_right_inj]

/-- A tuple of local points of the source group whose components are images of a tuple in
the height domain of the auxiliary group lies in the height domain of the source group. -/
def HeightImageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    (T : TransferSetup R ζ) (V : Finset (Place F)), ImageCompatible T →
    ∀ (y : T.aux.H.ComponentPoints V (fun v => T.aux.localIndex v.val)),
    y ∈ T.central.torus.domain V (fun v => T.aux.localIndex v.val) →
    ∀ x : S.G.Points V, (∀ v : V, T.aux.IsImage v.val (y v) (x.1 v) (x.2 v)) →
      x.2 ∈ Z.domain V x.1

/-- For an elliptic datum, a tuple of local points of the auxiliary group whose components
have images forming a tuple in the height domain of the source group lies in the height
domain of the auxiliary group. -/
def HeightPreimageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    (T : TransferSetup R ζ) (V : Finset (Place F)), d.datum.IsElliptic →
    EllipticImageCompatible T →
    ∀ (y : T.aux.H.ComponentPoints V (fun v => T.aux.localIndex v.val)) (x : S.G.Points V),
      (∀ v : V, T.aux.IsImage v.val (y v) (x.1 v) (x.2 v)) → x.2 ∈ Z.domain V x.1 →
      y ∈ T.central.torus.domain V (fun v => T.aux.localIndex v.val)

/-- On a row whose target tuple lies in the height domain, the matching row functional is
the sum, over the chosen tuples of rational source classes, of the products of the transfer
factors times the normalized orbital integrals of the realized function on the height
domain. -/
def SourceRowStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    (harch : ∀ w, Sum.inl w ∈ V), ImageCompatible T →
    (∀ v : V, SigmaFiniteQuotients (D.ordinary.atPlace v.val).measures) →
    ∀ j ∈ relevant D V, ∀ f : T.source.At V,
      sourceRow D V j f = ∑ x ∈ sources D V j,
        factor D V j x * sourceOrbital T V D.ordinary x (sourceRealize T V harch f)

/-- On a row whose target tuple lies in the height domain, the stable row functional is the
stable orbital integral of the realized function on the height domain of the auxiliary
group. -/
def TargetRowStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    (harch : ∀ w, Sum.inl w ∈ V),
    (∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures) →
    ∀ j ∈ relevant D V, ∀ g : T.target.At V,
      targetRow D V j g = targetStable T V D.stable (rowTarget D V j) (targetRealize T V harch g)

/-- For an elliptic datum, a realized test function on the height domain of the auxiliary
group whose stable orbital integrals vanish at the strongly `G`-regular tuples of the height
domain is stably null for a normalization compatible with the stable local measures. -/
def StableDetectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    (harch : ∀ w, Sum.inl w ∈ V) (tests : GeometricTests T.targetCharacter V)
    (B : DistributionBasis T.targetCharacter V tests) (N : B.RegularNormalization),
    d.datum.IsElliptic → (∀ v : V, TorusDensity T v.val) →
    (∀ v : V, TorusCoherent (D.stable.atPlace v.val).measures) →
    (∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures) →
    StableNormalization T V D.stable N →
    ∀ (g : T.target.At V) (φ : tests.space), φ.val = targetRealize T V harch g →
      (∀ j ∈ relevant D V,
        targetStable T V D.stable (rowTarget D V j) (targetRealize T V harch g) = 0) →
      φ ∈ B.stablyNull

end Statements

section Compatibility

variable {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
  (harch : ∀ w, Sum.inl w ∈ V)

/-- A source test whose realization on the height domain vanishes is annihilated by every
row whose target tuple lies in the height domain. -/
theorem sourceRow_eq_zero (hS : SourceRowStatement) (hc : ImageCompatible T)
    (hσ : ∀ v : V, SigmaFiniteQuotients (D.ordinary.atPlace v.val).measures)
    {f : T.source.At V} (hf : sourceRealize T V harch f = 0) :
    ∀ j ∈ relevant D V, sourceRow D V j f = 0 := by
  intro j hj
  rw [hS D V harch hc hσ j hj f, hf]
  simp

/-- A target test annihilated by the rows whose target tuples lie in the height domain is
stably null. -/
theorem mem_stablyNull (hT : TargetRowStatement) (hD : StableDetectionStatement)
    {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} (N : B.RegularNormalization)
    (hell : d.datum.IsElliptic) (hd : ∀ v : V, TorusDensity T v.val)
    (htorus : ∀ v : V, TorusCoherent (D.stable.atPlace v.val).measures)
    (hσ : ∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures)
    (hN : StableNormalization T V D.stable N)
    {g : T.target.At V} {φ : tests.space} (hφ : φ.val = targetRealize T V harch g)
    (hg : ∀ j ∈ relevant D V, targetRow D V j g = 0) : φ ∈ B.stablyNull :=
  hD D V harch tests B N hell hd htorus hσ hN g φ hφ fun j hj => by
    rw [← hT D V harch hσ j hj g]
    exact hg j hj

/-- The rows whose target tuples lie in the height domain are compatible with the
realizations on the height domains, for any target map annihilating the stably null
tests. -/
theorem compatible_of_le (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) {Ts : GeometricTests ζ V}
    {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} (N : B.RegularNormalization)
    (hell : d.datum.IsElliptic) (hc : ImageCompatible T) (hd : ∀ v : V, TorusDensity T v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (D.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (D.stable.atPlace v.val).measures)
    (hN : StableNormalization T V D.stable N)
    (src : T.source.At V →ₗ[ℂ] Ts.space) (hsrc : ∀ f, (src f).val = sourceRealize T V harch f)
    (tgt : T.target.At V →ₗ[ℂ] tests.space) (htgt : ∀ g, (tgt g).val = targetRealize T V harch g)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (e : tests.space →ₗ[ℂ] Y)
    (he : B.stablyNull ≤ LinearMap.ker e) :
    Compatible (relevant D V) src (e.comp tgt) where
  source f hf := sourceRow_eq_zero D V harch hS hc hσs (by rw [← hsrc, hf]; rfl)
  target g hg := he (mem_stablyNull D V harch hT hD N hell hd htorus hσt hN (htgt g) hg)

/-- The rows whose target tuples lie in the height domain are compatible with the
realizations on the height domains and the projection to the stable quotient. -/
theorem compatible (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) {Ts : GeometricTests ζ V}
    {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} (N : B.RegularNormalization)
    (hell : d.datum.IsElliptic) (hc : ImageCompatible T) (hd : ∀ v : V, TorusDensity T v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (D.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (D.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (D.stable.atPlace v.val).measures)
    (hN : StableNormalization T V D.stable N)
    (src : T.source.At V →ₗ[ℂ] Ts.space) (hsrc : ∀ f, (src f).val = sourceRealize T V harch f)
    (tgt : T.target.At V →ₗ[ℂ] tests.space)
    (htgt : ∀ g, (tgt g).val = targetRealize T V harch g) :
    Compatible (relevant D V) src (B.stablyNull.mkQ.comp tgt) :=
  compatible_of_le D V harch hS hT hD N hell hc hd hσs hσt htorus hN src hsrc tgt htgt _
    (by rw [Submodule.ker_mkQ])

end Compatibility

section Irrelevant

private theorem normal_cast {G : GlobalKGroup F} (Y : GlobalCentralTorus G)
    (V : Finset (Place F)) {i : G.Index} {j : G.Indices V} (e : G.indices V i = j) :
    (e ▸ Y.componentDomain V i : Subgroup (G.ComponentPoints V j)).Normal := by
  subst e
  refine ⟨fun x hx g => ?_⟩
  simp only [GlobalCentralTorus.componentDomain, Subgroup.mem_comap, map_mul, map_inv] at hx ⊢
  rwa [mul_inv_cancel_comm]

/-- The height domain is a normal subgroup: the height is a homomorphism to a commutative
group. -/
theorem domain_normal {G : GlobalKGroup F} (Y : GlobalCentralTorus G) (V : Finset (Place F))
    (j : G.Indices V) : (Y.domain V j).Normal := by
  unfold GlobalCentralTorus.domain
  exact normal_cast Y V _

variable (T : TransferSetup R ζ) (V : Finset (Place F))

/-- Every conjugate of a source tuple has the form `g⁻¹ x g`. -/
theorem sourceConj_eq (x : SourceTuple T V) (q : SourceCosets T V x) :
    ∃ g : S.G.ComponentPoints V (x.points).1,
      (sourceConj T V x q).2 = g⁻¹ * (x.points).2 * g := by
  refine ⟨fun v => (q v).out, ?_⟩
  funext v
  change ((T.source v.val).ordinary (x v).1).orbitFunction (x v).2.val id (q v) = _
  conv_lhs => rw [← Quotient.out_eq (q v)]
  rfl

/-- The source orbital integral vanishes at a tuple outside the height domain. -/
theorem sourceOrbital_eq_zero (a : T.source.Source) (x : SourceTuple T V)
    (hx : (x.points).2 ∉ Z.domain V (x.points).1) (φ : Z.Domain V → ℂ) :
    sourceOrbital T V a x φ = 0 := by
  have h : ∀ q, extendDomain Z V φ (sourceConj T V x q) = 0 := by
    intro q
    obtain ⟨g, hg⟩ := sourceConj_eq T V x q
    unfold extendDomain
    split_ifs with hmem
    · exfalso
      apply hx
      have hn := (domain_normal Z V (x.points).1).conj_mem _ hmem g
      rw [hg] at hn
      simpa [mul_assoc] using hn
    · rfl
  simp [sourceOrbital, sourceClassical, h]

/-- For an elliptic datum, on a row whose target tuple lies outside the height domain the
realized source orbital integrals of its chosen source tuples vanish. -/
theorem sourceOrbital_irrelevant (hP : HeightPreimageStatement) (hell : d.datum.IsElliptic)
    (hc : EllipticImageCompatible T) (D : TransferData T) (a : T.source.Source) {j : Row D V}
    (hj : j ∉ relevant D V) {x : SourceTuple T V} (hx : x ∈ sources D V j)
    (φ : Z.Domain V → ℂ) : sourceOrbital T V a x φ = 0 := by
  refine sourceOrbital_eq_zero T V a x (fun hmem => hj ?_) φ
  refine hP T V hell hc (rowTarget D V j).points.2 x.points (fun v => ?_) hmem
  exact (D.classes v.val (rowAt D V j v)).in_image (x v) (Fintype.mem_piFinset.mp hx v)

end Irrelevant

end Langlands.Stabilization.Ordinary.HeightRows

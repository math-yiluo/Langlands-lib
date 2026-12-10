import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleChartFiniteProducts
import Langlands.Shimura.PEL.HarrisCubicGraphBoundedLabels
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalActionLocus

/-! # Finiteness of prime-local actions on an ordinary affine chart -/

noncomputable section

universe u v

open NumberField CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteProductCharts
open Langlands.GroupScheme.Cartier Langlands.PrimeLocalIntegers

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.ProjectiveEndomorphismGraphPieces

open Langlands.AlgebraicGeometry

private theorem iSupOpens_isFinite {R : Type u} [CommRing R] [IsNoetherianRing R]
    {B : AbelianScheme (Spec (CommRingCat.of R))} {M : B.X.left.Modules}
    (G : ProjectiveEndomorphismGraphPieces B M) {I : Type v} [Finite I]
    (label : I → Polynomial ℚ) :
    IsFinite ((⨆ i, G.opens (label i)).ι ≫ G.scheme.hom) := by
  let U := ⨆ i, G.opens (label i)
  let : IsSeparated G.scheme.hom := G.separated
  let : LocallyOfFiniteType G.scheme.hom := G.locallyOfFiniteType
  let : FormallyUnramified G.scheme.hom := G.formallyUnramified
  have hClosed : IsClosed (U : Set G.scheme.left) := by
    dsimp only [U]
    rw [TopologicalSpace.Opens.coe_iSup]
    exact isClosed_iUnion_of_finite fun i => G.closed (label i)
  have hCompact : IsCompact (U : Set G.scheme.left) := by
    dsimp only [U]
    rw [TopologicalSpace.Opens.coe_iSup]
    refine isCompact_iUnion fun i => ?_
    rw [← Scheme.Opens.range_ι]
    let : CompactSpace (G.opens (label i)).toScheme :=
      (quasiCompact_iff_compactSpace _).mp (G.quasiCompact (label i))
    exact isCompact_range (G.opens (label i)).ι.continuous
  let : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hCompact
  let : QuasiCompact (U.ι ≫ G.scheme.hom) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : UniversallyClosed (U.ι ≫ G.scheme.hom) :=
    universallyClosed_of_forall_isDiscreteValuationRing_hasLift _
      (fun sq hR => hasLift_of_iso_yoneda_of_isClosed B G.comparisonAllTests
        neronHomExtension U hClosed sq hR)
  let : IsProper (U.ι ≫ G.scheme.hom) := {}
  have := locallyQuasiFinite_of_formallyUnramified G.scheme.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

#print axioms iSupOpens_isFinite

end Langlands.Shimura.PEL.ProjectiveEndomorphismGraphPieces

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open Langlands.Shimura.PEL

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {R : Type} [CommRing R] (s : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {P : Prerequisites.{0}} {g d m : ℕ}
    (a : Datum P (Spec (CommRingCat.of R)) g d m)
    {M : a.abelian.X.left.Modules} (G : ProjectiveEndomorphismGraphPieces a.abelian M)

local notation "S" => Spec (CommRingCat.of R)
local notation "B" => a.abelian
local notation "E₀" => G.scheme
local notation "eE" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op
  G.comparisonAllTests
local notation "b" => Dat.integerOrderBasis
local notation "OrderIndex" => Fin (Module.finrank ℤ Dat.integerOrder)
local notation "tuple" => ∏ᶜ fun _ : OrderIndex => E₀
local notation "π" i:max => Pi.π (fun _ : OrderIndex => E₀) i

local instance : IsSeparated (E₀).hom := G.separated
local instance : LocallyOfFiniteType (E₀).hom := G.locallyOfFiniteType

variable [IsNoetherianRing R]

/-- The prime-local action scheme on an affine chart of ordinary polarized moduli. -/
def primeLocalAffineActionLocus : Over S :=
  Dat.primeLocalRelativeActionLocus s P a.dualWitness a.polarization E₀ eE

local notation "Z" => Dat.primeLocalAffineActionLocus s a G
local notation "inc" =>
  Dat.primeLocalRelativeActionLocusInclusion s P a.dualWitness a.polarization E₀ eE
local notation "hpow" => (relativeEndomorphismPower_isLocallyNoetherian (I := OrderIndex) E₀)
local notation "rawInc" => relativeIntegralActionLocusInclusion B b E₀ eE (hpow)
local notation "c" => (show Z ⟶ tuple from inc ≫ rawInc)

private def geometricTest {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) :
    ObjectProperty.FullSubcategory (fun U : Over S => IsLocallyNoetherian U.left) :=
  ⟨Over.mk t, inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of k)))⟩

/-- The compatible integral-order actions are finite over the affine chart.
The label bounds hold over all geometric residue fields of the chart. -/
theorem primeLocalAffineActionLocus_isFinite (eM : M ≅ a.cubicBundle.obj) :
    IsFinite (Z).hom := by
  classical
  let labels (i : OrderIndex) := cubicGraphBoundedLabels g d (b i) (Dat.integerOrderInvolution (b i))
  let U (i : OrderIndex) := ⨆ q : labels i, G.opens q.val
  let piece (i : OrderIndex) : Over S := Over.mk ((U i).ι ≫ G.scheme.hom)
  have hFinite (i : OrderIndex) : IsFinite (piece i).hom := by
    let : Finite (labels i) := cubicGraphBoundedLabels_finite g d (b i)
      (Dat.integerOrderInvolution (b i))
    exact G.iSupOpens_isFinite (fun q : labels i => q.val)
  have hRange (i : OrderIndex) : Set.range ((c) ≫ π i).left ⊆ U i := by
    rintro _ ⟨x, rfl⟩
    let k := AlgebraicClosure ((Z).left.residueField x)
    let v := Spec.map (CommRingCat.ofHom (algebraMap ((Z).left.residueField x) k))
    let y := v ≫ (Z).left.fromSpecResidueField x
    let z := IsLocalRing.closedPoint k
    have hy : y z = x := (Z).left.fromSpecResidueField_apply x (v z)
    let t := y ≫ (Z).hom
    let T := geometricTest t
    let f : T.obj ⟶ Z := Over.homMk y rfl
    let α := Dat.primeLocalRelativeActionLocusHomEquiv s P a.dualWitness
      a.polarization E₀ eE T f
    have hRosati :
        (α.val (Dat.integerOrderInvolution (b i))).asHom ≫ (a.pullback t).polarization =
          (a.pullback t).polarization ≫ (a.pullback t).dualWitness.map P
            (a.pullback t).dualWitness (α.val (b i)).asHom :=
      (Dat.rosatiCompatible_localizedIntegerOrderAction_iff P _ _ α.val).mp
        α.property.1 (b i)
    obtain ⟨q, hq, hImg⟩ :=
      exists_cubicGraphBoundedLabel a eM t α.val (b i)
        (Dat.integerOrderInvolution (b i)) G hRosati
    have hClassify : (G.comparisonAllTests.hom.app (op (Over.mk t))) (α.val (b i)).asHom =
        f ≫ (c) ≫ π i := by
      change (G.comparisonAllTests.hom.app (op (Over.mk t)))
        (relativeIntegralActionLocusHomEquiv B b E₀ eE (hpow) T (f ≫ inc) (b i)).asHom = _
      rw [relativeIntegralActionLocusHomEquiv_apply_basis]
      change (G.comparisonAllTests.hom.app (op (Over.mk t)))
        (G.comparisonAllTests.inv.app (op (Over.mk t)) (((f ≫ inc) ≫ rawInc) ≫ π i)) = _
      rw [G.comparisonAllTests.inv_hom_id_app_apply]
      simp only [Category.assoc]
    have hMem : (f ≫ (c) ≫ π i).left z ∈ (G.opens q : Set G.scheme.left) :=
      (hClassify ▸ hImg) (Set.mem_range_self z)
    have hAtX : ((c) ≫ π i).left x ∈ G.opens q := by
      rw [← hy]
      rw [Over.comp_left, Scheme.Hom.comp_apply] at hMem
      exact hMem
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨q, hq⟩, hAtX⟩
  let r (i : OrderIndex) : Z ⟶ piece i :=
    Over.homMk (IsOpenImmersion.lift (U i).ι ((c) ≫ π i).left (by
      intro x hx
      exact ⟨⟨x, hRange i hx⟩, rfl⟩)) (by
      change _ ≫ ((U i).ι ≫ G.scheme.hom) = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w ((c) ≫ π i))
  let Q : Over S := ∏ᶜ piece
  let j₀ (i : OrderIndex) : piece i ⟶ E₀ := Over.homMk (U i).ι rfl
  let j' : Q ⟶ tuple := Pi.lift (fun i => Pi.π piece i ≫ j₀ i)
  let k' : Z ⟶ Q := Pi.lift r
  have hj (i : OrderIndex) : j' ≫ π i = Pi.π piece i ≫ j₀ i := Pi.lift_comp_π _ _
  have hk : k' ≫ j' = c := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, hj, ← Category.assoc, Pi.lift_comp_π]
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _
  let : Mono j' := by
    constructor
    intro Y f f' he
    apply Pi.hom_ext
    intro i
    let : Mono (j₀ i) := Over.mono_of_mono_left (j₀ i)
    apply (cancel_mono (j₀ i)).mp
    simpa only [Category.assoc, hj] using congrArg (fun u : Y ⟶ tuple => u ≫ π i) he
  let : Mono j'.left := Over.mono_left_of_mono j'
  let : IsClosedImmersion (k'.left ≫ j'.left) := by
    rw [← Over.comp_left, hk]
    change IsClosedImmersion ((inc).left ≫ (rawInc).left)
    infer_instance
  let : IsClosedImmersion k'.left := IsClosedImmersion.of_comp k'.left j'.left
  let : MorphismProperty.ContainsIdentities (@IsFinite : MorphismProperty Scheme.{0}) :=
    ⟨fun _ => inferInstance⟩
  let : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ f (_ : IsIso f) => inferInstance)
  let : IsFinite Q.hom := overFiniteProduct_property (@IsFinite : MorphismProperty Scheme.{0})
    piece hFinite
  rw [← Over.w k']
  infer_instance

#print axioms primeLocalAffineActionLocus_isFinite

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

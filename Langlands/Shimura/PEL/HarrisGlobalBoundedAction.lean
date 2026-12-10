import Langlands.Shimura.PEL.HarrisGlobalActionLocus
import Langlands.Shimura.PEL.HarrisCubicGraphBoundedLabels
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleChartFiniteProducts

/-! # Quasi-compactness of the global compatible action scheme over an affine chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Filter
open Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteProductCharts
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.GlobalBoundedAction

open NumberField Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.GroupScheme.Cartier

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))
    {T₀ : Finset (Global.FinitePlace K)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))
    (P : Prerequisites.{0})
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (s : Spec (.of R) ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    (B : Langlands.AbelianScheme (Spec (.of R)))
    {M : B.X.left.Modules} (G : ProjectiveEndomorphismGraphPieces B M)
    (W : DualWitness B) (lam : B ⟶ W.dual P)

local notation "S" => Spec (CommRingCat.of R)
local notation "basisO" => D.harrisHodgePELIntegralBasis C
local notation "OrderIndices" => D.IntegralBasisIndex C
local notation "E₀" => G.scheme
local notation "tuple" => ∏ᶜ fun _ : OrderIndices => E₀
local notation "tupleπ" i:max => Pi.π (fun _ : OrderIndices => E₀) i

local instance : IsSeparated (E₀).hom := G.separated
local instance : LocallyOfFiniteType (E₀).hom := G.locallyOfFiniteType

local notation "eE" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op
  G.comparisonAllTests
local notation "Z" => D.globalRelativeActionLocus C f s P W lam E₀ eE
local notation "inc" => D.globalRelativeActionLocusInclusion C f s P W lam E₀ eE
local notation "rawInc" => relativeIntegralActionLocusInclusion B basisO E₀ eE
  (relativeEndomorphismPower_isLocallyNoetherian (I := OrderIndices) E₀)

/-- The closed inclusion of the compatible action scheme into the full relative tuple of
endomorphisms indexed by the integral basis of the Harris order. -/
def actionTupleInclusion : Z ⟶ tuple := inc ≫ rawInc

local notation "cT" => actionTupleInclusion D C f P R s B G W lam

instance actionTupleInclusion_isClosedImmersion : IsClosedImmersion (cT).left := by
  change IsClosedImmersion ((inc).left ≫ (rawInc).left)
  infer_instance

variable (polynomial : D.IntegralBasisIndex C → Polynomial ℚ)

local notation "piece" i:max => Over.mk ((G.opens (polynomial i)).ι ≫ (E₀).hom)
local notation "boundedTuple" => ∏ᶜ fun i : OrderIndices => piece i

private def boundedTupleInclusion : boundedTuple ⟶ tuple :=
  Pi.lift (fun i : OrderIndices => Pi.π (fun k : OrderIndices => piece k) i ≫
    Over.homMk (G.opens (polynomial i)).ι rfl)

local notation "jb" => boundedTupleInclusion D C R B G polynomial

private theorem boundedTuple_isFinite : IsFinite (boundedTuple).hom := by
  let : MorphismProperty.ContainsIdentities (@IsFinite : MorphismProperty Scheme.{0}) :=
    ⟨fun _ => inferInstance⟩
  let : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ f (_ : IsIso f) => inferInstance)
  exact overFiniteProduct_property (@IsFinite : MorphismProperty Scheme.{0})
    (fun i : OrderIndices => piece i) (fun i => G.open_isFinite (polynomial i))

/-- The compatible actions whose basis coordinates lie in the graph pieces with the specified
polynomials: the pullback of the closed inclusion along the product of these pieces. -/
def scheme : Over S :=
  Over.mk (pullback.snd (cT).left (jb).left ≫ (boundedTuple).hom)

local notation "W₀" => scheme D C f P R s B G W lam polynomial

instance scheme_isFinite : IsFinite (W₀).hom := by
  let : IsFinite (boundedTuple).hom := boundedTuple_isFinite D C R B G polynomial
  have : IsClosedImmersion (pullback.snd (cT).left (jb).left) := inferInstance
  change IsFinite (pullback.snd (cT).left (jb).left ≫ (boundedTuple).hom)
  infer_instance

/-- Forget the polynomial bounds. -/
def inclusion : W₀ ⟶ Z :=
  Over.homMk (pullback.fst (cT).left (jb).left) (by
    change pullback.fst (cT).left (jb).left ≫ (Z).hom =
      pullback.snd (cT).left (jb).left ≫ (boundedTuple).hom
    rw [← Over.w cT, ← Category.assoc, pullback.condition, Category.assoc, Over.w jb])

local notation "incl" => inclusion D C f P R s B G W lam polynomial

omit [IsNoetherianRing R] in
private theorem boundedTupleInclusion_proj (i : OrderIndices) :
    jb ≫ tupleπ i = Pi.π (fun k : OrderIndices => piece k) i ≫
      Over.homMk (G.opens (polynomial i)).ι rfl := by
  simp [boundedTupleInclusion]

local notation "Tests" => ObjectProperty.FullSubcategory
  (fun T : Over (Spec (CommRingCat.of R)) => IsLocallyNoetherian T.left)

/-- The compatible action of the Harris order classified by a map from a locally Noetherian
test into the compatible action scheme. -/
def actionOf (T : Tests) (φ : T.obj ⟶ Z) :
    D.harrisHodgePELIntegralOrder C →+*
      CategoryTheory.End ((AbelianScheme.baseChange T.obj.hom).obj B) :=
  (D.globalRelativeActionLocusHomEquiv C f s P W lam E₀ eE T φ).val

/-- Each basis coordinate of a map into the compatible action scheme classifies the image of
the corresponding basis element of the Harris order under the classified action. -/
theorem coordinate_classifies_basis (T : Tests) (φ : T.obj ⟶ Z) (i : OrderIndices) :
    G.comparisonAllTests.hom.app (op T.obj)
      ((actionOf D C f P R s B G W lam T φ (basisO i)).asHom) =
      φ ≫ cT ≫ tupleπ i := by
  let H := relativeEndomorphismPower_isLocallyNoetherian (I := OrderIndices) E₀
  let u := relativeIntegralActionLocusHomEquiv B basisO E₀ eE H T (φ ≫ inc)
  change G.comparisonAllTests.hom.app (op T.obj) (u (basisO i)).asHom = _
  rw [relativeIntegralActionLocusHomEquiv_apply_basis]
  let v := ((φ ≫ inc) ≫ rawInc) ≫ tupleπ i
  change G.comparisonAllTests.hom.app (op T.obj)
    (G.comparisonAllTests.inv.app (op T.obj) v) = _
  rw [G.comparisonAllTests.inv_hom_id_app_apply]
  simp only [v, actionTupleInclusion, Category.assoc]

/-- A map into the compatible action scheme factors through the bounded scheme exactly when
each basis coordinate lands in the graph piece of the specified polynomial. -/
theorem factors_iff (T : Over S) (φ : T ⟶ Z) :
    (∃ φ' : T ⟶ W₀, φ' ≫ incl = φ) ↔
      ∀ i : OrderIndices, Set.range (φ ≫ cT ≫ tupleπ i).left ⊆ G.opens (polynomial i) := by
  constructor
  · rintro ⟨l, rfl⟩ i
    let q : W₀ ⟶ boundedTuple := Over.homMk (pullback.snd (cT).left (jb).left) rfl
    have h : incl ≫ cT = q ≫ jb := by
      apply Over.OverMorphism.ext
      exact pullback.condition
    have hp : (l ≫ incl) ≫ cT ≫ tupleπ i =
        ((l ≫ q) ≫ Pi.π (fun k : OrderIndices => piece k) i) ≫
          Over.homMk (G.opens (polynomial i)).ι rfl := by
      rw [Category.assoc, ← Category.assoc (incl), h]
      simp only [Category.assoc, boundedTupleInclusion_proj]
    rw [hp]
    rintro _ ⟨x, rfl⟩
    simp only [Over.comp_left, Scheme.Hom.comp_apply]
    exact Subtype.property _
  · intro hφ
    let r (i : OrderIndices) : T ⟶ piece i :=
      Over.homMk (IsOpenImmersion.lift (G.opens (polynomial i)).ι (φ ≫ cT ≫ tupleπ i).left (by
        intro y hy
        exact ⟨⟨y, hφ i hy⟩, rfl⟩)) (by
          change _ ≫ ((G.opens (polynomial i)).ι ≫ (E₀).hom) = _
          rw [← Category.assoc, IsOpenImmersion.lift_fac]
          exact Over.w (φ ≫ cT ≫ tupleπ i))
    let q : T ⟶ boundedTuple := Pi.lift r
    have hq : q ≫ jb = φ ≫ cT := by
      apply Pi.hom_ext
      intro i
      have hp : q ≫ Pi.π (fun k : OrderIndices => piece k) i = r i := by simp [q]
      rw [Category.assoc, boundedTupleInclusion_proj, ← Category.assoc, hp, Category.assoc]
      apply Over.OverMorphism.ext
      exact IsOpenImmersion.lift_fac _ _ _
    have he : φ.left ≫ (cT).left = q.left ≫ (jb).left :=
      (congrArg Over.Hom.left hq).symm
    let l : T ⟶ W₀ := Over.homMk (pullback.lift φ.left q.left he) (by
      change pullback.lift φ.left q.left he ≫
        (pullback.snd (cT).left (jb).left ≫ (boundedTuple).hom) = T.hom
      rw [← Category.assoc, pullback.lift_snd]
      exact Over.w q)
    exact ⟨l, Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩

section Datum

variable {g d m : ℕ} (a : Datum P (Spec (CommRingCat.of R)) g d m)
    {N : a.abelian.X.left.Modules} (eN : N ≅ a.cubicBundle.obj)
    (H : ProjectiveEndomorphismGraphPieces a.abelian N)

/-- The finitely many tuples of graph polynomials allowed by the Rosati bound: at each basis
element `b` of the Harris order, a label in `cubicGraphBoundedLabels g d b b*`. -/
def boundedLabelTuples (g d : ℕ) : Set (D.IntegralBasisIndex C → Polynomial ℚ) :=
  Set.pi Set.univ fun i => cubicGraphBoundedLabels g d (basisO i)
    (D.harrisHodgePELIntegralInvolution C (basisO i))

theorem boundedLabelTuples_finite (g d : ℕ) : (boundedLabelTuples D C g d).Finite :=
  Set.Finite.pi fun i => cubicGraphBoundedLabels_finite g d (basisO i)
    (D.harrisHodgePELIntegralInvolution C (basisO i))

local notation "Za" => D.globalRelativeActionLocus C f s P a.dualWitness a.polarization H.scheme
  (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op H.comparisonAllTests)

include eN in
/-- Every point of the compatible action scheme of an ordinary polarized datum over a
Noetherian affine base lies in the bounded scheme of some allowed tuple of graph
polynomials. -/
theorem exists_mem_range_inclusion (z : (Za).left) :
    ∃ q ∈ boundedLabelTuples D C g d,
      z ∈ Set.range (inclusion D C f P R s a.abelian H a.dualWitness a.polarization q).left := by
  let : IsSeparated (H.scheme).hom := H.separated
  let : LocallyOfFiniteType (H.scheme).hom := H.locallyOfFiniteType
  let Kf := AlgebraicClosure ((Za).left.residueField z)
  let b : Spec (.of Kf) ⟶ Spec (.of ((Za).left.residueField z)) :=
    Spec.map (CommRingCat.ofHom (algebraMap ((Za).left.residueField z) Kf))
  let aZ := b ≫ (Za).left.fromSpecResidueField z
  let pt := IsLocalRing.closedPoint Kf
  have hpt : aZ pt = z := by
    change (Za).left.fromSpecResidueField z (b pt) = z
    exact (Za).left.fromSpecResidueField_apply z (b pt)
  let T : Tests := ⟨Over.mk (aZ ≫ (Za).hom),
    inferInstanceAs (IsLocallyNoetherian (Spec (.of Kf)))⟩
  let φ : T.obj ⟶ Za := Over.homMk aZ rfl
  let α := actionOf D C f P R s a.abelian H a.dualWitness a.polarization T φ
  have hα := (D.globalRelativeActionLocusHomEquiv C f s P a.dualWitness a.polarization
    H.scheme (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op H.comparisonAllTests)
    T φ).property
  have hq (i : OrderIndices) := exists_cubicGraphBoundedLabel a eN (aZ ≫ (Za).hom) α
    (basisO i) (D.harrisHodgePELIntegralInvolution C (basisO i)) H (hα.1 (basisO i))
  choose q hqmem hqrange using hq
  obtain ⟨l, hl⟩ := (factors_iff D C f P R s a.abelian H a.dualWitness a.polarization q
    T.obj φ).mpr (fun i => by
      rw [← coordinate_classifies_basis D C f P R s a.abelian H a.dualWitness a.polarization
        T φ i]
      exact hqrange i)
  refine ⟨q, fun i _ => hqmem i, l.left pt, ?_⟩
  have h := congrArg (fun k : T.obj ⟶ Za => k.left pt) hl
  simp only [Over.comp_left, Scheme.Hom.comp_apply] at h
  rw [h]
  exact hpt

include eN in
/-- **Quasi-compactness of the compatible action scheme over an affine chart.** For an
ordinary polarized datum over a Noetherian affine scheme over the `T₀`-integers, with a graph
piece presentation of its relative endomorphisms on a module isomorphic to its cubic bundle,
the scheme of actions of the Harris order compatible with the Rosati involution and satisfying
the determinant condition is quasi-compact over the base. -/
theorem quasiCompact_globalRelativeActionLocus : QuasiCompact (Za).hom := by
  rw [HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)]
  let incq (q : D.IntegralBasisIndex C → Polynomial ℚ) :=
    inclusion D C f P R s a.abelian H a.dualWitness a.polarization q
  have hc (q : D.IntegralBasisIndex C → Polynomial ℚ) :
      IsCompact (Set.range (incq q).left) := by
    let : CompactSpace
        (scheme D C f P R s a.abelian H a.dualWitness a.polarization q).left :=
      QuasiCompact.compactSpace_of_compactSpace
        (scheme D C f P R s a.abelian H a.dualWitness a.polarization q).hom
    exact isCompact_range (incq q).left.continuous
  refine ⟨?_⟩
  refine ((boundedLabelTuples_finite D C g d).isCompact_biUnion fun q _ => hc q).of_isClosed_subset
    isClosed_univ ?_
  intro z _
  obtain ⟨q, hq, hz⟩ := exists_mem_range_inclusion D C f P R s a eN H z
  exact Set.mem_biUnion hq hz

end Datum

end Langlands.Shimura.CentralSimpleUnitaryData.GlobalBoundedAction

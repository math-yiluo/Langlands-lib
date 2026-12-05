import Langlands.Geometry.Building.RootPointLieFieldExtension
import Langlands.Geometry.Building.UnramifiedRootVectorLattice
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.Geometry.Building.KPMoyPrasadAdditiveRootComparison
import Langlands.Geometry.Building.MoyPrasadOrderedEmbedding
import Langlands.Geometry.Building.TameDescent.RamifiedPointTransport

/-! # The root vector coordinate under field extension

For a split torus `S → G` over a field `k`, a root `a` without higher multiples and a field
extension `K/k`, scalar extension of tangent vectors carries the intrinsic root vector
coordinate `rootVectorLie` of a root-group point `g` to the root vector coordinate of
`g ⊗ K` for the base-changed torus and root (`rootVectorLie_fieldExtend`, with the form
`IntegerValuationBuildingData.rootVectorLie_baseChangeData` for building data on the literal
base change).

The specified comparison on the root block of a nonmultipliable indivisible root is the class
of the root vector coordinate (`moyPrasadRootHom_apply_of_nonmultipliable`). Hence two such
comparisons, over two non-archimedean local fields, commute with any pair of point and
tangent maps that matches root vector coordinates and denominator lattices
(`MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_nonmultipliable`,
`NonmultipliableRootHomCommutesStatement`, proved by `nonmultipliableRootHomCommutes`). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (i : S.toGrp ⟶ G)

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private local instance rootVectorBaseChangeAffine {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom b)
  infer_instance

private local instance rootVectorBaseChangeSmooth : Smooth (G_K).X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

/-- Scalar extension of tangent vectors carries the root vector coordinate of a
root-group point to the root vector coordinate of its scalar extension, for the
base-changed torus, root and inclusion. -/
theorem rootVectorLie_fieldExtend (R R' : Type u) [CommRing R] [Algebra R k]
    [CommRing R'] [Algebra R' K]
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} (ha : a ≠ 0)
    (hhigh : HasNoHigherRoots i a) {g : rationalPoints G} (hg : g ∈ rootGroupPoints i a) :
    GenericLie.baseChangeMap R R' K G (rootVectorLie i hS ha hhigh R g) =
      rootVectorLie (k := K) (S := S_K) (H := G_K) i_K (hS.baseChange b)
        ((characterLattice.baseChangeEquiv b S hS).map_ne_zero_iff.mpr ha)
        (HasNoHigherRoots.baseChange (k := k) (K := K) (S := S) (G := G) (a := a) hS i hhigh)
        R' (rationalExtend k K G g) := by
  have hgK := rationalExtend_mem_rootGroupPoints (K := K) i a hg
  have key := rootPointLieEquiv_fieldExtend (K := K) i a hS ha hhigh ⟨g, hg⟩
  rw [rootVectorLie, extendPointLie_of_mem _ hg]
  rw [rootVectorLie, extendPointLie_of_mem _ hgK]
  rw [GenericLie.baseChangeMap_apply, equiv_vectorRootPointLie,
    ← Lie.schemeScalarExtension_one_tmul]
  change (GenericLie.equiv R' G_K).symm
      ((rootWeightSpaceFieldExtend (K := K) i a
        (rootPointLieEquiv hS i ha hhigh (Additive.ofMul ⟨g, hg⟩))).val) =
    (GenericLie.equiv R' G_K).symm
      ((rootPointLieEquiv (k := K) (S := S_K) (G := G_K)
        (a := characterLattice.baseChange b S a) (hS.baseChange b) i_K
        ((characterLattice.baseChangeEquiv b S hS).map_ne_zero_iff.mpr ha)
        (HasNoHigherRoots.baseChange (k := k) (K := K) (S := S) (G := G) (a := a) hS i hhigh)
        (Additive.ofMul ⟨rationalExtend k K G g, hgK⟩)).val)
  rw [← key]
  rfl

omit [Smooth G.X.hom] in
/-- The root vector coordinate depends on the root only through its value. -/
theorem rootVectorLie_congr (R : Type u) [CommRing R] [Algebra R k] [Smooth G.X.hom]
    (hS : IsSplitTorus S.toGrp) {a a' : characterLattice S} (h : a = a') (ha : a ≠ 0)
    (ha' : a' ≠ 0) (hhigh : HasNoHigherRoots i a) (hhigh' : HasNoHigherRoots i a')
    (g : rationalPoints G) :
    rootVectorLie i hS ha hhigh R g = rootVectorLie i hS ha' hhigh' R g := by
  subst h
  rfl

end FieldExtension

namespace IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance rootVectorBaseChangedAffine : IsAffineHom (baseChanged k K H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

/-- For building data on the literal base change of the torus inclusion, scalar extension
of tangent vectors carries the root vector coordinate of a root-group point of a root `a`
to the root vector coordinate, for the base-changed root, of the scalar extension of the
point. -/
theorem rootVectorLie_baseChangeData (R R' : Type u) [CommRing R] [Algebra R k]
    [CommRing R'] [Algebra R' K] (B : IntegerValuationBuildingData v H)
    (hH : IsConnectedReductive (baseChanged k K H))
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (A : haveI := mono_of_isMaximalSplitTorus hi
      KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
        (IntegerValuation.order w))
    (C : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (hA : haveI := mono_of_isMaximalSplitTorus hi
      IntegerValuation.IsOmegaCompatible w A C)
    [Smooth H.X.hom] [Smooth (baseChanged k K H).X.hom]
    {a : characterLattice B.S} (ha : a ≠ 0) (hhigh : HasNoHigherRoots B.i a)
    {a' : characterLattice (baseChangeData B hH hi A C hA).S}
    (ha' : a' ≠ 0) (hhigh' : HasNoHigherRoots (baseChangeData B hH hi A C hA).i a')
    (h : a' = characterLattice.baseChange (algebraBaseMap k K) B.S a)
    {g : rationalPoints H} (hg : g ∈ rootGroupPoints B.i a) :
    GenericLie.baseChangeMap R R' K H (rootVectorLie B.i B.isMaximalSplitTorus.1.1 ha hhigh R g) =
      rootVectorLie (baseChangeData B hH hi A C hA).i
        (baseChangeData B hH hi A C hA).isMaximalSplitTorus.1.1 ha' hhigh' R'
        (rationalExtend k K H g) := by
  rw [rootVectorLie_fieldExtend B.i R R' B.isMaximalSplitTorus.1.1 ha hhigh hg]
  exact (rootVectorLie_congr _ R' _ h.symm _ ha' _ hhigh' _)

end IntegerValuationBuildingData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {H' : GroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))} [IsAffineHom H'.X.hom]

/-- A root block lies in the root group of its root. -/
theorem rootBlockSubgroup_le_rootGroupPoints (B : BuildingData F H) (x : B.Apartment)
    (t : ℝ≥0) (a : relativeRoots B.i) :
    B.rootBlockSubgroup x t a ≤ rootGroupPoints B.i a.1 :=
  (Subgroup.closure_le _).mpr (B.apartment.filtrationBlock_subset_rootGroupPoints x _ a.1)

/-- The specified comparisons on the root blocks of two nonmultipliable indivisible roots
commute with a pair `(P, d)` of point and tangent maps, provided `d` carries the root
vector coordinate of every root-group point `g` to that of `P g` and maps the
denominator lattice of the first block into that of the second. -/
theorem moyPrasadRootHom_commutes_of_nonmultipliable
    (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (C : BuildingData L H') (hC : IsTorus C.centralizer.Z) (y : C.Apartment)
    (P : rationalPoints H →* rationalPoints H')
    (d : GenericLie (fixedFieldIntegers F) H →+ GenericLie (fixedFieldIntegers L) H')
    (a : B.IndivisibleRoot) (a' : C.IndivisibleRoot)
    (ha2 : 2 • a.1.val ∉ relativeRoots B.i) (ha2' : 2 • a'.1.val ∉ relativeRoots C.i)
    (hvec : ∀ [Smooth H.X.hom] [Smooth H'.X.hom] (hhigh : HasNoHigherRoots B.i a.1.val)
      (hhigh' : HasNoHigherRoots C.i a'.1.val) (g : rationalPoints H),
      g ∈ rootGroupPoints B.i a.1.val →
        d (rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh
            (fixedFieldIntegers F) g) =
          rootVectorLie C.i C.isMaximalSplitTorus.1.1 a'.1.property.1 hhigh'
            (fixedFieldIntegers L) (P g))
    {r s n m : ℝ≥0}
    (hL : ∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, d Z ∈ C.moyPrasadRootBlockLie hC y a' m)
    {ρ : B.MoyPrasadRootHom hT x a r s} {ρ' : C.MoyPrasadRootHom hC y a' n m}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ) (hρ' : C.IsMoyPrasadRootHom hC y a' ρ') :
    MoyPrasadHom.Commutes P d ρ ρ' := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : Smooth H'.X.hom := C.isConnectedReductive.smooth
  have hz : (2 : ℤ) • a.1.val ∉ relativeRoots B.i := by
    rwa [two_zsmul, ← two_nsmul]
  have hz' : (2 : ℤ) • a'.1.val ∉ relativeRoots C.i := by
    rwa [two_zsmul, ← two_nsmul]
  have hhigh := B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i
    B.isMaximalSplitTorus.1.1 hz
  have hhigh' := C.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem C.i
    C.isMaximalSplitTorus.1.1 hz'
  intro g g' hg X Y hY hφ
  refine Exists.elim (B.moyPrasadRootHom_apply_of_nonmultipliable hT x a ha2 hhigh hρ g)
    (fun Z hZ => Exists.elim
      (C.moyPrasadRootHom_apply_of_nonmultipliable hC y a' ha2' hhigh' hρ' g')
      (fun Z' hZ' => ?_))
  have hXZ : (QuotientAddGroup.mk X : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup ⧸
      (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup.addSubgroupOf
        (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup) = QuotientAddGroup.mk Z :=
    Multiplicative.ofAdd.injective (hφ.symm.trans hZ.2)
  have hdiff₀ := QuotientAddGroup.eq.mp hXZ
  have hdiff : -(X : GenericLie (fixedFieldIntegers F) H) + (Z : GenericLie (fixedFieldIntegers F) H) ∈
      B.moyPrasadRootBlockLie hT x a s := hdiff₀
  have hgroot : (g : rationalPoints H) ∈ rootGroupPoints B.i a.1.val :=
    B.rootBlockSubgroup_le_rootGroupPoints x r a.1 g.property
  have hvg := hvec hhigh hhigh' g hgroot
  have heq : d (-(X : GenericLie (fixedFieldIntegers F) H) + (Z : GenericLie (fixedFieldIntegers F) H)) =
      -(Y : GenericLie (fixedFieldIntegers L) H') + (Z' : GenericLie (fixedFieldIntegers L) H') := by
    rw [map_add, map_neg, ← hY, hZ.1, hvg, ← hg, ← hZ'.1]
  have hup : -(Y : GenericLie (fixedFieldIntegers L) H') + (Z' : GenericLie (fixedFieldIntegers L) H') ∈
      C.moyPrasadRootBlockLie hC y a' m := heq ▸ hL _ hdiff
  have hYZ : (QuotientAddGroup.mk Y : (C.moyPrasadRootBlockLie hC y a' n).toAddSubgroup ⧸
      (C.moyPrasadRootBlockLie hC y a' m).toAddSubgroup.addSubgroupOf
        (C.moyPrasadRootBlockLie hC y a' n).toAddSubgroup) = QuotientAddGroup.mk Z' :=
    QuotientAddGroup.eq.mpr hup
  exact hZ'.2.trans (congrArg Multiplicative.ofAdd hYZ.symm)

end MaximalUnramified.BuildingData

/-- The specified comparisons on the root blocks of nonmultipliable indivisible roots
commute with a pair of point and tangent maps that matches the root vector coordinates on
root-group points and the denominator lattices of the two blocks. -/
def NonmultipliableRootHomCommutesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (H' : GroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))) [IsAffineHom H'.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (C : MaximalUnramified.BuildingData L H') (hC : IsTorus C.centralizer.Z) (y : C.Apartment)
    (P : rationalPoints H →* rationalPoints H')
    (d : GenericLie (fixedFieldIntegers F) H →+ GenericLie (fixedFieldIntegers L) H')
    (a : B.IndivisibleRoot) (a' : C.IndivisibleRoot),
    2 • a.1.val ∉ relativeRoots B.i → 2 • a'.1.val ∉ relativeRoots C.i →
    (∀ [Smooth H.X.hom] [Smooth H'.X.hom] (hhigh : HasNoHigherRoots B.i a.1.val)
      (hhigh' : HasNoHigherRoots C.i a'.1.val) (g : rationalPoints H),
      g ∈ rootGroupPoints B.i a.1.val →
        d (rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 hhigh
            (fixedFieldIntegers F) g) =
          rootVectorLie C.i C.isMaximalSplitTorus.1.1 a'.1.property.1 hhigh'
            (fixedFieldIntegers L) (P g)) →
    ∀ {r s n m : ℝ≥0},
      (∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, d Z ∈ C.moyPrasadRootBlockLie hC y a' m) →
      ∀ (ρ : B.MoyPrasadRootHom hT x a r s) (ρ' : C.MoyPrasadRootHom hC y a' n m),
        B.IsMoyPrasadRootHom hT x a ρ → C.IsMoyPrasadRootHom hC y a' ρ' →
          MoyPrasadHom.Commutes P d ρ ρ'

/-- Proof of `NonmultipliableRootHomCommutesStatement` from
`MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_nonmultipliable`. -/
theorem nonmultipliableRootHomCommutes : NonmultipliableRootHomCommutesStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ B hT x C hC y P d a a' ha2 ha2' hvec _ _ _ _ hL _ _ hρ hρ' =>
    MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_nonmultipliable B hT x C hC y
      P d a a' ha2 ha2' hvec hL hρ hρ'

end Langlands.Geometry.Building

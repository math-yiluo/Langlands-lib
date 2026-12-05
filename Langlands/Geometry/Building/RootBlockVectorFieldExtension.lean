import Langlands.Geometry.Building.RootVectorLieFieldExtension
import Langlands.GroupScheme.Rational.RootSubgroupBaseChange
import Langlands.Geometry.Building.KPMoyPrasadRootComparisonProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof

/-! # Root block vector coordinates under field extension

For a split torus `S → G` over a field `k`, a root `a` whose double has no higher multiples and
a field extension `K/k`, scalar extension preserves the infinitesimal torus commutator condition
(`RelativeRoot.IsTorusCommutatorTangent.fieldExtend`). Since a block vector coordinate
(`IsBlockVectorLie`) of a root-group point is the unique weight vector with that condition
modulo the doubled root group, scalar extension of tangent vectors carries block vector
coordinates to block vector coordinates (`IsBlockVectorLie.baseChangeMap_eq`).

The specified comparison on the root block of a multipliable indivisible root sends a product
`v w` of points of the depth-`r` filtrations of `a` and `2a` to the class of the block vector
coordinate of `v` plus the doubled-root vector coordinate of `w`
(`moyPrasadRootHom_apply_of_multipliable`). Hence two such comparisons, over two
non-archimedean local fields, commute with any pair of point and tangent maps that matches
these coordinates, the two filtrations and the denominator lattices
(`MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_multipliable`,
`MultipliableRootHomCommutesStatement`, proved by `multipliableRootHomCommutes`). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.RelativeRoot

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "i_K" i => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private local instance commutatorBaseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

omit [IsAffineHom G.X.hom] in
/-- The dual-number extension of a tangent vector over the actual pullback, read
on original points over a test algebra. -/
private theorem affineBaseChangeEquiv_kernelFieldExtension {A : Type u} [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] (f : DualNumber K →ₐ[K] A)
    (X : Additive (lieKernel G k)) :
    Lie.affineBaseChangeEquiv k K G A
        (Lie.affineMap G_K f (Lie.kernelFieldExtension (K := K) G X.toMul).val) =
      Lie.affineMap G ((f.restrictScalars k).comp
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k K)))
        X.toMul.val := by
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineMap_comp]
  congr 1
  change ((Lie.kernelBaseChangeEquiv k K G K)
      ((Lie.kernelBaseChangeEquiv k K G K).symm (lieKernelMap G (Algebra.ofId k K) X.toMul))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

omit [IsAffineHom G.X.hom] in
/-- The test-algebra image of the scalar extension of a rational point. -/
private theorem affineBaseChangeEquiv_rationalExtend_test {A : Type u} [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] (v : rationalPoints G) :
    Lie.affineBaseChangeEquiv k K G A (Lie.affineMap G_K (Algebra.ofId K A)
        (rationalCoeffEquiv K G_K (rationalExtend k K G v))) =
      Lie.affineMap G (Algebra.ofId k A) (rationalCoeffEquiv k G v) := by
  have hφ : ((Algebra.ofId K A).restrictScalars k).comp (Algebra.ofId k K) = Algebra.ofId k A :=
    AlgHom.ext fun x => (IsScalarTower.algebraMap_apply k K A x).symm
  rw [Lie.affineBaseChangeEquiv_naturality, affineBaseChangeEquiv_rationalExtend,
    ← Lie.affineMap_comp, hφ]

omit [IsAffineHom G.X.hom] in
/-- Scalar extension carries the infinitesimal torus commutator condition, with its
subgroup modulus, to the base-changed torus, character, point and tangent vector. -/
theorem IsTorusCommutatorTangent.fieldExtend (i : S.toGrp ⟶ G) {a : characterLattice S}
    {N : SubgroupFunctor G} {v : rationalPoints G} {X : Additive (lieKernel G k)}
    (h : IsTorusCommutatorTangent i a N v X) :
    IsTorusCommutatorTangent (i_K i) (characterLattice.baseChange b S a) (N.baseChange b)
      (rationalExtend k K G v)
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X.toMul)) := by
  intro A _ _ f t ht
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  let c := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k K)
  let f' : DualNumber k →ₐ[k] A := (f.restrictScalars k).comp c
  have hc : c (1 + TrivSqZeroExt.inr (1 : k)) = 1 + TrivSqZeroExt.inr (1 : K) := by
    rw [map_add, map_one]
    congr 1
    apply TrivSqZeroExt.ext
    · exact map_zero (Algebra.ofId k K)
    · exact map_one (Algebra.ofId k K)
  have ht' : (Lie.characterValue a (Lie.affineBaseChangeEquiv k K S.toGrp A t) : A) =
      f' (1 + TrivSqZeroExt.inr (1 : k)) := by
    rw [← Lie.characterValue_baseChange]
    change _ = f (c (1 + TrivSqZeroExt.inr (1 : k)))
    rw [hc]
    exact ht
  have hz := h A f' (Lie.affineBaseChangeEquiv k K S.toGrp A t) ht'
  let vA := Lie.affineMap G_K (Algebra.ofId K A)
    (rationalCoeffEquiv K G_K (rationalExtend k K G v))
  let z := (Lie.affineMap G_K f (Lie.kernelFieldExtension (K := K) G X.toMul).val)⁻¹ *
    ((t ≫ (i_K i).hom.hom) * vA * (t ≫ (i_K i).hom.hom)⁻¹ * vA⁻¹)
  have hz' : (Lie.affineMap G f' X.toMul.val)⁻¹ *
        ((Lie.affineBaseChangeEquiv k K S.toGrp A t ≫ i.hom.hom) *
          Lie.affineMap G (Algebra.ofId k A) (rationalCoeffEquiv k G v) *
          (Lie.affineBaseChangeEquiv k K S.toGrp A t ≫ i.hom.hom)⁻¹ *
          (Lie.affineMap G (Algebra.ofId k A) (rationalCoeffEquiv k G v))⁻¹) ∈
      N.carrier ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := hz
  have heq : Lie.affineBaseChangeEquiv k K G A z =
      (Lie.affineMap G f' X.toMul.val)⁻¹ *
        ((Lie.affineBaseChangeEquiv k K S.toGrp A t ≫ i.hom.hom) *
          Lie.affineMap G (Algebra.ofId k A) (rationalCoeffEquiv k G v) *
          (Lie.affineBaseChangeEquiv k K S.toGrp A t ≫ i.hom.hom)⁻¹ *
          (Lie.affineMap G (Algebra.ofId k A) (rationalCoeffEquiv k G v))⁻¹) := by
    simp only [z, vA, f', c, map_mul, map_inv, Lie.affineBaseChangeEquiv_target,
      affineBaseChangeEquiv_rationalExtend_test, affineBaseChangeEquiv_kernelFieldExtension]
  rw [← heq] at hz'
  have h' := N.comp_mem (Lie.affineBaseTestIso k K A).hom hz'
  change (Lie.affineBaseTestIso k K A).hom ≫ ((Lie.affineBaseTestIso k K A).inv ≫
    GroupScheme.baseChangePointsEquiv b G _ z) ∈ N.carrier _ at h'
  rw [Iso.hom_inv_id_assoc] at h'
  change z ∈ (N.baseChange b).carrier _
  rw [SubgroupFunctor.mem_baseChange]
  exact h'

end Langlands.GroupScheme.RelativeRoot

namespace Langlands.Geometry.Building

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (i : S.toGrp ⟶ G)

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private local instance blockVectorBaseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private local instance blockVectorBaseChangeSmooth : Smooth (G_K).X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

/-- Scalar extension of tangent vectors carries a block vector coordinate of a root-group
point to any block vector coordinate, for the base-changed torus and root, of its scalar
extension. Both are the unique weight vector with the infinitesimal torus commutator of
the point modulo the doubled root group. -/
theorem IsBlockVectorLie.baseChangeMap_eq (R R' : Type u) [CommRing R] [Algebra R k]
    [CommRing R'] [Algebra R' K] (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (h2 : HasNoHigherRoots i (2 • a))
    {θ : rationalPoints G → GenericLie R G} (hθ : IsBlockVectorLie i a R θ)
    {θ' : rationalPoints G_K → GenericLie R' G_K}
    (hθ' : IsBlockVectorLie i_K (characterLattice.baseChange b S a) R' θ')
    {v : rationalPoints G} (hv : v ∈ rootGroupPoints i a) :
    GenericLie.baseChangeMap R R' K G (θ v) = θ' (rationalExtend k K G v) := by
  have hvK := rationalExtend_mem_rootGroupPoints (K := K) i a hv
  have haK : characterLattice.baseChange b S a ≠ 0 :=
    (characterLattice.baseChangeEquiv b S hS).map_ne_zero_iff.mpr ha
  have h2K : HasNoHigherRoots i_K (2 • characterLattice.baseChange b S a) := by
    have h := HasNoHigherRoots.baseChange (k := k) (K := K) (S := S) (G := G) (a := 2 • a) hS i h2
    rwa [map_nsmul] at h
  obtain ⟨hw, hcomm⟩ := hθ.2.2 v hv
  obtain ⟨hw', hcomm'⟩ := hθ'.2.2 _ hvK
  have hwL : Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[k] GenericLie.equiv R G (θ v)) ∈
      weightSpace i_K (characterLattice.baseChange b S a) :=
    weightSpace_baseChange_mem G i a hw
  rw [Lie.schemeScalarExtension_one_tmul] at hwL
  have hcommL := hcomm.fieldExtend (K := K) i
  rw [← subgroup_baseChange, map_nsmul] at hcommL
  have heq := IsTorusCommutatorTangent.eq_of_double (hS.baseChange b) haK h2K
    (X := ⟨_, hwL⟩) (Y := ⟨_, hw'⟩) hcommL hcomm'
  apply (GenericLie.equiv R' G_K).injective
  rw [GenericLie.baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val heq

omit [Smooth G.X.hom] in
/-- Two block vector coordinates agree on root-group points. -/
theorem IsBlockVectorLie.eq_of_mem_rootGroupPoints [Smooth G.X.hom] (R : Type u) [CommRing R]
    [Algebra R k] (hS : IsSplitTorus S.toGrp) {a : characterLattice S} (ha : a ≠ 0)
    (h2 : HasNoHigherRoots i (2 • a)) {θ θ' : rationalPoints G → GenericLie R G}
    (hθ : IsBlockVectorLie i a R θ) (hθ' : IsBlockVectorLie i a R θ')
    {v : rationalPoints G} (hv : v ∈ rootGroupPoints i a) : θ v = θ' v := by
  obtain ⟨hw, hcomm⟩ := hθ.2.2 v hv
  obtain ⟨hw', hcomm'⟩ := hθ'.2.2 v hv
  have heq := IsTorusCommutatorTangent.eq_of_double hS ha h2
    (X := ⟨_, hw⟩) (Y := ⟨_, hw'⟩) hcomm hcomm'
  exact (GenericLie.equiv R G).injective (congrArg Subtype.val heq)

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {H' : GroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))} [IsAffineHom H'.X.hom]

/-- For a multipliable indivisible root, every block vector coordinate of a point of the
depth-`r` filtration of `a`, plus the doubled-root vector coordinate of a point of the
depth-`r` filtration of `2a`, lies in the depth-`r` root block of the Lie lattice. -/
theorem blockVector_add_doubleVector_mem (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (a : B.IndivisibleRoot) (ha : 2 • a.1.val ∈ relativeRoots B.i) (r : ℝ≥0)
    {θ : rationalPoints H → GenericLie (fixedFieldIntegers F) H}
    (hθ : IsBlockVectorLie B.i a.1.val (fixedFieldIntegers F) θ)
    {v : rationalPoints H} (hv : v ∈ B.filtration x a.1.val r)
    {w : rationalPoints H} (hw : w ∈ B.filtration x (2 • a.1.val) r) :
    θ v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨Q, hQ⟩ := exists_moyPrasadUnitaryChart B a ha
  have h2r : r ≤ 2 * r := by
    rw [two_mul]
    exact le_add_self
  have hon := B.exists_moyPrasadRootHom_on_products hT x a ha r r le_rfl h2r Q.coords hQ.1
  refine Exists.elim hon (fun θ₀ h₀ => ?_)
  have hvroot : v ∈ rootGroupPoints B.i a.1.val :=
    B.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) a.1.val
      ⟨v, hv, 1, Subgroup.one_mem _, mul_one v⟩
  have heq : θ v = θ₀ v := IsBlockVectorLie.eq_of_mem_rootGroupPoints B.i _
    B.isMaximalSplitTorus.1.1 a.1.property.1
    (hasNoHigherRoots_two_nsmul (B.rootBlock_noHigherMultiples a)) hθ h₀.1 hvroot
  rw [heq]
  exact h₀.2.1 v hv w hw

/-- The specified comparisons on the root blocks of two multipliable indivisible roots
commute with a pair `(P, d)` of point and tangent maps, provided `d` matches block vector
coordinates and doubled-root vector coordinates, `P` maps the depth-`r` filtrations of `a`
and `2a` into the depth-`n` filtrations of `a'` and `2a'`, and `d` maps the denominator
lattice of the first block into that of the second. -/
theorem moyPrasadRootHom_commutes_of_multipliable
    (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (C : BuildingData L H') (hC : IsTorus C.centralizer.Z) (y : C.Apartment)
    (P : rationalPoints H →* rationalPoints H')
    (d : GenericLie (fixedFieldIntegers F) H →+ GenericLie (fixedFieldIntegers L) H')
    (a : B.IndivisibleRoot) (a' : C.IndivisibleRoot)
    (ha2 : 2 • a.1.val ∈ relativeRoots B.i) (ha2' : 2 • a'.1.val ∈ relativeRoots C.i)
    (hvecV : ∀ (θ : rationalPoints H → GenericLie (fixedFieldIntegers F) H)
      (θ' : rationalPoints H' → GenericLie (fixedFieldIntegers L) H'),
      IsBlockVectorLie B.i a.1.val (fixedFieldIntegers F) θ →
      IsBlockVectorLie C.i a'.1.val (fixedFieldIntegers L) θ' →
      ∀ v ∈ rootGroupPoints B.i a.1.val, d (θ v) = θ' (P v))
    (hvecW : ∀ w ∈ rootGroupPoints B.i (2 • a.1.val),
      d (B.moyPrasadDoubleVectorLie a w) = C.moyPrasadDoubleVectorLie a' (P w))
    {r s n m : ℝ≥0} (hrs : r ≤ s) (hs : s ≤ 2 * r) (hnm : n ≤ m) (hm : m ≤ 2 * n)
    (hPa : ∀ v ∈ B.filtration x a.1.val r, P v ∈ C.filtration y a'.1.val n)
    (hP2 : ∀ w ∈ B.filtration x (2 • a.1.val) r, P w ∈ C.filtration y (2 • a'.1.val) n)
    (hL : ∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, d Z ∈ C.moyPrasadRootBlockLie hC y a' m)
    {ρ : B.MoyPrasadRootHom hT x a r s} {ρ' : C.MoyPrasadRootHom hC y a' n m}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ) (hρ' : C.IsMoyPrasadRootHom hC y a' ρ') :
    MoyPrasadHom.Commutes P d ρ ρ' := by
  intro g g' hg X Y hY hφ
  refine Exists.elim (B.moyPrasadRootHom_apply_of_multipliable hT x a ha2 hrs hs hρ)
    (fun θ hθ => Exists.elim (C.moyPrasadRootHom_apply_of_multipliable hC y a' ha2' hnm hm hρ')
      (fun θ' hθ' => ?_))
  have hgmem : (g : rationalPoints H) ∈
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a.1.val := by
    exact (B.rootBlockSubgroup_eq_filtrationBlockSubgroup x r a.1).le g.property
  refine Exists.elim (Set.mem_mul.mp hgmem) (fun v hv' => Exists.elim hv'.2 (fun w hw' => ?_))
  have hv : v ∈ B.filtration x a.1.val r := hv'.1
  have hw : w ∈ B.filtration x (2 • a.1.val) r := by
    have h := hw'.1
    rw [B.apartment.doubleFiltration_of_mem x a.1.val r ha2] at h
    exact h
  have hvw : v * w = (g : rationalPoints H) := hw'.2
  have hX₀ := B.blockVector_add_doubleVector_mem hT x a ha2 r hθ.1 hv hw
  have hρg := hθ.2 g v hv w hw hvw hX₀
  have hPv := hPa v hv
  have hPw := hP2 w hw
  have hY₀ := C.blockVector_add_doubleVector_mem hC y a' ha2' n hθ'.1 hPv hPw
  have hρg' := hθ'.2 g' (P v) hPv (P w) hPw (by rw [← map_mul, hvw, hg]) hY₀
  have hXZ : (QuotientAddGroup.mk X : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup ⧸
      (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup.addSubgroupOf
        (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup) = QuotientAddGroup.mk ⟨_, hX₀⟩ :=
    Multiplicative.ofAdd.injective (hφ.symm.trans hρg)
  have hdiff₀ := QuotientAddGroup.eq.mp hXZ
  have hdiff : -(X : GenericLie (fixedFieldIntegers F) H) +
      (θ v + B.moyPrasadDoubleVectorLie a w) ∈ B.moyPrasadRootBlockLie hT x a s := hdiff₀
  have hvroot : v ∈ rootGroupPoints B.i a.1.val :=
    B.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) a.1.val
      ⟨v, hv, 1, Subgroup.one_mem _, mul_one v⟩
  have hwroot : w ∈ rootGroupPoints B.i (2 • a.1.val) :=
    B.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) (2 • a.1.val)
      ⟨w, hw, 1, Subgroup.one_mem _, mul_one w⟩
  have heq : d (-(X : GenericLie (fixedFieldIntegers F) H) +
      (θ v + B.moyPrasadDoubleVectorLie a w)) =
      -(Y : GenericLie (fixedFieldIntegers L) H') +
        (θ' (P v) + C.moyPrasadDoubleVectorLie a' (P w)) := by
    rw [map_add, map_neg, map_add, ← hY, hvecV θ θ' hθ.1 hθ'.1 v hvroot, hvecW w hwroot]
  have hup : -(Y : GenericLie (fixedFieldIntegers L) H') +
      (θ' (P v) + C.moyPrasadDoubleVectorLie a' (P w)) ∈ C.moyPrasadRootBlockLie hC y a' m :=
    heq ▸ hL _ hdiff
  have hYZ : (QuotientAddGroup.mk Y : (C.moyPrasadRootBlockLie hC y a' n).toAddSubgroup ⧸
      (C.moyPrasadRootBlockLie hC y a' m).toAddSubgroup.addSubgroupOf
        (C.moyPrasadRootBlockLie hC y a' n).toAddSubgroup) = QuotientAddGroup.mk ⟨_, hY₀⟩ :=
    QuotientAddGroup.eq.mpr hup
  exact hρg'.trans (congrArg Multiplicative.ofAdd hYZ.symm)

end Langlands.Geometry.Building.MaximalUnramified.BuildingData

namespace Langlands.Geometry.Building

/-- The specified comparisons on the root blocks of multipliable indivisible roots commute with
a pair of point and tangent maps that matches block vector coordinates and doubled-root vector
coordinates on root-group points, maps the depth-`r` filtrations of `a` and `2a` into the
depth-`n` filtrations of `a'` and `2a'`, and maps the denominator lattices. -/
def MultipliableRootHomCommutesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (H' : GroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))) [IsAffineHom H'.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (C : MaximalUnramified.BuildingData L H') (hC : IsTorus C.centralizer.Z) (y : C.Apartment)
    (P : rationalPoints H →* rationalPoints H')
    (d : GenericLie (fixedFieldIntegers F) H →+ GenericLie (fixedFieldIntegers L) H')
    (a : B.IndivisibleRoot) (a' : C.IndivisibleRoot),
    2 • a.1.val ∈ relativeRoots B.i → 2 • a'.1.val ∈ relativeRoots C.i →
    (∀ (θ : rationalPoints H → GenericLie (fixedFieldIntegers F) H)
      (θ' : rationalPoints H' → GenericLie (fixedFieldIntegers L) H'),
      IsBlockVectorLie B.i a.1.val (fixedFieldIntegers F) θ →
      IsBlockVectorLie C.i a'.1.val (fixedFieldIntegers L) θ' →
      ∀ v ∈ rootGroupPoints B.i a.1.val, d (θ v) = θ' (P v)) →
    (∀ w ∈ rootGroupPoints B.i (2 • a.1.val),
      d (B.moyPrasadDoubleVectorLie a w) = C.moyPrasadDoubleVectorLie a' (P w)) →
    ∀ {r s n m : ℝ≥0}, r ≤ s → s ≤ 2 * r → n ≤ m → m ≤ 2 * n →
      (∀ v ∈ B.filtration x a.1.val r, P v ∈ C.filtration y a'.1.val n) →
      (∀ w ∈ B.filtration x (2 • a.1.val) r, P w ∈ C.filtration y (2 • a'.1.val) n) →
      (∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, d Z ∈ C.moyPrasadRootBlockLie hC y a' m) →
      ∀ (ρ : B.MoyPrasadRootHom hT x a r s) (ρ' : C.MoyPrasadRootHom hC y a' n m),
        B.IsMoyPrasadRootHom hT x a ρ → C.IsMoyPrasadRootHom hC y a' ρ' →
          MoyPrasadHom.Commutes P d ρ ρ'

/-- Proof of `MultipliableRootHomCommutesStatement` from
`MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_multipliable`. -/
theorem multipliableRootHomCommutes : MultipliableRootHomCommutesStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ B hT x C hC y P d a a' ha2 ha2' hvecV hvecW _ _ _ _
    hrs hs hnm hm hPa hP2 hL _ _ hρ hρ' =>
    MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_multipliable B hT x C hC y
      P d a a' ha2 ha2' hvecV hvecW hrs hs hnm hm hPa hP2 hL hρ hρ'

end Langlands.Geometry.Building

import Langlands.Geometry.Building.TameDescent.RamifiedProductAssembly
import Langlands.Geometry.Building.TameDescent.RamifiedTorusMoyPrasad
import Langlands.Geometry.Building.RootBlockVectorFieldExtension
import Langlands.Geometry.Building.RootVectorLieFieldExtension

/-! # Product Moy–Prasad comparisons under ramified scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.RelativeRoot

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedFiniteType :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- The pullback of an indivisible root of a split torus to an extension field is an
indivisible root of the base-changed torus. -/
theorem baseChange_mem_indivisibleRoots (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    {a : characterLattice T} (ha : a ∈ indivisibleRoots i) :
    characterLattice.baseChange (algebraBaseMap k K) T a ∈
      indivisibleRoots (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i) := by
  refine ⟨(mem_roots_baseChange_iff G T hT i a).mpr ha.1, ?_⟩
  intro c hc m hm he
  have hc' : c ∈ (characterLattice.baseChange (algebraBaseMap k K) T) '' roots i := by
    rw [← roots_baseChange G T hT i]
    exact hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc'
  refine ha.2 c₀ hc₀ m hm ((hT.characterLattice_baseChange_bijective (algebraBaseMap k K) T).injective ?_)
  rw [map_nsmul]
  exact he

/-- Scalar extension of tangent vectors carries the span of the positive multiples of a
character into the span of the positive multiples of its pullback. -/
theorem kernelFieldExtension_mem_positiveWeightSpan (i : T.toGrp ⟶ G) (a : characterLattice T)
    {x : Additive (lieKernel G k)} (hx : x ∈ positiveWeightSpan i a) :
    Additive.ofMul (Lie.kernelFieldExtension (K := K) G x.toMul) ∈
      positiveWeightSpan (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
        (characterLattice.baseChange (algebraBaseMap k K) T a) := by
  refine Submodule.iSup_induction _ (motive := fun x : Additive (lieKernel G k) =>
      Additive.ofMul (Lie.kernelFieldExtension (K := K) G x.toMul) ∈
        positiveWeightSpan (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
          (characterLattice.baseChange (algebraBaseMap k K) T a)) hx ?_ ?_ ?_
  · intro n x hx
    have h := weightSpace_baseChange_mem (K := K) G i (n.val • a) hx
    rw [Lie.schemeScalarExtension_one_tmul, map_nsmul] at h
    exact (le_iSup (fun n : {n : ℕ // 0 < n} =>
      weightSpace (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
        (n.val • characterLattice.baseChange (algebraBaseMap k K) T a)) n) h
  · have h : Lie.kernelFieldExtension (K := K) G
        (Additive.toMul (0 : Additive (lieKernel G k))) = 1 :=
      map_one _
    change Additive.ofMul (Lie.kernelFieldExtension (K := K) G
      (Additive.toMul (0 : Additive (lieKernel G k)))) ∈ _
    rw [h]
    exact Submodule.zero_mem _
  · intro x y hx hy
    have h : Lie.kernelFieldExtension (K := K) G (Additive.toMul (x + y)) =
        Lie.kernelFieldExtension (K := K) G x.toMul *
          Lie.kernelFieldExtension (K := K) G y.toMul :=
      map_mul _ _ _
    change Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Additive.toMul (x + y))) ∈ _
    rw [h]
    exact Submodule.add_mem _ hx hy

/-- Scalar extension of tangent vectors of `G` carries a vector in the span of the positive
multiples of a character to a vector in the span of the positive multiples of its pullback. -/
theorem baseChangeMap_mem_positiveWeightSpan (R R' : Type u) [CommRing R] [Algebra R k]
    [CommRing R'] [Algebra R' K] (i : T.toGrp ⟶ G) (a : characterLattice T)
    {X : GenericLie R G} (hX : GenericLie.equiv R G X ∈ positiveWeightSpan i a) :
    GenericLie.equiv R' ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)
        (GenericLie.baseChangeMap R R' K G X) ∈
      positiveWeightSpan (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map i)
        (characterLattice.baseChange (algebraBaseMap k K) T a) := by
  rw [GenericLie.baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  exact kernelFieldExtension_mem_positiveWeightSpan i a hX

end Langlands.GroupScheme.RelativeRoot

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (w : Valuation K (WithZero (Multiplicative ℤ)))
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeDataAffine : IsAffineHom (baseChanged k K H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

/-- The identity based isomorphism of a base-changed torus inclusion. -/
theorem baseChange_refl_based (B : IntegerValuationBuildingData v H) :
    (GroupScheme.baseChange (algebraBaseMap k K)).map B.i ≫ (Iso.refl (baseChanged k K H)).hom =
      CommGroupScheme.groupHom
          (Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)).hom ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map B.i := by
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp]

/-- Building data over `K` on the literal base change `S_K → H_K` of the torus inclusion of
`B`, whose centralizer datum is the literal base change of that of `B`. The reference
centralizer datum only certifies that restriction evaluation for the base-changed centralizer
is bijective: the map from the real cocharacter space of `S_K` to the real-valued additive maps
on the rational characters of the base-changed centralizer, sending a vector to the evaluation
of restricted characters on it. -/
structure BaseChange (B : IntegerValuationBuildingData v H) where
  /-- The base-changed group is connected reductive. -/
  isConnectedReductive : IsConnectedReductive (baseChanged k K H)
  /-- The base-changed torus is a maximal split torus. -/
  isMaximalSplitTorus : IsMaximalSplitTorus
    (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
  /-- A centralizer datum of the base-changed torus inclusion. -/
  reference : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
    (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
  /-- The apartment class over `K`. -/
  apartment : haveI := mono_of_isMaximalSplitTorus isMaximalSplitTorus
    KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
      (IntegerValuation.order w)
  /-- The apartment class is compatible with the base-changed centralizer datum. -/
  isOmegaCompatible : haveI := mono_of_isMaximalSplitTorus isMaximalSplitTorus
    IntegerValuation.IsOmegaCompatible w apartment
      (B.centralizer.baseChangeOfBasedIso reference (Iso.refl _) (Iso.refl _)
        B.baseChange_refl_based)

namespace BaseChange

variable {w} {B : IntegerValuationBuildingData v H} (R : B.BaseChange w)

/-- The literal base change of the centralizer datum of `B`. -/
abbrev centralizerData :
    CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i) :=
  B.centralizer.baseChangeOfBasedIso R.reference (Iso.refl _) (Iso.refl _) B.baseChange_refl_based

/-- The building data over `K` on the base-changed torus inclusion. -/
abbrev buildingData : IntegerValuationBuildingData w (baseChanged k K H) :=
  baseChangeData B R.isConnectedReductive R.isMaximalSplitTorus R.apartment R.centralizerData
    R.isOmegaCompatible

theorem baseChange_mem_relativeRoots {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    characterLattice.baseChange (algebraBaseMap k K) B.S a ∈ relativeRoots R.buildingData.i := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  exact (mem_roots_baseChange_iff H B.S B.isMaximalSplitTorus.1.1 B.i a).mpr ha

/-- Scalar extension of tangent vectors carries the span of the positive multiples of a
character into the span of the positive multiples of its pullback, for the base-changed
building data. -/
theorem baseChangeMap_mem_positiveWeightSpan (R₀ R₀' : Type u) [CommRing R₀] [Algebra R₀ k]
    [CommRing R₀'] [Algebra R₀' K] {a : characterLattice B.S} {X : GenericLie R₀ H}
    (hX : GenericLie.equiv R₀ H X ∈ RelativeRoot.positiveWeightSpan B.i a) :
    GenericLie.equiv R₀' (baseChanged k K H) (GenericLie.baseChangeMap R₀ R₀' K H X) ∈
      RelativeRoot.positiveWeightSpan R.buildingData.i
        (characterLattice.baseChange (algebraBaseMap k K) B.S a) := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  exact RelativeRoot.baseChangeMap_mem_positiveWeightSpan R₀ R₀' B.i a hX

theorem baseChange_mem_indivisibleRoots {a : characterLattice B.S}
    (ha : a ∈ RelativeRoot.indivisibleRoots B.i) :
    characterLattice.baseChange (algebraBaseMap k K) B.S a ∈
      RelativeRoot.indivisibleRoots R.buildingData.i := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  exact RelativeRoot.baseChange_mem_indivisibleRoots B.isMaximalSplitTorus.1.1 B.i ha

/-- Scalar extension of tangent vectors carries the root vector coordinate of a root-group
point of `a` to the root vector coordinate of its scalar extension, for the pullback of `a`
to the base-changed building data. -/
theorem rootVectorLie_eq (R₀ R₀' : Type u) [CommRing R₀] [Algebra R₀ k] [CommRing R₀']
    [Algebra R₀' K] [Smooth H.X.hom] [Smooth (baseChanged k K H).X.hom]
    {a : characterLattice B.S} (ha : a ≠ 0) (hhigh : HasNoHigherRoots B.i a)
    {a' : characterLattice R.buildingData.S} (ha' : a' ≠ 0)
    (hhigh' : HasNoHigherRoots R.buildingData.i a')
    (h : a' = characterLattice.baseChange (algebraBaseMap k K) B.S a)
    {g : rationalPoints H} (hg : g ∈ rootGroupPoints B.i a) :
    GenericLie.baseChangeMap R₀ R₀' K H
        (rootVectorLie B.i B.isMaximalSplitTorus.1.1 ha hhigh R₀ g) =
      rootVectorLie R.buildingData.i R.buildingData.isMaximalSplitTorus.1.1 ha' hhigh' R₀'
        (rationalExtend k K H g) :=
  rootVectorLie_baseChangeData R₀ R₀' B R.isConnectedReductive R.isMaximalSplitTorus
    R.apartment R.centralizerData R.isOmegaCompatible ha hhigh ha' hhigh' h hg

/-- Scalar extension of tangent vectors carries a block vector coordinate of a root-group
point of `a` to any block vector coordinate of its scalar extension, for the pullback of `a`
to the base-changed building data. -/
theorem blockVectorLie_eq (R₀ R₀' : Type u) [CommRing R₀] [Algebra R₀ k] [CommRing R₀']
    [Algebra R₀' K] [Smooth H.X.hom] {a : characterLattice B.S} (ha : a ≠ 0)
    (h2 : HasNoHigherRoots B.i (2 • a)) {θ : rationalPoints H → GenericLie R₀ H}
    (hθ : IsBlockVectorLie B.i a R₀ θ)
    {θ' : rationalPoints (baseChanged k K H) → GenericLie R₀' (baseChanged k K H)}
    (hθ' : IsBlockVectorLie R.buildingData.i
      (characterLattice.baseChange (algebraBaseMap k K) B.S a) R₀' θ')
    {g : rationalPoints H} (hg : g ∈ rootGroupPoints B.i a) :
    GenericLie.baseChangeMap R₀ R₀' K H (θ g) = θ' (rationalExtend k K H g) :=
  IsBlockVectorLie.baseChangeMap_eq B.i R₀ R₀' B.isMaximalSplitTorus.1.1 ha h2 hθ hθ' hg

end BaseChange

end Langlands.Geometry.Building.IntegerValuationBuildingData

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {H' : GroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))} [IsAffineHom H'.X.hom]

/-- A homomorphism carrying the depth-`r` filtrations of `a` and `2a` into the depth-`n`
filtrations of `a'` and `2a'` carries the depth-`r` root block of `a` into the depth-`n` root
block of `a'`, provided `2a` and `2a'` are roots together. -/
theorem rootBlockSubgroup_le_comap (B : BuildingData F H) (x : B.Apartment)
    (C : BuildingData L H') (y : C.Apartment) (P : rationalPoints H →* rationalPoints H')
    (a : relativeRoots B.i) (a' : relativeRoots C.i) {r n : ℝ≥0}
    (h2 : 2 • a'.val ∈ relativeRoots C.i ↔ 2 • a.val ∈ relativeRoots B.i)
    (hPa : ∀ g ∈ B.filtration x a.val r, P g ∈ C.filtration y a'.val n)
    (hP2 : 2 • a.val ∈ relativeRoots B.i →
      ∀ g ∈ B.filtration x (2 • a.val) r, P g ∈ C.filtration y (2 • a'.val) n) :
    B.rootBlockSubgroup x r a ≤ (C.rootBlockSubgroup y n a').comap P := by
  refine (Subgroup.closure_le _).mpr ?_
  intro g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := hg
  have hu' : P u ∈ C.rootBlockSubgroup y n a' :=
    Subgroup.subset_closure ⟨P u, hPa u hu, 1, Subgroup.one_mem _, mul_one _⟩
  have hv' : P v ∈ C.rootBlockSubgroup y n a' := by
    by_cases ha2 : 2 • a.val ∈ relativeRoots B.i
    · have hv₁ : v ∈ B.filtration x (2 • a.val) r := by
        have h := hv
        change v ∈ B.apartment.doubleFiltration x a.val (r : ℝ) at h
        rwa [B.apartment.doubleFiltration_of_mem x a.val r ha2] at h
      have hv₂ : P v ∈ C.apartment.doubleFiltration y a'.val (n : ℝ) := by
        rw [C.apartment.doubleFiltration_of_mem y a'.val n (h2.mpr ha2)]
        exact hP2 ha2 v hv₁
      exact Subgroup.subset_closure ⟨1, Subgroup.one_mem _, P v, hv₂, one_mul _⟩
    · have h := hv
      change v ∈ B.apartment.doubleFiltration x a.val (r : ℝ) at h
      rw [B.apartment.doubleFiltration_of_not_mem x a.val r ha2] at h
      rw [Subgroup.mem_bot.mp h, map_one]
      exact Subgroup.one_mem _
  change P (u * v) ∈ C.rootBlockSubgroup y n a'
  rw [map_mul]
  exact Subgroup.mul_mem _ hu' hv'

end Langlands.Geometry.Building.MaximalUnramified.BuildingData

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance ramifiedBaseChangedAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L

namespace BuildingData

variable (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)

/-- The pullback of an indivisible relative root of `B` to the base-changed torus, as an
indivisible relative root of the building data over `L`. -/
def baseChangeRoot (a : B.IndivisibleRoot) :
    BuildingData.IndivisibleRoot (F := L) R.buildingData :=
  ⟨⟨_, R.baseChange_mem_relativeRoots a.1.2⟩, R.baseChange_mem_indivisibleRoots a.2⟩

theorem baseChangeRoot_val (a : B.IndivisibleRoot) :
    (B.baseChangeRoot R a).1.val =
      characterLattice.baseChange (algebraBaseMap K K') B.S a.1.val :=
  rfl

theorem two_smul_baseChangeRoot_mem_iff (a : B.IndivisibleRoot) :
    2 • (B.baseChangeRoot R a).1.val ∈ relativeRoots R.buildingData.i ↔
      2 • a.1.val ∈ relativeRoots B.i := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  rw [baseChangeRoot_val, ← map_nsmul]
  exact mem_roots_baseChange_iff H B.S B.isMaximalSplitTorus.1.1 B.i (2 • a.1.val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Scalar extension of tangent vectors carries the root space of `a` into the root space of
its pullback. -/
theorem baseChangeMap_mem_rootLieSpace (a : B.IndivisibleRoot) {X : GenericLie O H}
    (hX : X ∈ B.rootLieSpace a.1) :
    GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.rootLieSpace (F := L) R.buildingData (B.baseChangeRoot R a).1 := by
  have h := R.baseChangeMap_mem_positiveWeightSpan O O' (a := a.1.val) hX
  exact h

end BuildingData

end Langlands.Geometry.Building.MaximalUnramified

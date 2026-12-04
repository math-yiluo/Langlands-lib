import Langlands.Geometry.Building.FieldIsoCharacterCongruence
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedOrder
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedFactorization
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof
import Langlands.GroupScheme.Torus.InducedCompositum
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Geometric torus depth under ramified scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building

/-- Factoring a prime-to-residue-characteristic power through an induced
torus is enough for the positive minimal and standard depths to agree. -/
theorem minimalCongruentPoints_eq_localTorusFiltration_of_factorization
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (D : WeaklyInducedFactorization F T) {r : ℝ≥0} (hr : 0 < r) :
    minimalCongruentPoints F T hT r = localTorusFiltration F T hT r := by
  have : IsAffine D.induced.X.left :=
    SplittingAssembly.isAffine_of_isTorus D.induced.toGrp D.isInduced.isTorus
  apply le_antisymm (minimalCongruentPoints_le_localTorusFiltration F T hT r)
  intro t ht
  have h₀ : t ∈ minimalCongruentPlus F T hT 0 := by
    rw [(minimalCongruentZeroPlus F T hT).1, Set.mem_inter_iff,
      connectedNeronModel_integralPoints]
    exact ⟨localTorusFiltration_antitone F T hT zero_le ht, Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ht⟩⟩
  apply minimalCongruentPoints_mem_of_coprime_pow F T hT h₀ r D.coprime
  have hi : rationalPoints.map (CommGroupScheme.groupHom D.inclusion) t ∈
      localTorusFiltration F D.induced D.isInduced.isTorus r :=
    map_localTorusFiltration_le F T hT D.isInduced.isTorus D.inclusion r ⟨t, ht, rfl⟩
  rw [← minimalCongruentPoints_eq_localTorusFiltration_of_induced F D.induced D.isInduced] at hi
  have hj := minimalCongruentFunctoriality F D.induced T D.isInduced.isTorus hT D.transfer r
    ⟨rationalPoints.map (CommGroupScheme.groupHom D.inclusion) t, hi, rfl⟩
  change (t ≫ (CommGroupScheme.groupHom D.inclusion).hom.hom) ≫
    (CommGroupScheme.groupHom D.transfer).hom.hom ∈ minimalCongruentPoints F T hT r at hj
  rw [← comp_groupHom_comp, D.composite, comp_groupHom_zsmul] at hj
  have hj' : t ^ (D.degree : ℤ) ∈ minimalCongruentPoints F T hT r := by
    simpa only [show CommGroupScheme.groupHom (𝟙 T) = 𝟙 T.toGrp from rfl,
      Grp.id_hom_hom, Category.comp_id] using hj
  simpa only [zpow_natCast] using hj'

private theorem mem_characterCongruence_extend_of_split
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (hT : IsSplitTorus T.toGrp)
    (v : AddValuation k (WithTop ℝ)) (w : AddValuation K (WithTop ℝ))
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (hval : ∀ a : k, ((s : ℝ) : WithTop ℝ) ≤ w (algebraMap k K a) ↔
      ((r : ℝ) : WithTop ℝ) ≤ v a)
    (x : rationalPoints T.toGrp) :
    rationalExtend k K T.toGrp x ∈ characterCongruence w (baseChanged k K T.toGrp) s ↔
      x ∈ characterCongruence v T.toGrp r := by
  have hχ : Function.Surjective (rationalCharacters.baseChange (baseMap k K) (G := T.toGrp)) :=
    (hT.characterLattice_baseChange_bijective (baseMap k K) T).surjective
  rw [mem_characterCongruence, mem_characterCongruence]
  have htest (χ : rationalCharacters T.toGrp) :
      rationalCharacterEval (rationalCharacters.baseChange (baseMap k K) χ)
          (rationalExtend k K T.toGrp x) ∈ addValuationUnitFiltration w s ↔
        rationalCharacterEval χ x ∈ addValuationUnitFiltration v r := by
    rw [rationalCharacterEval_extend, mem_addValuationUnitFiltration_of_pos _ hs,
      mem_addValuationUnitFiltration_of_pos _ hr]
    change ((s : ℝ) : WithTop ℝ) ≤
      w (algebraMap k K (rationalCharacterEval χ x : k) - 1) ↔ _
    rw [← map_one (algebraMap k K), ← map_sub]
    exact hval _
  exact ⟨fun h χ => (htest χ).mp (h _), fun h χ => by
    obtain ⟨χ₀, rfl⟩ := hχ χ
    exact (htest χ₀).mpr (h χ₀)⟩

/-- In a commutative square of field maps `k → k' → Ω'` and `k → Ω → Ω'`, where
`Ω` splits the torus and the two additive valuations match the depths `r` and
`s` along `Ω → Ω'`, the extended `s`-congruence over `k'` pulls back to the
extended `r`-congruence over `k`. -/
theorem comap_extendedCharacterCongruence_of_splitSquare
    {k k' Ω Ω' : Type u} [Field k] [Field k'] [Field Ω] [Field Ω']
    [Algebra k k'] [Algebra k Ω] [Algebra k' Ω'] (φ : Ω →+* Ω')
    (hφ : ∀ a : k, φ (algebraMap k Ω a) = algebraMap k' Ω' (algebraMap k k' a))
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (hT : IsSplitTorus (baseChanged k Ω T.toGrp))
    (v : AddValuation Ω (WithTop ℝ)) (w : AddValuation Ω' (WithTop ℝ))
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (hval : ∀ a : Ω, ((s : ℝ) : WithTop ℝ) ≤ w (φ a) ↔ ((r : ℝ) : WithTop ℝ) ≤ v a) :
    (extendedCharacterCongruence k' Ω' w (baseChanged k k' T.toGrp) s).comap
        (rationalExtend k k' T.toGrp) = extendedCharacterCongruence k Ω v T.toGrp r := by
  let : Algebra Ω Ω' := φ.toAlgebra
  let : Algebra k Ω' := (φ.comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω Ω' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' Ω' := IsScalarTower.of_algebraMap_eq hφ
  ext t
  change rationalExtend k' Ω' (baseChanged k k' T.toGrp) (rationalExtend k k' T.toGrp t) ∈
      characterCongruence w (baseChanged k' Ω' (baseChanged k k' T.toGrp)) s ↔
    rationalExtend k Ω T.toGrp t ∈ characterCongruence v (baseChanged k Ω T.toGrp) r
  have hbase := mem_characterCongruence_extend_of_split
    ((CommGroupScheme.baseChange (baseMap k Ω)).obj T) hT v w hr hs hval
      (rationalExtend k Ω T.toGrp t)
  constructor
  · intro ht
    apply hbase.mp
    exact rationalExtend_rationalExtend_mem_characterCongruence_of_tower k Ω Ω' T.toGrp s w
      (rationalExtend_mem_characterCongruence_of_tower k k' Ω' T.toGrp s w ht)
  · intro ht
    exact rationalExtend_rationalExtend_mem_characterCongruence_of_tower k k' Ω' T.toGrp s w
      (rationalExtend_mem_characterCongruence_of_tower k Ω Ω' T.toGrp s w (hbase.mpr ht))

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F
local notation "Ω'" => SeparableClosure L

local notation "T'" T => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) T

/-- An induced power factorization extends along the ramified coefficient
map once a finite Galois compositum for its induced torus is chosen. -/
def WeaklyInducedFactorization.baseChange_of_common_splitting
    {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (D : WeaklyInducedFactorization F T)
    {E M : Type u} [Field E] [Field M] [Algebra K E] [Algebra K M]
    [Algebra K' M] [Algebra E M] [IsScalarTower K K' M] [IsScalarTower K E M]
    [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional K' M] [IsGalois K' M]
    (hE : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap K E)).obj D.induced).toGrp) :
    WeaklyInducedFactorization L (T' T) where
  induced := T' D.induced
  isInduced := D.isInduced.baseChange_of_common_splitting (M := M) hE
  inclusion := (CommGroupScheme.baseChange (baseMap K K')).map D.inclusion
  transfer := (CommGroupScheme.baseChange (baseMap K K')).map D.transfer
  degree := D.degree
  coprime := by
    rw [← MaximalUnramified.inertiaFixedFieldMap_residueChar F L j]
    exact D.coprime
  composite := by
    rw [← Functor.map_comp, D.composite]
    exact TorusSurjectionIsogenySection.baseChange_map_zsmul_id _ _ _

/-- The geometric positive-depth torus subgroup is reflected along the
maximal unramified square with its normalized ramification scale. -/
theorem comap_localGeometricCharacterCongruence_mulDepth
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) {r : ℝ≥0} (hr : 0 < r) :
    (localGeometricCharacterCongruence L (T' T) ((e : ℝ≥0) * r)).comap
      (rationalExtend K K' T.toGrp) = localGeometricCharacterCongruence F T r := by
  let v := algebraicExtensionAddValuation F Ω
  let w := algebraicExtensionAddValuation L Ω'
  have hval (a : Ω) : ((((e : ℝ≥0) * r : ℝ≥0) : ℝ) : WithTop ℝ) ≤ w (j a) ↔
      ((r : ℝ) : WithTop ℝ) ≤ v a := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      sepClosure_addValuation_depth_iff F L j he he₀ a (r : ℝ)
  have hφ (a : K) : j (algebraMap K Ω a) = algebraMap K' Ω' (algebraMap K K' a) := by
    rw [hj]
    exact (inertiaFixedFieldMap_coe F L j a).symm
  let E := localTorusSplittingData F T hT
  have hSplit : IsSplitTorus (baseChanged K Ω T.toGrp) :=
    E.splits.baseChange_fieldTower K E.L Ω T.toGrp
  exact comap_extendedCharacterCongruence_of_splitSquare j.toRingHom hφ T hSplit v w hr
    (mul_pos (by exact_mod_cast he₀) hr) hval

/-- The standard positive torus filtration is reflected, with the depth
multiplied by the ramification index, once its connected zero subgroup is
reflected; the zero-depth comparison is a hypothesis. -/
theorem comap_localTorusFiltration_mulDepth
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (hT : IsTorus T.toGrp) (hT' : IsTorus (T' T).toGrp)
    (h₀ : (localTorusFiltration L (T' T) hT' 0).comap (rationalExtend K K' T.toGrp) =
      localTorusFiltration F T hT 0)
    {r : ℝ≥0} (hr : 0 < r) :
    (localTorusFiltration L (T' T) hT' ((e : ℝ≥0) * r)).comap
      (rationalExtend K K' T.toGrp) = localTorusFiltration F T hT r := by
  let E := localTorusSplittingData F T hT
  let E' := localTorusSplittingData L (T' T) hT'
  have hrs : 0 < (e : ℝ≥0) * r := mul_pos (by exact_mod_cast he₀) hr
  have hEq : ∀ t : ℝ≥0, 0 < t →
      localTorusFiltration F T hT t =
        localTorusFiltration F T hT 0 ⊓ localGeometricCharacterCongruence F T t := by
    intro t ht
    rw [localTorusFiltration_eq_of_splitting F E.L T hT E.splits,
      localTorusFiltrationAtSplitting_zero, localTorusFiltrationAtSplitting, ite_eq_right ht.ne']
  have hEq' : localTorusFiltration L (T' T) hT' ((e : ℝ≥0) * r) =
      localTorusFiltration L (T' T) hT' 0 ⊓ localGeometricCharacterCongruence L (T' T) ((e : ℝ≥0) * r) := by
    rw [localTorusFiltration_eq_of_splitting L E'.L (T' T) hT' E'.splits,
      localTorusFiltrationAtSplitting_zero, localTorusFiltrationAtSplitting, ite_eq_right hrs.ne']
  rw [hEq r hr, hEq', Subgroup.comap_inf, h₀,
    comap_localGeometricCharacterCongruence_mulDepth F L j hj he he₀ T hT hr]

end MaximalUnramified

/-- Positive geometric torus depths are reflected along the square of maximal
unramified fields of a finite valued extension `L/F`, with the depth multiplied
by the ramification index `e`. The two separable closures are identified by an
isomorphism `j` over `L`, and the map of maximal unramified fields is the one
induced by `j`. -/
def RamifiedGeometricTorusDepthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    [Algebra (inertiaFixedField F) (inertiaFixedField L)],
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left],
      IsTorus T.toGrp → ∀ {r : ℝ≥0}, 0 < r →
      (localGeometricCharacterCongruence L
          ((CommGroupScheme.baseChange
            (baseMap (inertiaFixedField F) (inertiaFixedField L))).obj T)
          ((e : ℝ≥0) * r)).comap
        (rationalExtend (inertiaFixedField F) (inertiaFixedField L) T.toGrp) =
      localGeometricCharacterCongruence F T r

theorem ramifiedGeometricTorusDepth : RamifiedGeometricTorusDepthStatement.{u} :=
  fun F _ _ _ _ L _ _ _ _ _ j _ hj _ he he₀ T _ hT _ hr =>
    MaximalUnramified.comap_localGeometricCharacterCongruence_mulDepth F L j hj he he₀ T hT hr

end Langlands.Geometry.Building

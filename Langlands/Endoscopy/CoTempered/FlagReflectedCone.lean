import Langlands.Endoscopy.CoTempered.FlagRationalEntry
import Langlands.Endoscopy.CoTempered.FlagReflectedEntries
import Langlands.Endoscopy.CoTempered.FlagWeights

/-! # Reflection of strict convergence directions on the split component -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {b : ℕ+} {k : ℕ}

open TensorProduct SplitTorus
open scoped TensorProduct ComplexConjugate
namespace FlagCone
variable {P' : GroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ G} {l' : M ⟶ P'}
  [IsAffine M.X.left]
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  (hG : IsConnectedReductive G) (hM : l ≫ p = l' ≫ p')
  (δ : Index b k → rationalCharacters M)

local notation "Λ" => Parameters b k
local notation "ρ₀" => reflectedParameters b k
local notation "t₀" => r.isCompatible.splitComponent.1.isSplitSubtorus.1
local notation "T₀" => r.isCompatible.maximalSplit.isSplitSubtorus.1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom]
    [IsAffine M.X.left] in
private theorem factorMono : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
  have : Mono ((CommGroupScheme.groupHom r.data.f).hom.hom.left ≫ r.data.i.hom.hom.left) := by
    change Mono (CommGroupScheme.groupHom r.data.f ≫ r.data.i).hom.hom.left
    rw [r.isCompatible.factor_comp]
    have := r.isCompatible.splitComponent.isCentralSplitTorus.1.mono
    have := r.isCompatible.levi.isClosedSubgroup.mono
    have := r.isCompatible.parabolic.isClosedSubgroup.mono
    change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  exact mono_of_mono _ r.data.i.hom.hom.left

/-- Character form used by the rational intertwining cone of a presentation. -/
def form : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A) :=
  let := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let := factorMono r
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup r.data.i r.isCompatible.maximalSplit)
  weylInducedCharacterForm t₀ T₀ r.data.f r.data.i

/-- The maximal split torus with its inclusion in the ambient group and
its map from the given split component. -/
def ambient : Σ T : CommGroupScheme (Spec (CommRingCat.of F)), (T.toGrp ⟶ G) × (A ⟶ T) :=
  ⟨r.data.T, r.data.i, r.data.f⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom]
    [IsAffine M.X.left] in
theorem form_eq (h : ambient r = ambient r') : form r hG = form r' hG := by
  rcases r with ⟨⟨T,i,nu,J,f⟩,hr⟩
  rcases r' with ⟨⟨T',i',nu',J',f'⟩,hr'⟩
  dsimp only [ambient] at h
  cases h
  rfl

/-- The zero-threshold region evaluated at a mixed twist. -/
def Strict (x : Λ) : Prop :=
  Valuations.onLevi r δ x ∈ parabolicPointUnramifiedIntertwiningRegion r (form r hG)
    r.radicalHom r'.oppositeDecompositionModel.parabolicHom
    r'.oppositeDecompositionModel.unipotentHom 0

/-- The logarithmic absolute value in the dual of the split component. -/
def realPart (x : Λ) : RealTorusSpace.Vstar A :=
  normalizedRealPart t₀ ((Valuations.onLevi r δ x).val.toMonoidHom.comp
    (parabolicSplitComponentPointHom r))

theorem evaluate (x : Λ) (c : ℝ) (y : cocharacterLattice A) :
    RealTorusSpace.pair A (realPart r δ x) (c ⊗ₜ[ℤ] y) = c * ∑ i, (x i).re *
      (latticePairing A (rationalCharacters.equivCharacterLattice A
        (characterRestrict a (δ i))) y : ℝ) := by
  rw [realPart, pair_normalizedRealPart_tmul]
  exact congrArg (c * ·) (normLog_eq_of_rpow
    (by exact_mod_cast LocalField.residueCardinality_gt_one F) _ _
    (Valuations.onLevi_norm r δ x y).symm)

theorem realPart_reflected (x : Λ) : realPart r' δ (ρ₀ x) = -realPart r δ x := by
  apply (RealTorusSpace.characterDualEquiv t₀).injective
  apply AlgebraTensorModule.ext
  intro c y
  change RealTorusSpace.pair A (realPart r' δ (ρ₀ x)) (c ⊗ₜ[ℤ] y) =
    RealTorusSpace.pair A (-realPart r δ x) (c ⊗ₜ[ℤ] y)
  rw [map_neg, LinearMap.neg_apply, evaluate, evaluate]
  have he (i : Index b k) : (ρ₀ x i).re = -(x i).re := by
    change (-conj (x i)).re = _
    simp
  simp only [he, neg_mul, Finset.sum_neg_distrib, mul_neg]

include hM in
theorem strict_iff (x : Λ) : Strict r r' hG δ x ↔
    ∀ α ∈ relativeRoots (a ≫ l ≫ p),
      0 < latticePairing A α r.splitComponentCocharacter →
      latticePairing A α r'.splitComponentCocharacter < 0 →
      0 < form r hG (realPart r δ x) ((1 : ℝ) ⊗ₜ[ℤ] α) :=
  mem_parabolicPointUnramifiedIntertwiningRegion r r' hM
    r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    r'.oppositeDecompositionModel.parabolic_rep
    r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel _ _ _

include hM in
theorem reflected (common : form r hG = form r' hG) {x : Λ} (hx : Strict r r' hG δ x) :
    Strict r' r hG δ (ρ₀ x) := by
  apply (strict_iff r' r hG hM.symm δ _).mpr
  intro α hα hr' hr
  have hs := r.isCompatible.splitComponent.1.isSplitSubtorus
  have hi : IsSplitSubtorus (a ≫ l ≫ p) :=
    ⟨hs.1, hs.2.comp (r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup)⟩
  rw [← hM] at hα
  have hn := neg_mem_relativeRoots_of_isSplitSubtorus hG hi α hα
  have hp := (strict_iff r r' hG hM δ x).mp hx (-α) hn
    (by simpa only [map_neg,LinearMap.neg_apply,neg_pos] using hr)
    (by simpa only [map_neg,LinearMap.neg_apply,neg_lt_zero] using hr')
  rw [realPart_reflected r r' δ,← common,map_neg,LinearMap.neg_apply]
  simpa only [tmul_neg,map_neg] using hp

include hM in
theorem exists_strict (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
    (nz : ∀ i, m i ≠ 0)
    (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
      (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
    (full : ∀ y : cocharacterLattice A, ∃ j : ℤ, j ≠ 0 ∧
      j • y ∈ Submodule.span ℤ (Set.range axis)) : ∃ x, Strict r r' hG δ x := by
  have := r.isCompatible.levi.isConnectedReductive.smooth
  let := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let := factorMono r
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup r.data.i r.isCompatible.maximalSplit)
  have nd : (form r hG).Nondegenerate :=
    weylInducedCharacterForm_nondegenerate t₀ T₀ r.data.f r.data.i
  obtain ⟨χ,hχ⟩ := parabolicPointUnramifiedIntertwiningRegion_nonempty r r' hM
    r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    r'.oppositeDecompositionModel.parabolic_rep
    r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel _ nd 0
  exact ⟨_,Valuations.meets_cone r δ axis m nz powers full r' hM
    r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    r'.oppositeDecompositionModel.parabolic_rep
    r'.leviSubgroup_isGeometricUnipotentRadical_oppositeModel _ _ χ hχ⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagCone

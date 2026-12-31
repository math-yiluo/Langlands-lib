import Langlands.Endoscopy.CoTempered.RationalValuations
import Langlands.Endoscopy.CoTempered.RationalRegion

/-! # Meeting every nonempty intertwining cone in mixed coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.Valuations
open Plancherel

universe u
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) {b : ℕ+} {k : ℕ}
  (δ : Index b k → rationalCharacters M)

local notation "L₀" => parabolicLeviPointSubgroup p l
local notation "ν₀" => parabolicLeviRationalNormCharacters r

variable [Smooth G.X.hom]
  (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
  (nz : ∀ i, m i ≠ 0)
  (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
  (full : ∀ y : cocharacterLattice A, ∃ n : ℤ, n ≠ 0 ∧
    n • y ∈ Submodule.span ℤ (Set.range axis))

open SplitTorus

/-- Real parameters obtained by dividing the uniformizer logarithms by the
nonzero degrees of the block characters on the designated axes. -/
def realCoordinates (χ : unramifiedCharacters ν₀) : Parameters b k :=
  fun i => ((sectionLog (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
    (axis i) / (m i : ℝ) : ℝ) : ℂ)

include powers in
theorem sectionLog_axis (x : Parameters b k) (i : Index b k) :
    sectionLog ((onLevi r δ x).val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
      (axis i) = (x i).re * (m i : ℝ) := by
  have h := onLevi_norm r δ x (axis i)
  simp only [powers] at h
  rw [Finset.sum_eq_single i] at h
  · rw [ite_eq_left rfl] at h
    exact normLog_eq_of_rpow (by exact_mod_cast LocalField.residueCardinality_gt_one F)
      _ _ h.symm
  · intro j _ hji
    rw [ite_eq_right (Ne.symm hji),Int.cast_zero,mul_zero]
  · simp

include nz powers full in
theorem matching_realPart (χ : unramifiedCharacters ν₀) :
    normalizedRealPart r.isCompatible.splitComponent.1.isSplitSubtorus.1
      ((onLevi r δ (realCoordinates r axis m χ)).val.toMonoidHom.comp
        (parabolicSplitComponentPointHom r)) =
    normalizedRealPart r.isCompatible.splitComponent.1.isSplitSubtorus.1
      (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r)) := by
  let x := realCoordinates r axis m χ
  let f := sectionLog ((onLevi r δ x).val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
  let g := sectionLog (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
  have agree (i : Index b k) : f (axis i) = g (axis i) := by
    refine (sectionLog_axis r δ axis m powers x i).trans ?_
    change g (axis i) / (m i : ℝ) * (m i : ℝ) = g (axis i)
    exact div_mul_cancel₀ _ (by exact_mod_cast nz i)
  have hs : Submodule.span ℤ (Set.range axis) ≤
      LinearMap.ker (f.toIntLinearMap - g.toIntLinearMap) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (agree i))
  have eq : f = g := by
    ext y
    obtain ⟨n,hn,hy⟩ := full y
    have h := LinearMap.mem_ker.mp (hs hy)
    change f (n • y) - g (n • y) = 0 at h
    rw [sub_eq_zero,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at h
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0) h
  exact congrArg (fun l => (RealTorusSpace.characterDualEquiv
    r.isCompatible.splitComponent.1.isSplitSubtorus.1).symm (extendLatticeLog l)) eq

variable {P' Q U V : GroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ G} {l' : M ⟶ P'}
  (r' : ParabolicRootPresentation p' l' a) (hM : l ≫ p = l' ≫ p')
  {u₀ : U ⟶ P} (hu : LeviSubgroup.IsGeometricUnipotentRadical u₀)
  {q : Q ⟶ G}
  (hQ : (Dynamic.parabolic
    (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
  {v₀ : V ⟶ Q} (hv : LeviSubgroup.IsGeometricUnipotentRadical v₀)

include nz powers full hM hu hQ hv in
/-- A point in any threshold region yields a mixed twist in the same
region. No choice of a reduced path between the two flags is needed. -/
theorem meets_cone (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A)) (R : ℝ)
    (χ : unramifiedCharacters ν₀)
    (hχ : χ ∈ parabolicPointUnramifiedIntertwiningRegion r B u₀ q v₀ R) :
    onLevi r δ (realCoordinates r axis m χ) ∈
      parabolicPointUnramifiedIntertwiningRegion r B u₀ q v₀ R := by
  have test := mem_parabolicPointUnramifiedIntertwiningRegion r r' hM hu hQ hv B R
  apply (test _).mpr
  rw [matching_realPart r δ axis m nz powers full χ]
  exact (test _).mp hχ

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.Valuations

namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open GenericIntertwining
open Aubert.General Induction Plancherel Plancherel.StandardIntertwining

set_option quotPrecheck false
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

open Mixed
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M} {n : U ⟶ P} {n' : U' ⟶ P'} {q : Q ⟶ G} {z : V ⟶ Q}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  [Mono r.data.i.hom.hom.left]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    (hG : IsConnectedReductive G) (hM : l ≫ p = l' ≫ p')
    (hu : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hu' : LeviSubgroup.IsGeometricUnipotentRadical n')
    (hQ : (Dynamic.parabolic
      (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
    (hv : LeviSubgroup.IsGeometricUnipotentRadical z)
    (d : IsSemidirectDecomposition (pts(p)) (parabolicLeviPointSubgroup p l) (pts(n ≫ p)))
    (c : IsClosed (pts(n ≫ p) : Set (rationalPoints G)))
    (d' : IsSemidirectDecomposition (pts(p')) (parabolicLeviPointSubgroup p l) (pts(n' ≫ p')))
    (c' : IsClosed (pts(n' ≫ p') : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hP : IsClosed (pts(p) : Set (rationalPoints G)))
    (hP' : IsClosed (pts(p') : Set (rationalPoints G)))
    (hPK : ∀ g : rationalPoints G, ∃ x : pts(p), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hP'K : ∀ g : rationalPoints G, ∃ x : pts(p'), ∃ k : K,
      g = (x : rationalPoints G) * (k : rationalPoints G))
    (hr : Continuous d.projection) (hr' : Continuous d'.projection)
    [MeasurableSpace (pts(n' ≫ p'))] [BorelSpace (pts(n' ≫ p'))]
    [MeasurableSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [BorelSpace ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p')))]
    [MeasurableSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    [BorelSpace (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p')))]
    (ρ : Measure (QuotientSpace (U := pts(n ≫ p)) (pts(n' ≫ p'))))
    (mu : Measure (pts(n' ≫ p'))) (muI : Measure ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : QuotientIntegration.IsCompatible ((pts(n ≫ p)).subgroupOf (pts(n' ≫ p'))) mu muI ρ)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
    (admissible : π.IsAdmissible) (length : π.HasFiniteLength)

local notation "B₀" => weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
  r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
local notation "cone" => parabolicPointUnramifiedIntertwiningRegion r B₀ n q z
local notation "ν₀" => parabolicLeviRationalNormCharacters r

include hG hM hu hu' hQ hv admissible length in
/-- Full convergence and rationality on an open set of unramified
characters whose pullback to the mixed parameters is nonempty. -/
theorem mixedRegion {b : ℕ+} {k : ℕ} (δ : Index b k → rationalCharacters M)
    (axis : Index b k → cocharacterLattice A) (m : Index b k → ℤ)
    (nz : ∀ i, m i ≠ 0)
    (powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
      (characterRestrict a (δ d))) (axis i) = if i = d then m i else 0)
    (full : ∀ y : cocharacterLattice A, ∃ j : ℤ, j ≠ 0 ∧
      j • y ∈ Submodule.span ℤ (Set.range axis)) :
    ∃ R : ℝ, (∃ x : Parameters b k, Valuations.onLevi r δ x ∈ cone R) ∧ IsOpen (cone R) ∧
      FullRegion d c d' c' K hK hP hP' hPK hP'K hr hr' ρ mu muI compat
        (isClosed_parabolicLeviPointSubgroup r) π ν₀
          (continuous_parabolicLeviRationalNormCharacters r) (cone R) := by
  obtain ⟨R,⟨χ,hχ⟩,ho,h⟩ := rationalRegion r r' hG hM hu hu' hQ hv d c d' c'
    K hK hP hP' hPK hP'K hr hr' ρ mu muI compat π admissible length
  exact ⟨R,⟨_,Valuations.meets_cone r δ axis m nz powers full r' hM hu hQ hv B₀ R χ hχ⟩,ho,h⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders

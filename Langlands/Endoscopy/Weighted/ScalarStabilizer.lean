import Langlands.Endoscopy.Weighted.ScalarUnits
import Langlands.Endoscopy.Weighted.LocalStabilizerChartProof
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.GroupScheme.IntegralModel.SemilinearPoints
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Stabilizer charts compatible with extension of scalars -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LeviExtension
open GroupScheme GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

local instance pointTopology {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

private theorem points_comp {F : Type u} [Field F] {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) (g : B ⟶ C) (x : rationalPoints A) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) :=
  (Category.assoc x f.hom.hom g.hom.hom).symm

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {G M T : GroupScheme (Spec (CommRingCat.of F))}
  {G' M' : GroupScheme (Spec (CommRingCat.of K))}
  {i : M ⟶ G} {j : M' ⟶ G'} (E : LeviExtension i j)
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffineHom G'.X.hom] [IsAffine G'.X.left]
  [IsAffine T.X.left] [IsAffine (baseChanged F K T).X.left]

/-- Two parametrizations of the ambient stabilizers for which scalar extension
on torus points corresponds to scalar extension followed by conjugation. -/
structure StabilizerCharts (T : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] [IsAffine (baseChanged F K T).X.left]
    (x : RationalLie.Space G) (z : RationalLie.Space G') (r : rationalPoints G') where
  lower : rationalPoints T ≃ₜ* stabilizer (rationalPoints G) x
  upper : rationalPoints (baseChanged F K T) ≃ₜ* stabilizer (rationalPoints G') z
  compatible : ∀ t, r * E.point (lower t).val = (upper (rationalExtend F K T t)).val * r

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine G'.X.left] in
private theorem inside_before_conj (x z : RationalLie.Space G') (n : rationalPoints M')
    (hz : z = rationalPoints.map j n • x)
    (h : stabilizer (rationalPoints G') z ≤ (rationalPoints.map j).range) :
    stabilizer (rationalPoints G') x ≤ (rationalPoints.map (E.levi.hom ≫ j)).range := by
  intro g hg
  let r := rationalPoints.map j n
  have hc : r * g * r⁻¹ ∈ stabilizer (rationalPoints G') z := by
    rw [mem_stabilizer_iff, hz, mul_smul, inv_smul_smul r, mul_smul, mem_stabilizer_iff.mp hg]
  obtain ⟨m, hm⟩ := h hc
  refine ⟨rationalPoints.map E.levi.inv (n⁻¹ * m * n), ?_⟩
  rw [points_comp, rationalPoints.map_iso_inv_hom, map_mul, map_mul, map_inv, hm]
  change r⁻¹ * (r * g * r⁻¹) * r = g
  group

variable [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [LocallyOfFiniteType G'.X.hom]

/-- A closed representative of the Levi centralizer gives compatible charts
provided both ambient stabilizers are contained in the respective Levis. -/
theorem stabilizerCharts (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (a : T ⟶ M) (ha : IsClosedSubgroup a) (y : RationalLie.Space M)
    (hy : (Lie.elementCentralizer M y.toMul).IsRepresentedBy a)
    (z : RationalLie.Space G') (n : rationalPoints M')
    (hz : z = rationalPoints.map j n • E.lie (Lie.targetMapLinear i F y))
    (h : stabilizer (rationalPoints G) (Lie.targetMapLinear i F y) ≤ (rationalPoints.map i).range)
    (h' : stabilizer (rationalPoints G') z ≤ (rationalPoints.map j).range) :
    Nonempty (E.StabilizerCharts T (Lie.targetMapLinear i F y) z (rationalPoints.map j n)) := by
  let b := baseMap F K
  let B := GroupScheme.baseChange b
  let Y := Additive.ofMul (Lie.kernelFieldExtension (K := K) M y.toMul)
  let : IsAffineHom (B.obj M).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom b))
  let : LocallyOfFiniteType (B.obj M).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd M.X.hom b))
  let : IsAffine (B.obj M).X.left := isAffine_of_isAffineHom (B.obj M).X.hom
  let : IsTopologicalGroup (rationalPoints G') := rationalPoint_isTopologicalGroup K G'
  have he : E.lie (Lie.targetMapLinear i F y) = Lie.targetMapLinear (E.levi.hom ≫ j) K Y := by
    have hh : Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMapLinear i F y).toMul) =
        Lie.targetMapLinear (B.map i) K Y :=
      congrArg Additive.ofMul (Lie.kernelFieldExtension_target (K := K) i y.toMul)
    change Lie.targetMapLinear E.ambient.hom K
        (Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMapLinear i F y).toMul)) = _
    rw [hh, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, E.square]
  rw [he] at hz
  have hy' : (Lie.elementCentralizer (B.obj M) Y.toMul).IsRepresentedBy (B.map a) := by
    rw [show Lie.elementCentralizer (B.obj M) Y.toMul =
      (Lie.elementCentralizer M y.toMul).baseChange b from
      Lie.elementCentralizer_fieldBaseChange (E := K) y.toMul]
    exact hy.baseChange b
  obtain ⟨p, hp⟩ := LocalOrbit.ambient_stabilizer i hi y h a ha hy (Iso.refl T)
  obtain ⟨q, hq⟩ := LocalOrbit.ambient_stabilizer (E.levi.hom ≫ j) (IsClosedSubgroup.iso_comp E.levi hj)
    Y (E.inside_before_conj _ z n hz h') (B.map a) (ha.baseChange b) hy' (Iso.refl (B.obj T))
  refine ⟨p, q.trans (stabilizerConj hz), fun t => ?_⟩
  rw [ContinuousMulEquiv.trans_apply, stabilizerConj_apply, inv_mul_cancel_right, hp, hq]
  simp only [Iso.refl_hom, Category.id_comp]
  change _ * rationalPoints.map E.ambient.hom
    (rationalExtend F K G (rationalPoints.map (a ≫ i) t)) = _
  rw [rationalExtend_map, ← points_comp, Functor.map_comp, Category.assoc, E.square]

end Langlands.Endoscopy.Weighted.LeviExtension

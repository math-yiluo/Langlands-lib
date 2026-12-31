import Langlands.Representation.CuspidalInduction.Tilt
/-! The genuine Iwahori product inside a middle intersection. A
tilted positive system supplies the order. Uniqueness in the coarser
open cell then removes both outer factors. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)
variable (blocks_order : BlocksOrdered P)
open Langlands.AlgebraicGeometry.PointTopology
variable {v w d : TranslationSpace P.i}

theorem remove_outer (w : TranslationSpace P.i) {q m a g : rationalPoints G}
    (hq : q ∈ positive P.i (-w)) (hm : m ∈ middle P.i w)
    (ha : a ∈ positive P.i w) (hg : g ∈ middle P.i w)
    (prod : q*m*a = g) : m = g := by
  exact (unique_triple (P := P) w hq hm ha (Subgroup.one_mem _) hg
    (Subgroup.one_mem _) (by simpa using prod)).2.1

include A blocks_order in
theorem inner_order (x : P.Apartment) (r : ℝ≥0) (p : parallel (P := P) v w) :
    let J := middle P.i w ⊓ Z.moyPrasadPlus x r
    OrderedOnto J (positive P.i (-v) ⊓ J) (middle P.i v ⊓ J)
      (positive P.i v ⊓ J) := by
  let K := Z.moyPrasadPlus x r
  obtain ⟨t,tilt⟩ := (tilt_near P v w).exists
  let z := tilt.parallel_both p
  have eq := same_zero z.2 z.1
  have neg := tilt.neg.parts K
  simp only [middle,zero_neg] at neg
  intro J g hg
  obtain ⟨q,hq,l,hl,a,ha,e⟩ := strict_order A x r (w + t • v) g hg.2
  obtain ⟨q₀,hq₀,q₁,hq₁,eqQ⟩ := strict_sector A blocks_order x r _ neg q hq
  obtain ⟨a₀,ha₀,a₁,ha₁,eqA⟩ := swap_factors (strict_sector A blocks_order x r _ (tilt.parts K)) a ha
  have lJ : l ∈ middle P.i v ⊓ J := by
    rw [eq] at hl
    exact ⟨hl.1,middle_mono p hl.1,hl.2⟩
  have mJ : q₁*l*a₀ ∈ J := J.mul_mem (J.mul_mem hq₁.2.2 lJ.2) ha₀.2.2
  have rearranged : q₀*(q₁*l*a₀)*a₁ = g := by
    rw [← e,← eqQ,← eqA]
    group
  exact ⟨q₁,hq₁.2,l,lJ,a₀,ha₀.2,remove_outer (P := P) w hq₀.2.1 mJ.1 ha₁.2.1 hg.1 rearranged⟩

def inner_point (x : P.Apartment) (r : ℝ≥0)
    (p : parallel (P := P) v w) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    AtPoint (middle P.i w ⊓ Z.moyPrasadPlus x r) (middle P.i v ⊓ Z.moyPrasadPlus x r)
      (positive P.i v) (positive P.i (-v)) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have B := atPoint A v (inner_order A blocks_order x r p)
  rw [← inf_assoc,inf_eq_left.mpr (middle_mono p)] at B
  exact B

end CuspidalInduction.RootMotion

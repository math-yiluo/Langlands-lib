import Langlands.Endoscopy.Weighted.DiagramDualSequences
import Langlands.Endoscopy.Weighted.ParameterRoot

/-! # Removing the induced parameter in diagram coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical ValuativeRel Topology
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

instance RootParameter.instIsTopologicalGroup {Ω L : Type} {W : Type*} [Field Ω] [Field L]
    [Group W] [Algebra F L] [Algebra F Ω] {p : W →* Gal(Ω/F)} :
    IsTopologicalGroup (RootParameter p L) :=
  inferInstanceAs (IsTopologicalGroup ((L →ₐ[F] Ω) → ℂˣ))

private theorem pairs_topology {Ω L : Type} {W : Type*} [Field Ω] [NormedField L]
    [Group W] [Algebra F L] [Algebra F Ω] (τ : Gal(L/F)) (p : W →* Gal(Ω/F)) :
    IsTopologicalGroup (RootParameter.pairs τ p) := inferInstance

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)
  {Ω : Type} [Field Ω] [Algebra F Ω] {U V : Type*} [CommGroup U] [CommGroup V]
  {W : Type*} [Group W] (p : W →* Gal(Ω/F))
  {U' V' : Type*} [CommGroup U'] [CommGroup V'] [TopologicalSpace U']
  (Y : TorusComplex W U' V')

abbrev DualRoots := ∀ i : q.support, RootParameter.DualRoot (q.reversal i) p Y

variable {p Y} {X : TorusComplex Gal(Ω/F) U V}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  [TopologicalSpace W]
  {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ)
  (u : q.DualRoots p Y)

/-- The positive cocharacter product over the contributing orbits. -/
def rootProduct : q.Parameters p →* U' where
  toFun f := ∏ i : q.support, (u i).product (q.gauges b i) (f i)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

def dualCoordinates : (parameterNorms p (q.gauges b)).Coordinates
    (parameterQuotients p (q.gauges b)) Y where
  coroot := (q.rootProduct b u).comp (parameterNorms p (q.gauges b)).inc
  root := q.pullDual b n
  coroot_eq w t := by
    change (∏ i : q.support, (u i).product (q.gauges b i) (w • t i).val) =
      Y.act₀ w (∏ i : q.support, (u i).product (q.gauges b i) (t i).val)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (u i).product_smul (q.symm_of_support i).involutive (q.gauges b i) w (t i)
  root_eq := q.pullDual_eq b n
  killed t := by
    change Y.d (∏ i : q.support, (u i).product (q.gauges b i) (t i).val) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => (u i).product_killed (q.gauges b i) (t i).val
  kills := q.pullDual_kills b n
  regular f := Y.regular (fun w => (f w).1) ∧ Continuous (fun w => (f w).2)
  reg _ h := ⟨h, continuous_const⟩

theorem fromMiddle (x : q.Parameters p) :
    (q.dualCoordinates b n u).fromMiddle x =
      (q.rootProduct b u x, (parameterNorms p (q.gauges b)).proj x) := by
  refine Prod.ext ?_ rfl
  change (∏ i : q.support, (u i).product (q.gauges b i)
    ((parameterNorms p (q.gauges b)).retract x i).val) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (u i).product_congr (q.gauges b i) (parameter_retract p (q.gauges b) x i)

theorem dual_left (w : W) (a : q.PairParameters p) :
    (q.dualCoordinates b n u).enlarge.left w a = ∏ i : q.support, ∏ j : R.rootField i.val →ₐ[F] Ω,
      if j ∈ (q.gauges b i).pos ∧ RootParameter.back p w j ∉ (q.gauges b i).pos then
        (u i).eval j (RootParameter.axis (a i).val (RootParameter.back p w j)) else 1 := by
  change (∏ i : q.support, (u i).product (q.gauges b i)
    ((parameterNorms p (q.gauges b)).defect w a i).val) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold parameterNorms
  rw [TorusSequence.pi_defect]
  exact (u i).product_defect (q.symm_of_support i).involutive (q.gauges b i) w (a i)

/-- Cochain after dividing out the positive root product, with the
remaining sign in the extra coordinates. -/
def reducedParameter (x : W → q.Parameters p) : (W → U' × q.PairParameters p) × (V' × q.PairParameters p) :=
  (fun w => (z.1 w / q.rootProduct b u (x w), (q.dualCoordinates b n u).enlarge.right w z.2), z.2, 1)

theorem remove_eq [IsTopologicalGroup W] (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))
    (d : q.WeilLift p (q.gauges b)) :
    (q.dualCoordinates b n u).enlarge.remove z ((q.dualCoordinates b n u).fromMiddle ∘ d.parameter) =
      q.reducedParameter b n u d.parameter := by
  refine Prod.ext (funext fun w => ?_) rfl
  change (z.1 w, (1 : q.PairParameters p)) / (q.dualCoordinates b n u).fromMiddle (d.parameter w) = _
  rw [q.fromMiddle]
  refine Prod.ext rfl ?_
  exact (one_div _).trans (q.parameter_defect b n hz hn d w)

variable [IsTopologicalGroup U'] (hY : ∀ f, Y.regular f ↔ Continuous f)

theorem continuous_rootProduct : Continuous (q.rootProduct b u) := by
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((u i).continuous_product (q.gauges b i)).comp (continuous_apply i)

include hY in
theorem regular_fromMiddle (f : W → q.Parameters p) (hf : Continuous f) :
    (q.dualCoordinates b n u).regular ((q.dualCoordinates b n u).fromMiddle ∘ f) := by
  have he : (q.dualCoordinates b n u).fromMiddle ∘ f = fun w =>
      (q.rootProduct b u (f w), (parameterNorms p (q.gauges b)).proj (f w)) :=
    funext fun w => q.fromMiddle b n u (f w)
  rw [he]
  refine ⟨(hY _).mpr ((q.continuous_rootProduct b u).comp hf), continuous_pi fun i => ?_⟩
  exact (RootParameter.continuous_pairNorm (p := p) (τ := q.reversal i)
    (q.symm_of_support i).involutive).comp ((continuous_apply i).comp hf)

include hY in
theorem regular_remove (hz : Y.IsCycle z) {f : W → q.Parameters p} (hf : Continuous f) :
    (q.dualCoordinates b n u).regular
      ((q.dualCoordinates b n u).enlarge.remove z ((q.dualCoordinates b n u).fromMiddle ∘ f)).1 := by
  have he := q.regular_fromMiddle b n u hY f hf
  refine ⟨(hY _).mpr (((hY _).mp hz.1).div' ((hY _).mp he.1)), continuous_pi fun i => ?_⟩
  let _ := pairs_topology (q.reversal i) p
  exact (show Continuous (fun _ : W => (1 : RootParameter.pairs (q.reversal i) p)) from continuous_const).div'
    ((continuous_apply i).comp he.2)

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

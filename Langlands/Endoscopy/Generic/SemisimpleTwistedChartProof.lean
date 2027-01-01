import Langlands.Endoscopy.Generic.TransverseProducts

/-! # Compact transverse charts at twisted semisimple points -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry Filter LieAlgebra Metric Set
open scoped _root_.CategoryTheory.MonObj _root_.Topology
namespace Langlands.Endoscopy.Generic
open GroupScheme Weighted Weighted.RationalLie LieKernel LieKernel.CartanExponentialProof
open Langlands.Algebra SimultaneousTransfer Transverse
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  SimultaneousTransfer.PointInstances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 4500000

private theorem normTopology (F V : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V] :
    IsTopologicalAddGroup V ∧ ContinuousSMul F V ∧ IsModuleTopology F V :=
  ⟨inferInstance,inferInstance,isModuleTopologyOfFiniteDimensional⟩

/-- The moving directions and the twisted fixed Lie algebra give compatible
orbital and reference charts, with compact open boxes and volume transport. -/
theorem semisimpleTwistedChart : SemisimpleTwistedChartStatement := by
  intro F _ _ _ _ _ G _ _ _ hG α _ s hs dg _ O hO
  obtain ⟨b,hb,ht⟩ := turn α s hs
  let T := lieKernelLieEquivOfIso b F
  let X := LinearMap.range (T.toLinearMap - 1)
  let Y := lieEquivFixedSubalgebra T
  have : HasCentralRadical F (Space G) := Lie.hasCentralRadical_of_isConnectedReductive G hG
  have hc : IsCompl X Y.toSubmodule := splitting T ht
  obtain ⟨B,hB,hn,hl,hinv,hort,hX,hY⟩ := pairing T hc
  have hconj (k : rationalPoints G) := hinv (conjugation G k) (centerPointwise hG k)
  obtain ⟨A,hA⟩ := movingInverse T hc
  let i : (X × Y) ≃ₗ[F] Space G := Submodule.prodEquivOfIsCompl X Y.toSubmodule hc
  let j : (X × Y) ≃ₗ[F] Space G := (A.symm.prodCongr (LinearEquiv.refl F Y)).trans i
  have ix (x : X) : i (x,0) = x := add_zero _
  have iy (y : Y) : i (0,y) = y := zero_add _
  have jx (x : X) : j (x,0) = (A.symm x : Space G) := ix _
  have jy (y : Y) : j (0,y) = y := by
    change i (A.symm 0,y) = _
    rw [map_zero,iy]
  have hax (x : X) : j (A x,0) = i (x,0) := by rw [jx,A.symm_apply_apply,ix]
  have htx (x : X) : j (A x - x,0) = T (i (x,0)) := by
    rw [jx,map_sub,A.symm_apply_apply,ix]
    change (x : Space G) - (A.symm x : Space G) = T x
    have h := hA (A.symm x)
    rw [A.apply_symm_apply] at h
    rw [← h,sub_sub_cancel]
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let := coordNorm F X
  let := coordSpace F X
  have := coordUltra F X
  have := FiniteDimensional.proper F X
  let : TopologicalSpace X := (coordNorm F X).toMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨htX,hcX,hmX⟩ := normTopology F X
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := coordNorm F Y
  let := coordSpace F Y
  have := coordUltra F Y
  have := FiniteDimensional.proper F Y
  let : TopologicalSpace Y := (coordNorm F Y).toMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨htY,hcY,hmY⟩ := normTopology F Y
  let := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : IsModuleTopology F (X × Y) := (normTopology F (X × Y)).2.2
  obtain ⟨d,e,q,r,hd,hd',he',hq,hr,hm,hf⟩ := products b s i j A.toLinearMap.toContinuousLinearMap
    hax htx (fun y => (jy y).trans (iy y).symm)
  have haxes (k : rationalPoints G) (hk : rationalPoints.map b.hom k = k) :
      ∃ (a : X ≃ₗ[F] X) (g : Y ≃ₗ⁅F⁆ Y),
        Compatible (rationalPoints.map b.hom) d k a g.toLinearEquiv ∧
        (LinearEquiv.det a) ^ 2 = 1 ∧ (∀ x : X, (a x : Space G) = conjugation G k x) ∧
        ∀ y : Y, (g y : Space G) = conjugation G k y := by
    obtain ⟨a,g,ha,hg⟩ := onAxes T (conjugation G k) (commutes b k hk)
    refine ⟨a,g,compatible i b hd' k hk a g.toLinearEquiv ?_ ?_,?_,ha,hg⟩
    · intro x
      rw [ix,ix,ha]
    · intro y
      rw [iy,iy]
      exact hg y
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val,LinearEquiv.coe_det,Units.val_one]
      apply RadicalUnimodular.det_sq_one (B.restrict X) hX
      intro x x'
      change B (a x : Space G) (a x' : Space G) = B x x'
      rw [ha,ha,hconj]
  have hsmall := smallAxes b i d hd hd' (fun y => by
    rw [iy]; exact (mem_lieEquivFixedSubalgebra_iff T y).mp y.property)
  have hact : ∀ᶠ v in 𝓝 (0 : Y), ∃ (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y),
      Compatible (rationalPoints.map b.hom) d (d (0,v)) a g ∧
        (∀ x, ‖a x‖ ≤ ‖x‖) ∧ ∀ y, ‖g y‖ ≤ ‖y‖ := by
    filter_upwards [hsmall] with v hv
    obtain ⟨a,g,ha,-,ha',hg'⟩ := haxes _ hv.2.1
    refine ⟨a,g.toLinearEquiv,ha,fun x => hv.2.2.1 x (a x) ?_,fun y => hv.2.2.2 y (g y) ?_⟩
    · rw [ix,ix,ha']
    · rw [iy,iy,hg']
  obtain ⟨dx,dy,U,V,P,hqU,hPO,hbox,hP,htransport⟩ := boxes hb hd hq hr hf hact dg O hO
  have hV : V ∈ 𝓝 (0 : Y) := hbox.2.2.2.2.1.mem_nhds hbox.2.2.2.2.2.1
  let := action j
  obtain ⟨Z,tZ,hZ,χ,hχ,hχ',hnull⟩ := parameters j
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,action j,action_comm j,action_cont j,
    Z,tZ,hZ,χ,LinearMap.BilinForm.congr j.symm B,B.restrict Y.toSubmodule,dx,dy,q,e,U,V,P,
    fixedRadical T hc,⟨fun x y => hB.eq x y⟩,hY,fun x y z => hl x y z,
    ⟨fun x y => hB.eq (j x) (j y)⟩,hn.congr j.symm,?_,?_,hχ,hχ',?_,hm,?_,hqU,hPO,hbox,?_,?_⟩
  · intro z y
    change B (j z) (j (0,y)) = B z.2 y
    rw [jy]
    change B ((A.symm z.1 : Space G) + z.2) y = _
    rw [map_add,LinearMap.add_apply,hort _ (A.symm z.1).property _ y.property,zero_add]
  · intro k z w
    change B (j (k • z)) (j (k • w)) = B (j z) (j w)
    rw [action_map,action_map,hconj]
  · intro y hy
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    have hy' : (y : Space G) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have h := hnull (0,y) hy
    rw [jy] at h
    obtain ⟨u,v,htr⟩ := LieTrace.nullTriple G hG y hy' h
    exact Or.inr (fixedTriple T hc y hy0 h.nilpotent htr)
  · intro k z hz hz'
    have h := he' _ hz'
    rw [action_map] at h
    exact lieExponential_unique h (conjugateExp G k (he' _ hz))
  · obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨ball 0 ε,ball_mem_nhds _ hε,?_⟩
    filter_upwards [hsmall,hV] with x hx hxV
    obtain ⟨a,g,ha,hdet,-,hg⟩ := haxes _ hx.2.1
    refine ⟨⟨_,hP x hxV⟩,g,subseries Y x _ ?_ g hg,htransport _ _ _ ha hdet _ hεV ?_⟩
    · exact (iy x) ▸ hx.1
    · intro y hy
      apply hεV
      have hle := hx.2.2.2 y (g y) (by rw [iy,iy,hg])
      rw [mem_ball,dist_zero_right] at hy ⊢
      exact hle.trans_lt hy
  · intro h z w htr t
    obtain ⟨k,hk,hw⟩ := dilation b htr t
    obtain ⟨a,g,ha,hdet,-,hg⟩ := haxes k hk
    have hg' : Continuous g := IsModuleTopology.continuous_of_linearMap g.toLinearMap
    refine ⟨MulAut.conj s k,g,?_,V ∩ g ⁻¹' V,inter_mem hV ?_,
      htransport k _ _ ha hdet _ inter_subset_left (fun _ hy => hy.2)⟩
    · intro y m hy
      exact Subtype.ext ((hg y).trans (hw y m hy))
    · exact (hg'.tendsto' _ _ (map_zero g)) hV

end Langlands.Endoscopy.Generic

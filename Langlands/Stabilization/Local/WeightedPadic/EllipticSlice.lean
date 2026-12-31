import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # Twisted regular slices with a small conjugating element -/
noncomputable section
open CategoryTheory hiding eval
open AlgebraicGeometry Filter Topology Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.TangentSmoothness Langlands.AlgebraicGeometry.Picard
open scoped PointInstances
universe u
namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private chart eval origin split near_image from Langlands.Endoscopy.SimultaneousTransfer.RegularSlice

variable {F : Type u} [Field F] [CharZero F] {J : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J}

private theorem tangent_outer [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : FiniteGeometricOuterOrder φ)
    {p : rationalPoints J} (m : RegularModel φ p) :
    IsTangentSurjectiveAt (J.X ⊗ m.Z.X).hom J.X.hom (chart (adjointAt φ p).hom m.i).left
      (lift (1 : rationalPoints J) (1 : rationalPoints m.Z)).left := by
  intro t ht
  rw [show _ ≫ (chart (adjointAt φ p).hom m.i).left = _ from
    congrArg CommaMorphism.left (origin (adjointAt φ p).hom m.i)] at ht
  let v := (Lie.kernelTangentEquiv J).symm ⟨t, ht⟩
  obtain ⟨x, y, hy, hxy⟩ := split (adjointDifferential φ p)
    (m.semisimple.ker_displacement hJ hφ) (Additive.ofMul v)
  have hym : y ∈ LinearMap.range (Lie.targetMapLinear m.i F) := by
    rw [← SubgroupFunctor.lie_eq_range _ _ _ m.represents, SubgroupFunctor.mem_lie,
      mem_endomorphismFixedSubgroup]
    exact congrArg (fun z => z.toMul.val) (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)).symm
  obtain ⟨w, rfl⟩ := hym
  let a : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) (DualNumber F))) :=
    Over.homMk (dualNumberAugmentation F) dualNumberAugmentation_comp_dualNumberProjection
  let z := lift x.toMul.val w.toMul.val
  have hz : a ≫ z = lift (1 : rationalPoints J) (1 : rationalPoints m.Z) := by
    rw [comp_lift]
    congr 1
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv J x.toMul).property.2
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv m.Z w.toMul).property.2
  have he : z ≫ chart (adjointAt φ p).hom m.i = v.val := by
    rw [eval, lift_fst, lift_snd_assoc, lift_fst_assoc]
    exact congrArg (fun z => z.toMul.val) hxy
  exact ⟨z.left, ⟨Over.w z, congrArg CommaMorphism.left hz⟩, congrArg CommaMorphism.left he⟩

private theorem move_back {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B : Langlands.Endoscopy.TwistedSpace G G) (hB : B.IsTopological)
    {p : G} {U : Set G} (hU : U ∈ 𝓝 p) :
    ∃ D ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 p, ∀ g ∈ D, ∀ q, B.conj g q ∈ W → q ∈ U := by
  have hcont : Continuous (fun t : G × G => B.conj t.1⁻¹ t.2) :=
    (TwistedSpace.continuous_conj B hB).comp (continuous_fst.inv.prodMk continuous_snd)
  have hone (a : G) : B.conj 1 a = a := (B.centralizer a).one_mem
  have hpre : {t : G × G | B.conj t.1⁻¹ t.2 ∈ U} ∈ 𝓝 (1, p) :=
    (hcont.continuousAt (x := (1, p))).preimage_mem_nhds (by simpa only [inv_one, hone] using hU)
  obtain ⟨D, hD, W, hW, hsub⟩ := mem_nhds_prod_iff.mp hpre
  refine ⟨D, hD, W, hW, ?_⟩
  intro g hg q hq
  have hu : B.conj g⁻¹ (B.conj g q) ∈ U :=
    hsub (show (g, B.conj g q) ∈ D ×ˢ W from ⟨hg, hq⟩)
  rwa [← Langlands.Endoscopy.TwistedSpace.conj_mul, mul_inv_cancel, hone] at hu

/-- Nearby points can be put in a prescribed slice neighborhood by a conjugator
in an arbitrarily small neighborhood of one. -/
theorem near_with_conjugator [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : FiniteGeometricOuterOrder φ) (p : Regular φ)
    {U : Set (rationalPoints J)} (hU : U ∈ 𝓝 p.val)
    {V : Set (rationalPoints J)} (hV : V ∈ 𝓝 (1 : rationalPoints J)) :
    ∀ᶠ y in 𝓝 p.val, ∃ q ∈ U, q * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val ∧
      ∃ g ∈ V, (rationalTwist φ).conj g q = y := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  obtain ⟨m⟩ := p.property
  let f := chart (adjointAt φ p.val).hom m.i
  let g := snd J.X m.Z.X ≫ m.i.hom.hom
  let x := lift (1 : rationalPoints J) (1 : rationalPoints m.Z)
  have : Smooth (J.X ⊗ m.Z.X).hom := smooth_tensor _ _ hJ.smooth m.smooth
  have ho : x ≫ f = 1 := origin _ _
  obtain ⟨D, hD, W, hW, hsub⟩ := move_back _ (rationalTwist_isTopological φ) hU
  have hfst : x ≫ fst J.X m.Z.X = 1 := lift_fst _ _
  have h := near_image f (fst J.X m.Z.X) x (tangent_outer hJ hφ m) (V ∩ D)
    (by rw [hfst]; exact inter_mem hV hD)
  rw [ho] at h
  have ht : Tendsto (fun y => y * p.val⁻¹) (𝓝 p.val) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun y : rationalPoints J => y * p.val⁻¹) from
        continuous_id.mul continuous_const).tendsto p.val
  filter_upwards [ht.eventually h, hW] with y hy hyW
  obtain ⟨z, hz, he⟩ := hy
  have hconj : (rationalTwist φ).conj (z ≫ fst J.X m.Z.X) ((z ≫ g) * p.val) = y := by
    apply mul_right_cancel (b := p.val⁻¹)
    change ((z ≫ fst _ _)⁻¹ * ((z ≫ g) * p.val) * ((z ≫ fst _ _) ≫ φ.hom.hom.hom)) * p.val⁻¹ = _
    rw [← he, eval, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc z (fst _ _) _,
      ← Category.assoc (z ≫ fst _ _) _ _, comp_innerIso_hom, constantPoint_self]
    simp only [g, mul_assoc]
  refine ⟨(z ≫ g) * p.val, ?_, ?_, z ≫ fst J.X m.Z.X, hz.1, hconj⟩
  · exact hsub _ hz.2 _ (hconj.symm ▸ hyW)
  · rw [mul_inv_cancel_right, ← (schemeCentralizer J φ p.val m.Z m.i m.represents).1]
    exact ⟨z ≫ snd J.X m.Z.X, Category.assoc z (snd J.X m.Z.X) m.i.hom.hom⟩

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer

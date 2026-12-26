import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.Endoscopy.LieKernel.RegularNull

/-! # Almost every point of a regular centralizer is regular with the same torus -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.RegularCartan

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false

section Bracket

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local instance baseChangeAffine' :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance baseChangeFiniteType' :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

omit [LocallyOfFiniteType G.X.hom] in
variable (K) in
/-- Every root of the pinned torus has a nonzero root vector. -/
theorem exists_rootVector [IsSepClosure F K] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (i : (pinning K hG t ht).toSplitPinning.rootIndex) :
    ∃ w ∈ weightSpace (pinning K hG t ht).toSplitPinning.inclusion
      ((pinning K hG t ht).toSplitPinning.rootDatum.root i), w ≠ 0 := by
  let p := (pinning K hG t ht).toSplitPinning
  have : IsAffineHom p.torus.toGrp.X.hom := p.isMaximalTorus.2.1.isAffineHom
  have hα : p.rootDatum.root i ∈ roots p.inclusion := by
    have h := (pinning K hG t ht).isRootDatum.2.1
    change Set.range p.rootDatum.root = roots p.inclusion at h
    rw [← h]
    exact ⟨i, rfl⟩
  exact Submodule.exists_mem_ne_zero_of_ne_bot hα.2

set_option maxRecDepth 20000 in
variable (K) in
/-- The scalar extension of the image of a torus tangent vector acts on a root vector by the
value of the root. -/
theorem scalarExtension_bracket [IsSepClosure F K] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (v : lieKernel S.toGrp F) {i : (pinning K hG t ht).toSplitPinning.rootIndex}
    {w : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K)}
    (hw : w ∈ weightSpace (pinning K hG t ht).toSplitPinning.inclusion
      ((pinning K hG t ht).toSplitPinning.rootDatum.root i)) :
    ⁅Lie.schemeScalarExtension (K := K) G
        (1 ⊗ₜ[F] (Additive.ofMul (Lie.targetMap t F v) : Space G)), w⁆ =
      (Lie.characterValue ((pinning K hG t ht).toSplitPinning.rootDatum.root i)
        ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
          (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd • w := by
  let p := (pinning K hG t ht).toSplitPinning
  have : IsAffineHom p.torus.toGrp.X.hom := p.isMaximalTorus.2.1.isAffineHom
  have h := PinnedOrbit.toral_bracket ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
    (lieKernelMap S.toGrp (Algebra.ofId F K) v)) hw
  rw [toralVector_pinning K hG t ht v] at h
  rw [Lie.schemeScalarExtension_one_tmul]
  exact h

end Bracket

section Exceptional

variable {F : Type u} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 20000 in
/-- For a regular point `x` there are finitely many proper subspaces of its Lie centralizer
off whose union every point is regular, with the same rational torus and the same Lie
centralizer as `x`; none of these subspaces contains `x`. -/
theorem exists_bad (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x) :
    ∃ s : Set (Submodule F (Cartan G x)), s.Finite ∧ (∀ W ∈ s, ∀ w ∈ W, (w : Space G) ≠ x) ∧
      ∀ w : Cartan G x, (∀ W ∈ s, w ∉ W) →
        Regular G w.val ∧ torus G w.val = torus G x ∧ Cartan G w.val = Cartan G x := by
  classical
  obtain ⟨-, S, t, ht, hZ⟩ := hx
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  let K := SeparableClosure F
  let p := (pinning K hG t ht).toSplitPinning
  have hrange (w : Space G) :
      w ∈ LinearMap.range (Lie.targetMapLinear t F) ↔ w ∈ Cartan G x := by
    rw [mem_range_iff_lie_eq_zero x t hZ w, Cartan, LinearMap.mem_ker,
      LieModule.toEnd_apply_apply]
  have hxx : x ∈ Cartan G x := by
    rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply, lie_self]
  choose e he he0 using exists_rootVector K hG t ht
  let W : p.rootIndex → Submodule F (Cartan G x) := fun i =>
    { carrier := {w | ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (w : Space G)), e i⁆ = 0}
      add_mem' := by
        intro a b ha hb
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (a : Space G)), e i⁆ = 0 at ha
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (b : Space G)), e i⁆ = 0 at hb
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] ((a : Space G) + b)), e i⁆ = 0
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, add_lie, ha, hb, add_zero]
      zero_mem' := by
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (0 : Space G)), e i⁆ = 0
        rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, zero_lie]
      smul_mem' := by
        intro c a ha
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (a : Space G)), e i⁆ = 0 at ha
        change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (c • (a : Space G))), e i⁆ = 0
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[F] (a : Space G)),
          LinearEquiv.map_smul, smul_lie, ha, smul_zero] }
  obtain ⟨vx, hvx⟩ := (hrange x).2 hxx
  replace hvx : (Additive.ofMul (Lie.targetMap t F vx.toMul) : Space G) = x := hvx
  have hZx : (Lie.elementCentralizer G (Lie.targetMap t F vx.toMul)).IsRepresentedBy t := by
    rw [← hvx] at hZ
    exact hZ
  have hrootx := rootValue_ne_zero K hG t ht vx.toMul hZx
  have hW (i : p.rootIndex) (w : Cartan G x) (hw : w ∈ W i) : (w : Space G) ≠ x := by
    intro heq
    change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (w : Space G)), e i⁆ = 0 at hw
    rw [heq, ← hvx, scalarExtension_bracket K hG t ht vx.toMul (he i)] at hw
    exact he0 i ((smul_eq_zero.mp hw).resolve_left (hrootx i))
  refine ⟨Set.range W, Set.finite_range W, ?_, fun w hcon => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hW i
  obtain ⟨vw, hvw⟩ := (hrange w).2 w.2
  replace hvw : (Additive.ofMul (Lie.targetMap t F vw.toMul) : Space G) = w := hvw
  have hroot : ∀ i, (Lie.characterValue (p.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) vw.toMul)).val : DualNumber K).snd ≠ 0 := by
    intro i h0
    apply hcon (W i) ⟨i, rfl⟩
    change ⁅Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[F] (w : Space G)), e i⁆ = 0
    rw [← hvw, scalarExtension_bracket K hG t ht vw.toMul (he i), h0, zero_smul]
  have hZw := centralizer_eq K hG t ht vw.toMul hroot
  refine ⟨⟨?_, S, t, ht, ?_⟩, ?_, ?_⟩
  · rw [← hvw]
    exact lieDiscriminant_ne_zero K hG t ht vw.toMul hroot
  · rw [← hvw]
    exact hZw
  · rw [torus, torus, stabilizer_eq_elementCentralizer, stabilizer_eq_elementCentralizer]
    have h1 : Lie.elementCentralizer G (w : Space G).toMul = SubgroupFunctor.range t := by
      rw [← hvw]
      exact hZw.2.symm
    rw [h1, ← hZ.2]
  · ext y
    rw [← hrange y]
    have hZw' : (Lie.elementCentralizer G (w : Space G).toMul).IsRepresentedBy t := by
      rw [← hvw]
      exact hZw
    rw [mem_range_iff_lie_eq_zero (w : Space G) t hZw' y, Cartan, LinearMap.mem_ker,
      LieModule.toEnd_apply_apply]

end Exceptional

section Conull

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- For a regular point `x`, almost every point of its Lie centralizer, for any additive Haar
measure, is regular and has the same rational torus. -/
theorem cartan_ae (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x)
    (dV : Measure (Cartan G x)) (hdV : dV.IsAddHaarMeasure) :
    ∀ᵐ v ∂dV, Regular G v.val ∧ torus G v.val = torus G x := by
  obtain ⟨s, hs, hW, hgood⟩ := exists_bad hG x hx
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hxx : x ∈ Cartan G x := by
    rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply, lie_self]
  obtain ⟨c⟩ := RegularNull.nonempty_coordinates (Cartan G x)
  have hnull : dV (⋃ W ∈ s, (W : Set (Cartan G x))) = 0 :=
    (measure_biUnion_null_iff hs.countable).2 fun W hWs =>
      RegularNull.measure_submodule_eq_zero c dV W
        fun h => hW W hWs ⟨x, hxx⟩ (h ▸ Submodule.mem_top) rfl
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hnull
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hcon
  exact hw ⟨(hgood w hcon).1, (hgood w hcon).2.1⟩

end Conull

section TorusAction

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- A point of the Lie centralizer of `x` commutes with `x`. -/
theorem lie_eq_zero_of_mem {x w : Space G} (h : w ∈ Cartan G x) : ⁅x, w⁆ = 0 := by
  rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply] at h
  exact h

omit [LocallyOfFiniteType G.X.hom] in
/-- A point commuting with `x` lies in the Lie centralizer of `x`. -/
theorem mem_of_lie_eq_zero {x w : Space G} (h : ⁅x, w⁆ = 0) : w ∈ Cartan G x := by
  rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply]
  exact h

/-- The rational torus of a regular point fixes every point of its Lie centralizer. -/
theorem smul_cartan {x : Space G} (hx : Regular G x) {s : rationalPoints G}
    (hs : s ∈ torus G x) (v : Cartan G x) : s • v.val = v.val := by
  obtain ⟨-, S, t, ht, hZ⟩ := hx
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  have hv : ⁅x, v.val⁆ = 0 := lie_eq_zero_of_mem v.2
  obtain ⟨u, hu⟩ := (mem_range_iff_lie_eq_zero x t hZ v.val).2 hv
  replace hu : (Additive.ofMul (Lie.targetMap t F u.toMul) : Space G) = v.val := hu
  have hs' : s ∈ (Lie.elementCentralizer G x.toMul).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [← stabilizer_eq_elementCentralizer]
    exact hs
  rw [← hZ.2] at hs'
  have h2 := Lie.range_le_elementCentralizer_target t u.toMul _ hs'
  have h3 : s ∈ MulAction.stabilizer (rationalPoints G) v.val := by
    rw [stabilizer_eq_elementCentralizer, ← hu]
    exact h2
  exact MulAction.mem_stabilizer_iff.mp h3

/-- A regular point of the Lie centralizer of a regular point has the same rational torus. -/
theorem torus_eq_of_regular {x : Space G} (hx : Regular G x) (v : Cartan G x)
    (hv : Regular G v.val) : torus G v.val = torus G x := by
  have hx' : x ∈ Cartan G v.val := by
    apply mem_of_lie_eq_zero
    rw [← lie_skew, lie_eq_zero_of_mem v.2, neg_zero]
  apply le_antisymm
  · intro s hs
    exact MulAction.mem_stabilizer_iff.mpr (smul_cartan hv hs ⟨x, hx'⟩)
  · intro s hs
    exact MulAction.mem_stabilizer_iff.mpr (smul_cartan hx hs v)

end TorusAction

end Langlands.Endoscopy.LieKernel.RegularCartan

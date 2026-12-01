import Langlands.Global.AdelicL2CuspidalJointAdmissibilityStatement
import Langlands.Global.AdelicL2FiniteVectorRealizationProof
import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessProof
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-! # Proof of joint admissibility of irreducible cuspidal subspaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold ContDiff InnerProductSpace TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Archimedean
open Langlands.Geometry.Manifold AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

attribute [local instance 100] LieRing.ofAssociativeRing

section Transport

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace A M] [LieGroup 𝓘(ℝ, A) ∞ M]
  [LieGroup 𝓘(ℝ, A) (minSmoothness ℝ 3) M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  (π : M →* (E →L[ℂ] E)) (π' : M →* (E' →L[ℂ] E'))
  (T : E →L[ℂ] E') (hT : ∀ g v, T (π g v) = π' g (T v))

/-- A bounded intertwiner transports the enveloping action on smooth vectors. -/
private theorem envelopingAction_map (hcalc : smoothVectorFieldCommutator 𝓘(ℝ, A) M)
    (y : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, A) M))
    (v : Langlands.Archimedean.smoothVectors 𝓘(ℝ, A) π) :
    T (SmoothVectorEnveloping.envelopingAction π hcalc y v) =
      SmoothVectorEnveloping.envelopingAction π' hcalc y
        (SmoothIntertwiner.map 𝓘(ℝ, A) π π' T hT v) := by
  induction y using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap r =>
    rw [SmoothVectorEnveloping.envelopingAction_algebraMap,
      SmoothVectorEnveloping.envelopingAction_algebraMap]
    simp
  | «ι» Z =>
    revert v
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro v
      rw [SmoothVectorEnveloping.envelopingAction_ι_tmul,
        SmoothVectorEnveloping.envelopingAction_ι_tmul, map_smul]
      exact congrArg (c • ·)
        (SmoothIntertwiner.lieDerivative_map 𝓘(ℝ, A) π π' T hT X v.property).symm
    | add Z₁ Z₂ h₁ h₂ =>
      intro v
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      rw [h₁, h₂]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, show SmoothIntertwiner.map 𝓘(ℝ, A) π π' T hT
        (SmoothVectorEnveloping.envelopingAction π hcalc b v) =
      SmoothVectorEnveloping.envelopingAction π' hcalc b
        (SmoothIntertwiner.map 𝓘(ℝ, A) π π' T hT v) from Subtype.ext (hb v)]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    rw [ha, hb]

end Transport

/-- The automorphic realization of the coordinates has a fixed level, a fixed central
ideal and compact profiles in the span of the matrix coefficients of `τ`. -/
theorem adelicL2CuspidalJointAdmissibility : AdelicL2CuspidalJointAdmissibilityStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let M := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  intro R Kinf V hV hVc L hLo m τ
  let A := AdelicGroupPoints F G
  let B := FiniteAdelicGroupPoints F G
  let dq := canonicalMeasure F G
  let H := Lp ℂ 2 dq
  let σ := R.comp (ofInfinite F G).toMonoidHom
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let W := V ⊓ canonicalL2FiniteSubmodule hG K
  let Mem (x : Fin m → H) : Prop :=
    (∀ i, x i ∈ V) ∧ (∀ l ∈ L, ∀ i, R (ofFinite F G l) (x i) = x i) ∧
      ∀ (k : Kinf) (i : Fin m), R (ofInfinite F G k.val) (x i) = ∑ j, τ k j i • x j
  let S : Submodule ℂ (Fin m → H) :=
    { carrier := {x | Mem x}
      zero_mem' := ⟨fun _ => V.zero_mem, fun _ _ _ => map_zero _, fun k i => by simp⟩
      add_mem' := fun {x y} hx hy => ⟨fun i => V.add_mem (hx.1 i) (hy.1 i),
        fun l hl i => by
          change R (ofFinite F G l) (x i + y i) = x i + y i
          rw [map_add, hx.2.1 l hl i, hy.2.1 l hl i],
        fun k i => by
          change R (ofInfinite F G k.val) (x i + y i) = ∑ j, τ k j i • (x j + y j)
          rw [map_add, hx.2.2 k i, hy.2.2 k i, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => (smul_add _ _ _).symm⟩
      smul_mem' := fun c x hx => ⟨fun i => V.smul_mem c (hx.1 i),
        fun l hl i => by
          change R (ofFinite F G l) (c • x i) = c • x i
          rw [map_smul, hx.2.1 l hl i],
        fun k i => by
          change R (ofInfinite F G k.val) (c • x i) = ∑ j, τ k j i • c • x j
          rw [map_smul, hx.2.2 k i, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _⟩ }
  refine ⟨S, ?_, fun x => Iff.rfl⟩
  have hFin (x : Fin m → H) (hx : Mem x) (i : Fin m) : x i ∈ W := by
    refine ⟨hx.1 i, (mem_canonicalL2FiniteSubmodule hG K _).mpr
      ⟨?_, L, hLo, fun l hl => hx.2.1 l hl i⟩⟩
    have hle : Submodule.span ℂ (Set.range fun k : Kinf =>
        canonicalL2RightAction F G centralSplitTorusCharacter hG
          (ofInfinite F G (k : M)) (x i)) ≤ Submodule.span ℂ (Set.range x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change R (ofInfinite F G k.val) (x i) ∈ _
      rw [hx.2.2 k i]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
    exact Submodule.finiteDimensional_of_le hle
  by_cases hbot : S = ⊥
  · rw [hbot]
    infer_instance
  obtain ⟨x₀, hx₀, hx₀ne⟩ := (Submodule.ne_bot_iff S).mp hbot
  obtain ⟨i₀, hi₀⟩ : ∃ i, x₀ i ≠ 0 := by
    by_contra h
    exact hx₀ne (funext fun i => not_not.mp (not_exists.mp h i))
  obtain ⟨j, -, hjrep, hjK, hjB, hjD⟩ :=
    adelicL2FiniteVectorRealization F G hG K hK rho hrho hsmooth V hV
  have hV' : Langlands.Analysis.IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R) V := hV
  letI : CompleteSpace V := hV.1.completeSpace_coe
  let π := invariantSubmoduleRepresentation R V (fun g v => hV'.2.2.1 g v v.property)
  have hirr : IsTopologicallyIrreducible π := irreducible_invariantSubmodule R V hV'
  have hnπ (g : A) (v : V) : ‖π g v‖ = ‖v‖ := by
    change ‖canonicalL2RightAction F G centralSplitTorusCharacter hG g v.val‖ = ‖v.val‖
    exact norm_canonicalL2RightAction hG g v.val
  have huπ (g : A) (u v : V) : ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ :=
    (show V →ₗᵢ[ℂ] V from ⟨(π g).toLinearMap, hnπ g⟩).inner_map_map _ _
  let σV := π.comp (ofInfinite F G).toMonoidHom
  have hsm (w : W) : Langlands.Archimedean.IsSmoothVector I σ w.val := by
    obtain ⟨w', hw', -⟩ := hjD 1 w
    rw [← hw']
    exact w'.property
  have hsmV (w : W) : Langlands.Archimedean.IsSmoothVector I σV (⟨w.val, w.property.1⟩ : V) :=
    isSmoothVector_invariantSubmodule σ V (fun g v => hV'.2.2.1 _ v v.property)
      ⟨w.val, w.property.1⟩ (hsm w)
  let PS := ProductSmoothVectors.smoothSubspace (smoothModel F d)
    (ofInfinite F G).toMonoidHom (ofFinite F G).toMonoidHom π
  have hPS (w : W) : (⟨w.val, w.property.1⟩ : V) ∈ PS := by
    obtain ⟨Lw, hLwo, hLw⟩ := ((mem_canonicalL2FiniteSubmodule hG K _).mp w.property.2).2
    exact ⟨hsmV w, Lw, hLwo, fun l hl => Subtype.ext (hLw l hl)⟩
  let w₀W : W := ⟨x₀ i₀, hFin x₀ hx₀ i₀⟩
  let w₀V : V := ⟨x₀ i₀, hx₀.1 i₀⟩
  have hw₀ne : w₀V ≠ 0 := fun h => hi₀ (congrArg Subtype.val h)
  have hPSne : PS ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨w₀V, hPS w₀W, hw₀ne⟩
  let w₀ : Langlands.Archimedean.smoothVectors I σV := ⟨w₀V, hsmV w₀W⟩
  let C := AdelicEnvelopingCenter F G hsmooth
  let D := SmoothVectorEnveloping.envelopingAction σV hcalc
  let D₀ : C →ₗ[ℂ] V :=
    { toFun := fun z => (D z.val w₀ : V)
      map_add' := fun z z' => by
        simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply, Submodule.coe_add]
      map_smul' := fun c z => by
        simp only [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply,
          Submodule.coe_smul, RingHom.id_apply] }
  let P : Ideal C :=
    { carrier := {z | D z.val w₀ = 0}
      zero_mem' := by simp
      add_mem' := fun {z z'} hz hz' => by
        change D z.val w₀ = 0 at hz
        change D z'.val w₀ = 0 at hz'
        change D (z + z').val w₀ = 0
        simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply, hz, hz', add_zero]
      smul_mem' := fun c z hz => by
        change D z.val w₀ = 0 at hz
        change D (c * z).val w₀ = 0
        simp only [Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hz, map_zero] }
  have hP : P.restrictScalars ℂ = LinearMap.ker D₀ := by
    apply Submodule.ext
    intro z
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hline : LinearMap.range D₀ ≤ ℂ ∙ w₀V := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hz⟩ := adelicSmoothCenterActsByScalar hsmooth hcalc hG π huπ hirr hPSne z
    exact Submodule.mem_span_singleton.mpr ⟨c, (hz ⟨w₀V, hPS w₀W⟩).symm⟩
  letI : FiniteDimensional ℂ (LinearMap.range D₀) := Submodule.finiteDimensional_of_le hline
  have hPfin : Module.Finite ℂ (C ⧸ P.restrictScalars ℂ) :=
    hP.symm ▸ Module.Finite.equiv D₀.quotKerEquivRange.symm
  have hkill (z : C) (hz : z ∈ P) (w : W) :
      actualAdelicEnvelopingAction F G hsmooth z.val (j w) = 0 := by
    obtain ⟨c, hc⟩ := adelicSmoothCenterActsByScalar hsmooth hcalc hG π huπ hirr hPSne z
    have hc0 : c = 0 := by
      have h : (D z.val w₀ : V) = c • w₀V := hc ⟨w₀V, hPS w₀W⟩
      have hz' : (D z.val w₀ : V) = 0 := congrArg Subtype.val (show D z.val w₀ = 0 from hz)
      exact (smul_eq_zero.mp (h.symm.trans hz')).resolve_right hw₀ne
    obtain ⟨w', hw', y, hy, hjy⟩ := hjD z.val w
    let v : Langlands.Archimedean.smoothVectors I σV := ⟨⟨w.val, w.property.1⟩, hsmV w⟩
    have hv0 : (D z.val v : V) = 0 := by
      have h : (D z.val v : V) = c • (⟨w.val, w.property.1⟩ : V) :=
        hc ⟨⟨w.val, w.property.1⟩, hPS w⟩
      rw [hc0, zero_smul] at h
      exact h
    have hT : ∀ (g : M) (u : V), V.subtypeL (σV g u) = σ g (V.subtypeL u) := fun _ _ => rfl
    have hmap : SmoothIntertwiner.map I σV σ V.subtypeL hT v = w' := Subtype.ext hw'.symm
    have ht : V.subtypeL (D z.val v) = SmoothVectorEnveloping.envelopingAction σ hcalc z.val
        (SmoothIntertwiner.map I σV σ V.subtypeL hT v) :=
      envelopingAction_map σV σ V.subtypeL hT hcalc z.val v
    rw [hmap, hv0, map_zero] at ht
    have hy0 : y = 0 := Subtype.ext (hy.trans ht.symm)
    rw [← hjy, hy0, map_zero]
  let E : Submodule ℂ (Kinf → ℂ) :=
    Submodule.span ℂ (Set.range fun p : Fin m × Fin m => fun k : Kinf => τ k p.1 p.2)
  have hE : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨Wfp, hWfp, hWmem⟩ := groupSchemeCanonicalFixedProfileCuspidalFiniteness
    F G hPD hG K hK rho hN hrho hsmooth hcalc P hPfin L hLo E hE
  let ev := finitePlotSmoothEvaluation F G
  have hmem (x : Fin m → H) (hx : Mem x) (i : Fin m) : x i ∈ Wfp := by
    let w (i : Fin m) : W := ⟨x i, hFin x hx i⟩
    obtain ⟨hauto, hinv, hae⟩ := hjrep (w i)
    refine (hWmem (x i)).mpr ⟨hVc (hx.1 i), evaluate F G (j (w i)).val, hauto,
      fun a ha => hinv a
        ((le_sup_left : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G) ha), ?_, ?_, ?_, hae⟩
    · intro b hb g
      obtain ⟨y, hy, hjy⟩ := hjB b (w i)
      have hyw : y = w i := Subtype.ext (hy.trans (hx.2.1 b hb i))
      rw [hyw] at hjy
      exact (congrArg (fun f : FinitePlotSmoothRationalFunctions F G => ev f g) hjy).symm
    · intro z hz b h
      have hs := finitePlotSmoothSlice_actualEnvelopingAction F G hsmooth z.val b (j (w i))
      rw [hkill z hz (w i), map_zero] at hs
      exact hs.symm
    · intro g
      have hfun : (fun k : Kinf => evaluate F G (j (w i)).val (g * ofInfinite F G k)) =
          ∑ l, ev (j (w l)) g • (fun k : Kinf => τ k l i) := by
        funext k
        obtain ⟨y, hy, hjy⟩ := hjK k (w i)
        have hyw : y = ∑ l, τ k l i • w l := by
          apply Subtype.ext
          rw [hy, hx.2.2 k i, Submodule.coe_sum]
          rfl
        have he : ev (j y) g =
            ev (finitePlotSmoothRightAction F G (ofInfinite F G k.val) (j (w i))) g := by
          rw [hjy]
        have hl : ev (j y) g = ∑ l, ev (j (w l)) g * τ k l i := by
          rw [hyw, map_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        calc evaluate F G (j (w i)).val (g * ofInfinite F G k) = ev (j y) g := he.symm
          _ = ∑ l, ev (j (w l)) g * τ k l i := hl
          _ = (∑ l, ev (j (w l)) g • fun k : Kinf => τ k l i) k := by
            rw [Finset.sum_apply]
            rfl
      change (fun k : Kinf => evaluate F G (j (w i)).val (g * ofInfinite F G k)) ∈ E
      rw [hfun]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  let inj : S →ₗ[ℂ] (Fin m → Wfp) :=
    { toFun := fun x i => ⟨x.val i, hmem x.val x.property i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective inj
    (fun x y h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

end Langlands.Global

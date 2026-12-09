import Langlands.Geometry.Manifold.BoundarylessOneParameterGeneration
import Langlands.Representation.Archimedean.CompactFiniteFirstJetDensity

/-! # Invariant closures of subspaces of compact-finite vectors -/

noncomputable section

open Function Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K] (π : IrreducibleUnitaryHilbertRepresentation G K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
private theorem commute_starProjection_of_invariant (C : Submodule ℂ π.Space)
    [C.HasOrthogonalProjection] (g : G) (hg : ∀ v ∈ C, π.action g v ∈ C)
    (hginv : ∀ v ∈ C, π.action g⁻¹ v ∈ C) (v : π.Space) :
    C.starProjection (π.action g v) = π.action g (C.starProjection v) := by
  apply C.eq_starProjection_of_mem_of_inner_eq_zero (hg _ (C.starProjection_apply_mem _))
  intro w hw
  have he : π.action g (π.action g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← map_sub, ← he, π.unitary]
  exact C.starProjection_inner_eq_zero _ _ (hginv w hw)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
private theorem inner_lieDerivative_add_eq_zero (X : 𝔤) (u v : smoothVectors I π.action) :
    ⟪(u : π.Space), lieDerivative I π.action X v⟫_ℂ +
      ⟪lieDerivative I π.action X u, (v : π.Space)⟫_ℂ = 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨γ, h0, _, hγ, _⟩ := exists_oneParameterSubgroup_isMIntegralCurve X
  have h := (π.hasDerivAt_orbit_integralCurve I X hγ u.property 0).inner ℂ
    (π.hasDerivAt_orbit_integralCurve I X hγ v.property 0)
  rw [show (fun t : ℝ ↦ ⟪π.action (γ t) u, π.action (γ t) v⟫_ℂ) =
    fun _ ↦ ⟪(u : π.Space), (v : π.Space)⟫_ℂ from funext (fun t ↦ π.unitary (γ t) u v)] at h
  simpa only [h0, map_one, one_apply_eq_self] using h.unique (hasDerivAt_const _ _)

variable (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure G) [μ.IsHaarMeasure]

include ν μ in
private theorem inner_starProjection_lieDerivative_add_eq_zero (W : Subrepresentation π.restrictToCompact)
    (hW : ∀ v ∈ W.toSubmodule, FiniteVectors.IsFiniteVector π.restrictToCompact v)
    (hLie : ∀ (X : 𝔤) (v : π.Space), v ∈ W.toSubmodule →
      lieDerivative I π.action X v ∈ W.toSubmodule) (X : 𝔤) (u v : smoothVectors I π.action) :
    let C := W.toSubmodule.topologicalClosure
    letI : CompleteSpace C := (Submodule.isClosed_topologicalClosure W.toSubmodule).completeSpace_coe
    ⟪C.starProjection u, lieDerivative I π.action X v⟫_ℂ +
      ⟪C.starProjection (lieDerivative I π.action X u), (v : π.Space)⟫_ℂ = 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let C := W.toSubmodule.topologicalClosure
  let : CompleteSpace C := (Submodule.isClosed_topologicalClosure W.toSubmodule).completeSpace_coe
  let P := C.starProjection
  have hK (k : K) (w : π.Space) (hw : w ∈ C) : π.action (k : G) w ∈ C := by
    refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure W.toSubmodule).preimage
      (π.action (k : G)).continuous) hw
    exact fun z hz ↦ Submodule.le_topologicalClosure _ (W.apply_mem_toSubmodule k hz)
  let T : π.restrictToCompact.IntertwiningMap π.restrictToCompact :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ P.toLinearMap (fun k w ↦
      π.commute_starProjection_of_invariant C (k : G) (hK k) (hK k⁻¹) w)
  have hPW (w : π.compactFiniteSmoothPart I) : P (w.val : π.Space) ∈ W.toSubmodule :=
    mem_compactSubrepresentation_of_mem_closure K π.action π.continuous_action ν π.admissible W hW
      (C.starProjection_apply_mem _) ((show FiniteVectors.IsFiniteVector π.restrictToCompact
        (w.val : π.Space) from w.property).map T)
  let F (z : (π.Space × π.Space) × (π.Space × π.Space)) : ℂ :=
    ⟪P z.1.1, z.2.2⟫_ℂ + ⟪P z.1.2, z.2.1⟫_ℂ
  have hFc : Continuous F :=
    ((P.continuous.comp continuous_fst.fst).inner continuous_snd.snd).add
      ((P.continuous.comp continuous_fst.snd).inner continuous_snd.fst)
  let J (w : smoothVectors I π.action) : π.Space × π.Space := (w, lieDerivative I π.action X w)
  let S := range fun w : π.compactFiniteSmoothPart I ↦ J w.val
  have hfin : S ×ˢ S ⊆ {z | F z = 0} := by
    rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    let Pa : smoothVectors I π.action := ⟨P (a.val : π.Space),
      π.isSmoothVector_of_compactFinite I ν μ (hW _ (hPW a))⟩
    let Pb : smoothVectors I π.action := ⟨P (b.val : π.Space),
      π.isSmoothVector_of_compactFinite I ν μ (hW _ (hPW b))⟩
    have hpa : P (lieDerivative I π.action X Pa) = lieDerivative I π.action X Pa :=
      C.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ (hLie X _ (hPW a)))
    have hpb : P (lieDerivative I π.action X Pb) = lieDerivative I π.action X Pb :=
      C.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ (hLie X _ (hPW b)))
    have ha := π.inner_lieDerivative_add_eq_zero I X Pa b.val
    have hab := π.inner_lieDerivative_add_eq_zero I X Pa Pb
    have hb := π.inner_lieDerivative_add_eq_zero I X a.val Pb
    have ha' : ⟪lieDerivative I π.action X Pa, (b.val : π.Space)⟫_ℂ =
        ⟪lieDerivative I π.action X Pa, (Pb : π.Space)⟫_ℂ := by
      rw [← C.inner_starProjection_left_eq_right, hpa]
    have hb' : ⟪(a.val : π.Space), lieDerivative I π.action X Pb⟫_ℂ =
        ⟪(Pa : π.Space), lieDerivative I π.action X Pb⟫_ℂ := by
      rw [C.inner_starProjection_left_eq_right, hpb]
    rw [ha'] at ha
    rw [hb'] at hb
    change ⟪(Pa : π.Space), lieDerivative I π.action X b.val⟫_ℂ +
      ⟪P (lieDerivative I π.action X a.val), (b.val : π.Space)⟫_ℂ = 0
    rw [show ⟪P (lieDerivative I π.action X a.val), (b.val : π.Space)⟫_ℂ =
      ⟪lieDerivative I π.action X a.val, P (b.val : π.Space)⟫_ℂ from
      C.inner_starProjection_left_eq_right _ _]
    change ⟪(Pa : π.Space), lieDerivative I π.action X b.val⟫_ℂ +
      ⟪lieDerivative I π.action X a.val, (Pb : π.Space)⟫_ℂ = 0
    linear_combination ha + hb - hab
  have hclosed : IsClosed {z | F z = 0} := isClosed_eq hFc continuous_const
  have hd := π.isCompactFiniteFirstJetDense I ν μ X
  have huv : (J u, J v) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hd u, hd v⟩
  exact closure_minimal hfin hclosed huv

/-- Stability under the compact group and all Lie derivatives for a
subspace of compact-finite vectors. -/
def IsCompactFiniteLieStable (W : Subrepresentation π.restrictToCompact) : Prop :=
  (∀ v ∈ W.toSubmodule, FiniteVectors.IsFiniteVector π.restrictToCompact v) ∧
    ∀ (X : 𝔤) (v : π.Space), v ∈ W.toSubmodule → lieDerivative I π.action X v ∈ W.toSubmodule

include ν μ in
/-- The norm closure of a compact-finite, Lie-stable subspace is invariant
under the identity component. -/
theorem IsCompactFiniteLieStable.apply_mem_closure_connectedComponent
    {W : Subrepresentation π.restrictToCompact} (hW : π.IsCompactFiniteLieStable I W)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) {v : π.Space}
    (hv : v ∈ W.toSubmodule.topologicalClosure) :
    π.action g v ∈ W.toSubmodule.topologicalClosure := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let C := W.toSubmodule.topologicalClosure
  let : CompleteSpace C := (Submodule.isClosed_topologicalClosure W.toSubmodule).completeSpace_coe
  let P := C.starProjection
  let S : Subgroup G :=
    { carrier := {g | ∀ w : π.Space, P (π.action g w) = π.action g (P w)}
      one_mem' := by intro w; simp
      mul_mem' := by
        intro g h hg hh w
        change ∀ x : π.Space, P (π.action g x) = π.action g (P x) at hg
        change ∀ x : π.Space, P (π.action h x) = π.action h (P x) at hh
        simp only [map_mul, mul_apply_eq_comp, hg, hh]
      inv_mem' := by
        intro g hg w
        change ∀ x : π.Space, P (π.action g x) = π.action g (P x) at hg
        have he : π.action g (π.action g⁻¹ w) = w := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        have h := hg (π.action g⁻¹ w)
        rw [he] at h
        have h' := congrArg (π.action g⁻¹) h
        change π.action g⁻¹ (P w) = π.action g⁻¹ (π.action g (P (π.action g⁻¹ w))) at h'
        have hinv (x : π.Space) : π.action g⁻¹ (π.action g x) = x := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rw [hinv] at h'
        exact h'.symm }
  have hS (X : 𝔤) (t : ℝ) : boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t) ∈ S := by
    let γ (s : ℝ) := boundarylessOneParameterSubgroup X (Multiplicative.ofAdd s)
    have hγ : IsMIntegralCurve γ (mulInvariantVectorField X) :=
      isMIntegralCurve_boundarylessOneParameterSubgroup X
    have h0 : γ 0 = 1 := (boundarylessOneParameterSubgroup X).map_one
    have hadd (s r : ℝ) : γ (s + r) = γ s * γ r :=
      (boundarylessOneParameterSubgroup X).map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd r)
    have hd (s : ℝ) (u : smoothVectors I π.action) :
        HasDerivAt (fun r ↦ π.action (γ r) u) (lieDerivative I π.action X (π.action (γ s) u)) s := by
      have hu := isSmoothVector_apply I π.action u.property (γ s)
      have h := π.hasDerivAt_orbit_integralCurve I X hγ hu 0
      rw [h0, map_one, one_apply_eq_self] at h
      have hh := h.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
      have he : (fun r ↦ π.action (γ (r - s)) (π.action (γ s) u)) = fun r ↦ π.action (γ r) u := by
        funext r
        rw [← mul_apply_eq_comp, ← map_mul, ← hadd, sub_add_cancel]
      simpa only [Function.comp_def, id_eq, one_smul, he] using hh
    have hzero (u w : smoothVectors I π.action) (s : ℝ) :
        HasDerivAt (fun r ↦ ⟪P (π.action (γ r) u), π.action (γ r) w⟫_ℂ) 0 s := by
      have hd' := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s u)
      have h := hd'.inner ℂ (hd s w)
      have he := π.inner_starProjection_lieDerivative_add_eq_zero I ν μ W hW.1 hW.2 X
        (smoothRepresentation I π.action (γ s) u) (smoothRepresentation I π.action (γ s) w)
      exact h.congr_deriv he
    have hsmooth (u w : smoothVectors I π.action) :
        ⟪P (π.action (γ t) u), π.action (γ t) w⟫_ℂ = ⟪P u, (w : π.Space)⟫_ℂ := by
      have h := is_const_of_deriv_eq_zero (fun s ↦ (hzero u w s).differentiableAt)
        (fun s ↦ (hzero u w s).deriv) t 0
      simpa only [h0, map_one, one_apply_eq_self] using h
    have hall (u w : π.Space) :
        ⟪P (π.action (γ t) u), π.action (γ t) w⟫_ℂ = ⟪P u, w⟫_ℂ := by
      let U := (smoothVectors I π.action : Set π.Space)
      have hcl : IsClosed {p : π.Space × π.Space |
          ⟪P (π.action (γ t) p.1), π.action (γ t) p.2⟫_ℂ = ⟪P p.1, p.2⟫_ℂ} := by
        exact isClosed_eq
          ((P.continuous.comp ((π.action (γ t)).continuous.comp continuous_fst)).inner
            ((π.action (γ t)).continuous.comp continuous_snd))
          ((P.continuous.comp continuous_fst).inner continuous_snd)
      change (u, w) ∈ {p : π.Space × π.Space |
        ⟪P (π.action (γ t) p.1), π.action (γ t) p.2⟫_ℂ = ⟪P p.1, p.2⟫_ℂ}
      refine closure_minimal (s := U ×ˢ U) ?_ hcl ?_
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact hsmooth ⟨a, ha⟩ ⟨b, hb⟩
      · rw [closure_prod_eq]
        exact ⟨π.dense_smoothVectors I μ u, π.dense_smoothVectors I μ w⟩
    intro u
    apply ext_inner_right ℂ
    intro w
    have he : π.action (γ t) (π.action (γ t)⁻¹ w) = w := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simpa only [he, π.unitary] using
      (hall u (π.action (γ t)⁻¹ w)).trans
        (π.unitary (γ t) (P u) (π.action (γ t)⁻¹ w)).symm
  have hgS := connectedComponentOfOne_le_of_contains_oneParameter I S hS hg
  have he : P v = v := C.starProjection_eq_self_iff.mpr hv
  exact C.starProjection_eq_self_iff.mp ((hgS v).trans (congrArg (π.action g) he))

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

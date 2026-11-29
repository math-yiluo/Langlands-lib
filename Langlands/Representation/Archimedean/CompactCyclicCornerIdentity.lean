import Langlands.Representation.Archimedean.AlternatingCornerIdentity
import Langlands.Representation.Archimedean.CompactCyclicAveraging

/-! # The compact corner identity on finite-dimensional actions -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]

local notation "R" => E →L[ℂ] E

/-- Invariance of a complex submodule under a representation by bounded operators. -/
def InvariantSubmodule (ρ : G →* R) (W : Submodule ℂ E) : Prop :=
  ∀ g x, x ∈ W → ρ g x ∈ W

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E] [FiniteDimensional ℂ E] in
private def subspaceAction (ρ : G →* R) (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W) :
    G →* (W →L[ℂ] W) where
  toFun g := (ρ g).restrict (hW g)
  map_one' := by
    ext x
    change ρ (1 : G) x.val = x.val
    simp only [map_one, one_apply_eq_self]
  map_mul' g h := by
    ext x
    change ρ (g * h) x.val = ρ g (ρ h x.val)
    simp only [map_mul, mul_apply_eq_comp]

omit [IsTopologicalGroup G] [CompleteSpace E] [FiniteDimensional ℂ E] in
private theorem continuous_subspaceAction (ρ : G →* R)
    (hρ : Continuous fun z : G × E => ρ z.1 z.2)
    (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W) :
    Continuous fun z : G × W => subspaceAction ρ W hW z.1 z.2 :=
  (hρ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ E] in
private theorem invariantSubmodule_orthogonal (ρ : G →* R)
    (hadj : ∀ g, ∃ g', ρ g' = (ρ g).adjoint)
    (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W) : InvariantSubmodule ρ Wᗮ := by
  intro g x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  obtain ⟨g', hg'⟩ := hadj g
  rw [← ContinuousLinearMap.adjoint_inner_left, ← hg']
  exact hx _ (hW g' y hy)

section Averaging

local instance (W : Submodule ℂ E) : CompleteSpace W := FiniteDimensional.complete ℂ W

variable (K : Subgroup G) [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace (↥K)] [BorelSpace (↥K)]
  (ν : Measure K) [IsFiniteMeasure ν] (ρ : G →* (E →L[ℂ] E))
  (hρ : Continuous fun z : G × E => ρ z.1 z.2)

private def restrictAverage (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W) (φ : C(K, ℂ)) :
    W →L[ℂ] W :=
  compactAverage ν (A := fun k : K => subspaceAction ρ W hW k.val)
    ((continuous_subspaceAction ρ hρ W hW).comp
    (continuous_subtype_val.prodMap continuous_id)) φ

private theorem restrictAverage_apply (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W)
    (φ : C(K, ℂ)) (x : W) :
    (restrictAverage K ν ρ hρ W hW φ x).val = ∫ k : K, φ k • ρ k.val x.val ∂ν := by
  let σ := subspaceAction ρ W hW
  change W.subtypeL (∫ k : K, φ k • σ k.val x ∂ν) = _
  have hi : Integrable (fun k : K => φ k • σ k.val x) ν := by
    have hc : Continuous (fun k : K => φ k • σ k.val x) :=
      φ.continuous.smul ((continuous_subspaceAction ρ hρ W hW).comp
        (continuous_subtype_val.prodMk continuous_const))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← W.subtypeL.integral_comp_comm hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun k => W.subtypeL.map_smul (φ k) (σ k.val x))

omit [CompleteSpace E] in
private theorem restrictAverage_range_bound [ν.IsMulRightInvariant]
    (W : Submodule ℂ E) (hW : InvariantSubmodule ρ W)
    (v : W) (hv : Submodule.span ℂ (Set.range fun k : K => ρ k.val v.val) = W)
    (P : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ P]
    (hP : ∀ (a : K) (φ : P), φ.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ P)
    (φ : P) : Module.finrank ℂ (restrictAverage K ν ρ hρ W hW φ.val).toLinearMap.range ≤
      Module.finrank ℂ P := by
  let σ := (subspaceAction ρ W hW).comp K.subtype
  have hspan : Submodule.span ℂ (Set.range fun k => σ k v) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp']
    exact hv
  exact (finiteDimensional_range_compactAverage_of_cyclic ν σ
    ((continuous_subspaceAction ρ hρ W hW).comp (continuous_subtype_val.prodMap continuous_id))
    P hP φ v hspan).2

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
private theorem interleavedAlternation_commutes_coe (W : Submodule ℂ E) {r : ℕ}
    (X Y : Fin r → R) (X' Y' : Fin r → (W →L[ℂ] W))
    (hX : ∀ i (v : W), (X' i v).val = X i v.val)
    (hY : ∀ i (v : W), (Y' i v).val = Y i v.val) (v : W) :
    (interleavedAlternation Y' X' v).val = interleavedAlternation Y X v.val := by
  classical
  change W.subtypeL (interleavedAlternation Y' X' v) = _
  simp only [interleavedAlternation_apply, sum_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
    smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [List.ofFn_eq_map]
  generalize List.finRange r = l
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    change (X' (σ i) (Y' i ((List.map (fun j => X' (σ j) * Y' j) l).prod v))).val = _
    rw [hX, hY, ← ih]
    rfl

/-- A finite-dimensional representation with adjoint-stable image and a cyclic
compact orbit subspace in every nonzero invariant subspace satisfies the compact
corner identity. -/
theorem interleavedAlternation_compactAverages_eq_zero_of_cyclicSubspaces
    [ν.IsMulRightInvariant] (hadj : ∀ g, ∃ g', ρ g' = (ρ g).adjoint)
    (hcyclic : ∀ W : Submodule ℂ E, W ≠ ⊥ → InvariantSubmodule ρ W →
      ∃ (v : E), v ≠ 0 ∧
        let V := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)
        v ∈ V ∧ V ≤ W ∧ InvariantSubmodule ρ V)
    (P : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ P]
    (hP : ∀ (a : K) (φ : P), φ.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ P)
    (φ ψ : P) (x y : Fin (Module.finrank ℂ P * Module.finrank ℂ P + 1) → G) :
    let A := compactAverage ν (A := fun k : K => ρ k.val)
      (hρ.comp (continuous_subtype_val.prodMap continuous_id)) φ.val
    let B := compactAverage ν (A := fun k : K => ρ k.val)
      (hρ.comp (continuous_subtype_val.prodMap continuous_id)) ψ.val
    interleavedAlternation (fun i => A * ρ (y i) * B) (fun i => A * ρ (x i) * B) = 0 := by
  classical
  let avg (p : C(K, ℂ)) : R := compactAverage ν (A := fun k : K => ρ k.val)
    (hρ.comp (continuous_subtype_val.prodMap continuous_id)) p
  let A := avg φ.val
  let B := avg ψ.val
  let C := interleavedAlternation (fun i => A * ρ (y i) * B) (fun i => A * ρ (x i) * B)
  have hC (k : ℕ) : ∀ W : Submodule ℂ E, Module.finrank ℂ W = k →
      InvariantSubmodule ρ W → ∀ z ∈ W, C z = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W hk hW z hz
      by_cases hw : W = ⊥
      · have hz0 : z = 0 := by simpa only [hw, Submodule.mem_bot] using hz
        rw [hz0, map_zero]
      obtain ⟨v, hv, hvV, hVW, hV⟩ := hcyclic W hw hW
      let V := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)
      let U := W ⊓ Vᗮ
      have hU : InvariantSubmodule ρ U := by
        intro g w hw
        exact ⟨hW g w hw.1, invariantSubmodule_orthogonal ρ hadj V hV g w hw.2⟩
      have hu : U < W := by
        refine lt_of_le_of_ne inf_le_left (fun he => hv ?_)
        have hvU : v ∈ U := he ▸ hVW hvV
        have hbot : v ∈ (⊥ : Submodule ℂ E) :=
          V.orthogonal_disjoint.eq_bot ▸ (show v ∈ V ⊓ Vᗮ from ⟨hvV, hvU.2⟩)
        exact (Submodule.mem_bot ℂ).mp hbot
      have hUzero := ih (Module.finrank ℂ U) ((Submodule.finrank_lt_finrank_of_lt hu).trans_eq hk) U rfl hU
      let A' := restrictAverage K ν ρ hρ V hV φ.val
      let B' := restrictAverage K ν ρ hρ V hV ψ.val
      let σ := subspaceAction ρ V hV
      have hA' : Module.finrank ℂ A'.toLinearMap.range ≤ Module.finrank ℂ P :=
        restrictAverage_range_bound K ν ρ hρ V hV ⟨v, hvV⟩ rfl P hP φ
      have hB' : Module.finrank ℂ B'.toLinearMap.range ≤ Module.finrank ℂ P :=
        restrictAverage_range_bound K ν ρ hρ V hV ⟨v, hvV⟩ rfl P hP ψ
      have hcorner := interleavedAlternation_corner_eq_zero A' B' hA' hB'
        (fun i => σ (x i)) (fun i => A' * σ (y i) * B')
      have hA (w : V) : (A' w).val = A w.val := restrictAverage_apply K ν ρ hρ V hV φ.val w
      have hB (w : V) : (B' w).val = B w.val := restrictAverage_apply K ν ρ hρ V hV ψ.val w
      have hcoe (g : G) (w : V) : ((A' * σ g * B') w).val = (A * ρ g * B) w.val := by
        simp only [mul_apply_eq_comp, hA]
        change A (ρ g (B' w).val) = _
        rw [hB]
      have hVzero (w : V) : C w.val = 0 := by
        rw [← interleavedAlternation_commutes_coe V _ _ _ _
          (fun i => hcoe (x i)) (fun i => hcoe (y i)) w, hcorner]
        rfl
      let zv := V.orthogonalProjectionOnto z
      have hzu : z - zv.val ∈ U := ⟨W.sub_mem hz (hVW zv.property), V.sub_starProjection_mem_orthogonal z⟩
      calc
        C z = C (zv.val + (z - zv.val)) := congrArg C (by abel)
        _ = 0 := by rw [map_add, hVzero zv, hUzero _ hzu, add_zero]
  ext z
  exact hC _ ⊤ rfl (fun _ _ _ => Submodule.mem_top) z Submodule.mem_top

end Averaging

end Langlands.Archimedean

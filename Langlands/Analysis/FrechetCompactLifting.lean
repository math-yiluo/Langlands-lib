import Langlands.Analysis.FrechetOpenMapping

/-! # Lifting compact sets through an open linear map -/

open Filter Set
open scoped Pointwise Topology Uniformity

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

/-- Every compact set in the target of an open continuous linear surjection has a compact lift.
This is the compact lifting property used in the proof of Schwartz's perturbation theorem. -/
def FrechetCompactLiftingStatement : Prop :=
  ∀ {E : Type u} {F : Type v} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [FirstCountableTopology E] [CompleteSpace E]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [FirstCountableTopology F] [T2Space F]
    (Q : E →L[ℝ] F), IsOpenMap Q → Function.Surjective Q → ∀ {K : Set F}, IsCompact K →
      ∃ L : Set E, IsCompact L ∧ Q '' L = K

private theorem compactResidual {E F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] (Q : E → F) {K W : Set F} {A : Set E}
    (hK : IsCompact K) (hA : K ⊆ Q '' A) (hW : W ∈ 𝓝 0) (hWc : IsClosed W) :
    ∃ (P : Set E) (R : Set F), P.Finite ∧ P ⊆ A ∧ IsCompact R ∧ R ⊆ W ∧
      ∀ y ∈ K, ∃ x ∈ P, y - Q x ∈ R := by
  classical
  let U (x : A) := (fun y : F => y - Q x.val) ⁻¹' interior W
  have hU (x : A) : IsOpen (U x) := isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hcover : K ⊆ ⋃ x, U x := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hA hy
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change Q x - Q x ∈ interior W
    simpa only [sub_self] using mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  let P : Set E := Subtype.val '' (s : Set A)
  have hP : P.Finite := s.finite_toSet.image Subtype.val
  refine ⟨P, (K - Q '' P) ∩ W, hP, ?_, ?_, inter_subset_right, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.prop
  · apply IsCompact.inter_right _ hWc
    change IsCompact (image2 (· - ·) K (Q '' P))
    rw [← image_prod]
    exact (hK.prod (hP.image Q).isCompact).image (continuous_fst.sub continuous_snd)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
    have hxP : x.val ∈ P := ⟨x, hx, rfl⟩
    exact ⟨x.val, hxP, ⟨⟨y, hy, Q x.val, mem_image_of_mem Q hxP, rfl⟩,
      interior_subset hxy⟩⟩

/-- Successive finite approximations give a totally bounded set of lifts. -/
theorem exists_compact_lift_of_isOpenMap : FrechetCompactLiftingStatement.{u, v} := by
  classical
  intro E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q hopen hQ K hK
  obtain ⟨U, hU, hUprops⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset
    (𝕜 := ℝ) (E := E)
  have hU0 (n : ℕ) : 0 ∈ U n := mem_of_mem_nhds (hU.mem_of_mem trivial)
  obtain ⟨V, hV, _⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  have hQU (n : ℕ) : Q '' U n ∈ 𝓝 0 :=
    (hopen _ (hUprops n).1).mem_nhds ⟨0, hU0 n, Q.map_zero⟩
  have hWexists (n : ℕ) : ∃ W, (W ∈ 𝓝 (0 : F) ∧ IsClosed W) ∧
      W ⊆ V n ∩ Q '' U n :=
    (closed_nhds_basis (0 : F)).mem_iff.mp (inter_mem (hV.mem_of_mem trivial) (hQU n))
  choose W hW hWsub using hWexists
  have hKuniv : K ⊆ Q '' (univ : Set E) := by
    intro y _
    obtain ⟨x, rfl⟩ := hQ y
    exact mem_image_of_mem Q (mem_univ x)
  obtain ⟨P₀, R₀, hP₀, _, hR₀, hR₀W, hstart⟩ :=
    compactResidual Q hK hKuniv (hW 1).1 (hW 1).2
  let Residual (n : ℕ) := {R : Set F // IsCompact R ∧ R ⊆ W (n + 1)}
  have hstep (n : ℕ) (R : Residual n) :
      ∃ (P : Set E) (R' : Residual (n + 1)), P.Finite ∧ P ⊆ U (n + 1) ∧
        ∀ y ∈ R.val, ∃ x ∈ P, y - Q x ∈ R'.val := by
    obtain ⟨P, R', hP, hPU, hR', hRW, hlift⟩ := compactResidual Q R.prop.1
      (R.prop.2.trans ((hWsub (n + 1)).trans inter_subset_right))
      (hW (n + 1 + 1)).1 (hW (n + 1 + 1)).2
    exact ⟨P, ⟨R', hR', hRW⟩, hP, hPU, hlift⟩
  choose P next hP hPU hlift using hstep
  let R : ∀ n, Residual n := Nat.rec ⟨R₀, hR₀, hR₀W⟩ next
  let D : ℕ → Set E := Nat.rec P₀ (fun n D => D + P n (R n))
  have hD (n : ℕ) : (D n).Finite := by
    induction n with
    | zero => exact hP₀
    | succ n ih => exact ih.add (hP n (R n))
  let L : Set E := {z | ∀ n, ∃ d ∈ D n, z - d ∈ closure (U n)}
  have hL : TotallyBounded L := by
    apply totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr
    intro O hO
    obtain ⟨n, hn⟩ := hU.mem_iff.mp hO
    refine ⟨D (n + 1), hD (n + 1), ?_⟩
    intro z hz
    obtain ⟨d, hd, hzd⟩ := hz (n + 1)
    refine mem_iUnion₂.mpr ⟨d, hd, ?_⟩
    change z ∈ (fun v => d + v) '' O
    refine ⟨z - d, hn ((hUprops n).2.2.2 hzd), ?_⟩
    change d + (z - d) = z
    rw [add_comm, sub_add_cancel]
  have hcontains : K ⊆ Q '' L := by
    intro y hy
    obtain ⟨x₀, hx₀, hxy₀⟩ := hstart y hy
    let Lift (n : ℕ) := {x : E // x ∈ D n ∧ y - Q x ∈ (R n).val}
    have hsucc (n : ℕ) (x : Lift n) : ∃ x' : Lift (n + 1),
        x'.val - x.val ∈ U (n + 1) := by
      obtain ⟨d, hd, hres⟩ := hlift n (R n) _ x.prop.2
      refine ⟨⟨x.val + d, ⟨x.val, x.prop.1, d, hd, rfl⟩, ?_⟩, ?_⟩
      · rw [map_add, ← sub_sub]
        exact hres
      · simpa only [add_sub_cancel_left] using hPU n (R n) hd
    let x : ∀ n, Lift n := Nat.rec ⟨x₀, hx₀, hxy₀⟩ (fun n x => (hsucc n x).choose)
    have htail (n m : ℕ) (hnm : n ≤ m) : (x m).val - (x n).val ∈ U n := by
      refine Nat.decreasingInduction'
        (P := fun k => (x m).val - (x k).val ∈ U k) (fun k _ _ ih => ?_) hnm ?_
      · exact (hUprops k).2.2.1
          ⟨_, ih, _, (hsucc k (x k)).choose_spec, sub_add_sub_cancel _ _ _⟩
      · simpa only [sub_self] using hU0 m
    have hb : (𝓤 E).HasBasis (fun _ : ℕ => True) fun n =>
        (fun p : E × E => p.1 - p.2) ⁻¹' U n := by
      rw [uniformity_eq_comap_nhds_zero_swapped]
      exact hU.toHasBasis.comap _
    have hcauchy : CauchySeq (fun n => (x n).val) := by
      apply hb.cauchySeq_iff'.mpr
      intro n _
      exact ⟨n, fun m hm => htail n m hm⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hzL : z ∈ L := by
      intro n
      refine ⟨(x n).val, (x n).prop.1, isClosed_closure.mem_of_tendsto
        (hz.sub tendsto_const_nhds) ?_⟩
      exact (eventually_ge_atTop n).mono fun m hm => subset_closure (htail n m hm)
    have hres : Tendsto (fun n => y - Q (x n).val) atTop (𝓝 0) := by
      apply (atTop_basis.tendsto_iff hV.toHasBasis).mpr
      intro n _
      refine ⟨n, trivial, fun m hm => ?_⟩
      have hmv : y - Q (x m).val ∈ V (m + 1) :=
        (hWsub (m + 1) ((R m).prop.2 (x m).prop.2)).1
      exact hV.antitone (Nat.le_succ_of_le hm) hmv
    have hlim : y - Q z = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.sub ((Q.continuous.tendsto z).comp hz)) hres
    exact ⟨z, hzL, (sub_eq_zero.mp hlim).symm⟩
  have hLc : IsCompact (closure L) := hL.closure.isCompact_of_isClosed isClosed_closure
  refine ⟨closure L ∩ Q ⁻¹' K, hLc.inter_right (hK.isClosed.preimage Q.continuous),
    subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hcontains hy
    exact ⟨z, ⟨subset_closure hz, hy⟩, rfl⟩

end Langlands.Analysis

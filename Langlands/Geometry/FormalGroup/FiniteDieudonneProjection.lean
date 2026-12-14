import Langlands.Geometry.FormalGroup.FiniteDieudonneFitting

/-! # The functorial projection to the stable image of Verschiebung -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.FiniteDieudonneModule
open Function WittSemilinear DieudonneCovectors
open private fitting_index from Langlands.Geometry.FormalGroup.FiniteDieudonneFitting
universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (M : FiniteDieudonneModule p k)
local notation "W" => WittVector p k

private theorem exists_projection : ∃ P : M.X →ₗ[W] M.X,
    (∀ x n, ∃ y, M.V^[n] y = P x) ∧
    (∀ x, ∃ n, M.V^[n] (x - P x) = 0) := by
  obtain ⟨n,hc,hn⟩ := fitting_index M
  let P := (M.vImage n).projection _ hc
  have hnil (x : M.X) : M.V^[n] (x - P x) = 0 :=
    (mem_kernelFiltration_iff _ _ _).mp (Submodule.sub_projection_mem hc x)
  refine ⟨P, ?_, fun x => ⟨n,hnil x⟩⟩
  have hs (x : M.X) (hx : x ∈ M.vImage n) : ∃ z ∈ M.vImage n, M.V z = x := by
    obtain ⟨y,rfl⟩ := (mem_vImage _ _).mp hx
    have he : M.V^[n] y = M.V^[n] (P y) := by
      have hd (m : ℕ) : M.V^[m] (y - P y) = M.V^[m] y - M.V^[m] (P y) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [iterate_succ_apply', ih, map_sub]
      exact sub_eq_zero.mp ((hd n).symm.trans (hnil y))
    have hp (m : ℕ) : M.V^[m] (P y) ∈ M.vImage n := by
      induction m with
      | zero => exact Submodule.projection_apply_mem hc y
      | succ m ih => rw [iterate_succ_apply']; exact vImage_V ih
    rw [he]
    cases n with
    | zero =>
      have hz := hn (P y)
      rw [pow_zero, one_smul] at hz
      exact ⟨0, Submodule.zero_mem _, (map_zero M.V).trans hz.symm⟩
    | succ m => exact ⟨_, hp m, (iterate_succ_apply' M.V m (P y)).symm⟩
  intro x m
  suffices ∃ y ∈ M.vImage n, M.V^[m] y = P x from this.imp fun _ h => h.2
  induction m with
  | zero => exact ⟨P x, Submodule.projection_apply_mem hc x, rfl⟩
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,rfl⟩ := hs y hy
    exact ⟨z,hz,he⟩

/-- The projection onto the stable image along the Verschiebung torsion. -/
def vProjection : M.X →ₗ[W] M.X := M.exists_projection.choose

theorem vProjection_divisible (x : M.X) (n : ℕ) : ∃ y, M.V^[n] y = M.vProjection x :=
  M.exists_projection.choose_spec.1 x n

theorem sub_vProjection_nil (x : M.X) : ∃ n, M.V^[n] (x - M.vProjection x) = 0 :=
  M.exists_projection.choose_spec.2 x

theorem vProjection_nilF (x : M.X) : ∃ n, M.F^[n] (M.vProjection x) = 0 := by
  obtain ⟨n,hn⟩ := M.killed
  obtain ⟨y,hy⟩ := M.vProjection_divisible x n
  exact ⟨n, by rw [← hy, iterate_F_V, hn]⟩

private theorem vProjection_unique (x y : M.X) (hy : ∀ n, ∃ z, M.V^[n] z = y)
    (hx : ∃ n, M.V^[n] (x-y) = 0) : M.vProjection x = y := by
  obtain ⟨a,ha⟩ := M.sub_vProjection_nil x
  obtain ⟨b,hb⟩ := hx
  obtain ⟨hN,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp M.finiteLength
  have mono : Monotone (kernelFiltration M.V) := by
    apply monotone_nat_of_le_succ
    intro i u hu
    rw [mem_kernelFiltration_iff,iterate_succ_apply', (mem_kernelFiltration_iff _ _ _).mp hu,
      map_zero]
  obtain ⟨c,hc : ∀ m ≥ c, kernelFiltration M.V c = kernelFiltration M.V m⟩ :=
    monotone_stabilizes_iff_noetherian.mpr hN ⟨_,mono⟩
  have hi : M.vProjection x - y ∈ M.vImage c := (M.vImage c).sub_mem
    ((mem_vImage _ _).mpr (M.vProjection_divisible x c)) ((mem_vImage _ _).mpr (hy c))
  have hk : M.vProjection x - y ∈ kernelFiltration M.V (a+b) := by
    rw [show M.vProjection x - y = (x-y) - (x-M.vProjection x) by abel]
    exact Submodule.sub_mem _ (mono (Nat.le_add_left b a) ((mem_kernelFiltration_iff _ _ _).mpr hb))
      (mono (Nat.le_add_right a b) ((mem_kernelFiltration_iff _ _ _).mpr ha))
  obtain ⟨z,hz⟩ := (mem_vImage _ _).mp hi
  rw [← hz,mem_kernelFiltration_iff,← iterate_add_apply] at hk
  apply sub_eq_zero.mp
  rw [← hz, ← mem_kernelFiltration_iff, hc (a+b+c) (by omega), mem_kernelFiltration_iff]
  exact hk

theorem vProjection_of_nil (x : M.X) (hx : ∃ n, M.V^[n] x = 0) : M.vProjection x = 0 :=
  M.vProjection_unique x 0 (fun n => ⟨0, iterate_fixed (map_zero M.V) n⟩) (by rwa [sub_zero])

theorem vProjection_idem (x : M.X) : M.vProjection (M.vProjection x) = M.vProjection x :=
  M.vProjection_unique _ _ (M.vProjection_divisible x) ⟨0, sub_self _⟩

variable {M} {N : FiniteDieudonneModule p k}
theorem vProjection_natural (f : M.X →+ N.X) (hf : Semiconj f M.V N.V) (x : M.X) :
    N.vProjection (f x) = f (M.vProjection x) := by
  apply N.vProjection_unique
  · intro n
    obtain ⟨y,hy⟩ := M.vProjection_divisible x n
    exact ⟨f y, by rw [← hf.iterate_right n y,hy]⟩
  · obtain ⟨n,hn⟩ := M.sub_vProjection_nil x
    exact ⟨n,by rw [← map_sub, ← hf.iterate_right n,hn,map_zero]⟩

theorem vProjection_F (x : M.X) : M.vProjection (M.F x) = M.F (M.vProjection x) :=
  vProjection_natural (M := M) (N := M) M.F.toAddMonoidHom (fun z => (M.FV z).trans (M.VF z).symm) x

theorem vProjection_V (x : M.X) : M.vProjection (M.V x) = M.V (M.vProjection x) :=
  vProjection_natural (M := M) (N := M) M.V.toAddMonoidHom (fun _ => rfl) x

end Langlands.FiniteDieudonneModule

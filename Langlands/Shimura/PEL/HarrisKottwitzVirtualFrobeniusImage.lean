import Langlands.Geometry.FormalGroup.DieudonneTowerHom
import Mathlib.RingTheory.Nakayama

/-! # Detecting the Frobenius image on a single finite level -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "J" => Ideal.span {(p : W)}

variable (M : DieudonneModule p k)

private theorem smul_image (r : ℕ) (a : W) (x : M.X) : ∃ y, M.F^[r] y = a • M.F^[r] x := by
  induction r generalizing a with
  | zero => exact ⟨_, rfl⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := (WittVector.frobeniusEquiv p k).surjective a
    obtain ⟨y, hy⟩ := ih b
    refine ⟨y, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hy, map_smulₛₗ]
    exact congrArg (· • _) hb

/-- Image of the iterated semilinear Frobenius over the Witt ring. -/
def frobeniusImage (r : ℕ) : Submodule W M.X where
  carrier := Set.range (M.F^[r])
  zero_mem' := ⟨0, Function.iterate_fixed (map_zero M.F) r⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x+y, ?_⟩
    induction r with
    | zero => rfl
    | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact smul_image M r a x

theorem pow_mem_image (r : ℕ) (x : M.X) : (p : W) ^ r • x ∈ frobeniusImage M r := by
  refine ⟨M.V^[r] x, ?_⟩
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, map_smulₛₗ,
      map_pow, map_natCast, M.FV, ← mul_smul, pow_succ]

variable (A : DieudonneSystem p k)

/-- The kernel at level `r+1` is contained in the maximal ideal times the
image of the `r`-th Frobenius. -/
theorem ker_ev_le (r : ℕ) : LinearMap.ker (A.ev (r+1)) ≤
    (J) • frobeniusImage A.limit r := by
  intro x hx
  obtain ⟨y, rfl⟩ := (A.ev_eq_zero_iff _ _).mp (LinearMap.mem_ker.mp hx)
  rw [pow_succ', mul_smul]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) (pow_mem_image A.limit r y)

theorem image_eq_of_ev (r : ℕ) (N : Submodule W A.limit.X)
    (h : A.ev (r+1) '' Set.range (A.limit.F^[r]) = A.ev (r+1) '' (N : Set A.limit.X)) :
    frobeniusImage A.limit r = N := by
  let P := frobeniusImage A.limit r
  let Q : Submodule W A.limit.X := (J) • P
  have hJ : (J) ≤ Ideal.jacobson ⊥ := by
    rw [← (WittVector.irreducible p (k := k)).maximalIdeal_eq]
    exact IsLocalRing.maximalIdeal_le_jacobson _
  have he (x y : A.limit.X) (heq : A.ev (r+1) x = A.ev (r+1) y) : Q.mkQ x = Q.mkQ y := by
    rw [← LinearMap.sub_mem_ker_iff, Submodule.ker_mkQ]
    exact ker_ev_le A r (LinearMap.sub_mem_ker_iff.mpr heq)
  apply Submodule.eq_of_map_mkQ_eq_map_mkQ_of_le_jacobson_bot (IsNoetherian.noetherian P) hJ
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := h.le (Set.mem_image_of_mem _ hx)
    exact ⟨y, hy, he y x heq⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, heq⟩ := h.ge (Set.mem_image_of_mem _ hy)
    exact ⟨x, hx, he x y heq⟩

open FiniteDieudonneRealization

/-- For a tower morphism, comparison of images at level `r+1` suffices to
identify the integral image on the full Dieudonné module. -/
theorem pull_range (D : FiniteDieudonneRealization p k)
    {G H : PDivisibleGroup (CommRingCat.of k) p} (f : G ⟶ H) (r : ℕ)
    (h : Set.range ((D.obj (level G (r+1))).F^[r]) =
      Set.range (D.mapHom (level G (r+1)) (level H (r+1)) (f.app (r+1))).val) :
    Set.range ((D.system G).limit.F^[r]) = Set.range (D.pull f).val := by
  let A := D.system G
  let B := D.system H
  have hev (x : A.limit.X) (m : ℕ) : A.ev (r+1) (A.limit.F^[m] x) =
      (A.M (r+1)).F^[m] (A.ev (r+1) x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', A.ev_F, ih, Function.iterate_succ_apply']
  change (frobeniusImage A.limit r : Set A.limit.X) = (LinearMap.range (D.pull f).val : Set A.limit.X)
  apply congrArg SetLike.coe
  apply image_eq_of_ev
  change A.ev (r+1) '' Set.range _ = A.ev (r+1) '' Set.range (D.pull f).val
  rw [← Set.range_comp, ← Set.range_comp, show A.ev (r+1) ∘ A.limit.F^[r] =
    (A.M (r+1)).F^[r] ∘ A.ev (r+1) from funext (fun x => hev x r),
    (A.ev_surjective _).range_comp]
  rw [show A.ev (r+1) ∘ (D.pull f).val = (D.mapHom (level G (r+1)) (level H (r+1))
    (f.app (r+1))).val ∘ B.ev (r+1) from rfl, (B.ev_surjective _).range_comp]
  exact h

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

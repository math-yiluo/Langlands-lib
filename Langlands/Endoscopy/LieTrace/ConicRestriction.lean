import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.Endoscopy.Tempered.HoweGermProof
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Finite restriction and generalized eigenvectors of dilation -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicGerm
open Filter Module
open scoped _root_.Topology

variable {X U : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup U] [Module ℂ U]

/-- Kernel of the sequence of forms modulo eventually zero sequences. -/
def tailKernel (P : ℕ → Dual ℂ X) : Submodule ℂ X where
  carrier := {x | ∀ᶠ n in atTop, P n x = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' {x y} hx hy := (hx.and hy).mono fun n h => by rw [map_add, h.1, h.2, add_zero]
  smul_mem' a x hx := hx.mono fun n h => by rw [map_smul, h, smul_zero]

theorem tailKernel_shift (P : ℕ → Dual ℂ X) (B : End ℂ X)
    (hB : ∀ n x, P n (B x) = P (n + 1) x) (x : X) :
    B x ∈ tailKernel P ↔ x ∈ tailKernel P := by
  change (∀ᶠ n in atTop, P n (B x) = 0) ↔ ∀ᶠ n in atTop, P n x = 0
  simp only [hB, eventually_atTop]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, fun m hm => ?_⟩
    simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hn (m - 1) (by omega)
  · rintro ⟨n, hn⟩
    exact ⟨n, fun m hm => hn (m + 1) (by omega)⟩

/-- A stable, finite-dimensional part of an injective action contains all
vectors if it contains a tail of every forward orbit. -/
private theorem finite_of_orbits (T : End ℂ X) (hi : Function.Injective T)
    (L : Submodule ℂ X) [FiniteDimensional ℂ L]
    (hL : ∀ x, ∀ᶠ n : ℕ in atTop, (T ^ n) x ∈ L) : FiniteDimensional ℂ X := by
  let Z := ⨅ n : ℕ, L.comap (T ^ n)
  have hz (x : X) : x ∈ Z ↔ ∀ n : ℕ, (T ^ n) x ∈ L := Submodule.mem_iInf _
  have hle : Z ≤ L := fun x hx => by simpa using (hz x).mp hx 0
  let : FiniteDimensional ℂ Z := FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)
  have ht : ∀ x ∈ Z, T x ∈ Z := by
    intro x hx
    apply (hz _).mpr
    intro n
    simpa only [pow_succ, Module.End.mul_apply] using (hz x).mp hx (n + 1)
  have hback (x : X) (hx : T x ∈ Z) : x ∈ Z := by
    have hs : Function.Surjective (T.restrict ht) := LinearMap.surjective_of_injective
      fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
    obtain ⟨y, hy⟩ := hs ⟨T x, hx⟩
    have he : (y : X) = x := hi (congrArg Subtype.val hy)
    exact he ▸ y.property
  apply FiniteDimensional.of_surjective Z.subtype
  intro x
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hL x)
  have hxn : (T ^ n) x ∈ Z := by
    apply (hz _).mpr
    intro m
    simpa only [pow_add, Module.End.mul_apply] using hn (m + n) (by omega)
  have hstep (k : ℕ) (hk : (T ^ k) x ∈ Z) : x ∈ Z := by
    induction k with
    | zero => simpa using hk
    | succ k ih => exact ih (hback _ (by simpa only [pow_succ', Module.End.mul_apply] using hk))
  exact ⟨⟨x, hstep n hxn⟩, rfl⟩

variable (P : ℕ → Dual ℂ X) (J : U →ₗ[ℂ] X) (W : Submodule ℂ (Dual ℂ U))
  [FiniteDimensional ℂ W]

private theorem finite_level (hw : ∀ᶠ n in atTop, (P n).comp J ∈ W) :
    FiniteDimensional ℂ (LinearMap.range ((tailKernel P).mkQ.comp J)) := by
  let L := (tailKernel P).mkQ.comp J
  let M : U →ₗ[ℂ] Dual ℂ W := W.subtype.dualMap.comp (Dual.eval ℂ U)
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  apply FiniteDimensional.of_injective (M.comp g)
  intro a b hab
  have h : J (g a - g b) ∈ tailKernel P := by
    change ∀ᶠ n in atTop, P n (J (g a - g b)) = 0
    filter_upwards [hw] with n hn
    have he : P n (J (g a)) = P n (J (g b)) := LinearMap.congr_fun hab ⟨_, hn⟩
    rw [map_sub, map_sub, he, sub_self]
  have hz : L (g a - g b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  have he : L.rangeRestrict (g a) = L.rangeRestrict (g b) :=
    Subtype.ext (sub_eq_zero.mp ((map_sub L _ _).symm.trans hz))
  simpa only [← LinearMap.comp_apply, hg, LinearMap.id_apply] using he

theorem finite_tail (hw : ∀ᶠ n in atTop, (P n).comp J ∈ W) (B : End ℂ X)
    (hB : ∀ n x, P n (B x) = P (n + 1) x)
    (hJ : ∀ x, ∀ᶠ n : ℕ in atTop, (B ^ n) x ∈ LinearMap.range J) :
    FiniteDimensional ℂ (tailKernel P).dualAnnihilator := by
  let E := tailKernel P
  let T := E.mapQ E B (fun x hx => (tailKernel_shift P B hB x).mpr hx)
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro a ha
    obtain ⟨x, rfl⟩ := E.mkQ_surjective a
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((tailKernel_shift P B hB x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp ha))
  let := finite_level P J W hw
  have hq : FiniteDimensional ℂ (X ⧸ E) := by
    apply finite_of_orbits T hi (LinearMap.range (E.mkQ.comp J))
    intro a
    obtain ⟨x, rfl⟩ := E.mkQ_surjective a
    filter_upwards [hJ x] with n hn
    obtain ⟨u, hu⟩ := hn
    refine ⟨u, ?_⟩
    rw [LinearMap.comp_apply, hu]
    clear u hu
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' T, Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have he : E.dualAnnihilator = LinearMap.range E.mkQ.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.ker_mkQ]
  change FiniteDimensional ℂ E.dualAnnihilator
  rw [he]
  infer_instance

theorem match_tail (hw : ∀ᶠ n in atTop, (P n).comp J ∈ W) :
    ∃ n : ℕ, ∃ d ∈ (tailKernel P).dualAnnihilator, ∀ u, d (J u) = P n (J u) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hw
  let r (n : ℕ) : W := ⟨_, hm (n + m) (by omega)⟩
  let L := (tailKernel P).mkQ.comp J
  have h (u : U) (hu : u ∈ LinearMap.ker L) : ∀ᶠ n in atTop, (r n).val u = 0 := by
    have he : ∀ᶠ n in atTop, P n (J u) = 0 :=
      show J u ∈ tailKernel P from (Submodule.Quotient.mk_eq_zero _).mp hu
    exact (tendsto_add_atTop_nat m).eventually he
  obtain ⟨n, hn⟩ := (Tempered.HoweGerm.simultaneous W r (fun u => u ∈ LinearMap.ker L) h).exists
  have hh : (r n).val ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact hn
  obtain ⟨d, hd⟩ := hh
  refine ⟨n + m, d.comp (tailKernel P).mkQ, ?_, fun u => LinearMap.congr_fun hd u⟩
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]

/-- Propagate membership in a subspace along generalized eigenvectors.
For large multipliers it suffices to exclude nonzero eigenvectors. -/
theorem spectral_le (V Z : Submodule ℂ X) [FiniteDimensional ℂ V]
    (T : End ℂ X) (ht : ∀ x ∈ V, T x ∈ V) (r : ℝ)
    (hsmall : ∀ c : ℂ, ‖c‖ ≤ r → ∀ x ∈ V, T x - c • x ∈ Z → x ∈ Z)
    (hbig : ∀ c : ℂ, r < ‖c‖ → ∀ x ∈ V, T x = c • x → x = 0) : V ≤ Z := by
  let A : End ℂ V := T.restrict ht
  suffices h : (⊤ : Submodule ℂ V) ≤ Z.comap V.subtype from
    fun x hx => h (show (⟨x, hx⟩ : V) ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  rw [← A.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun c x hx => ?_
  obtain ⟨k, hk⟩ := (A.mem_maxGenEigenspace c x).mp hx
  clear hx
  rcases le_or_gt ‖c‖ r with hc | hc
  · induction k generalizing x with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hk
      rw [hk]
      exact Submodule.zero_mem _
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply] at hk
      exact hsmall c hc x x.property (ih _ hk)
  · have hinj : Function.Injective (A - c • (1 : End ℂ V)) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      exact Subtype.ext (hbig c hc y y.property (sub_eq_zero.mp
        (show T y - c • (y : X) = 0 from congrArg Subtype.val (LinearMap.mem_ker.mp hy))))
    have he : x = 0 := by
      induction k generalizing x with
      | zero => simpa using hk
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply] at hk
        exact hinj ((ih _ hk).trans (map_zero _).symm)
    rw [he]
    exact Submodule.zero_mem _

end Langlands.Endoscopy.LieTrace.ConicGerm

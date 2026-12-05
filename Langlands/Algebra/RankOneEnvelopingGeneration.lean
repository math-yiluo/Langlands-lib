import Langlands.Representation.Archimedean.EnvelopingInduction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation from a rank-one Iwasawa sum -/

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

open UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The module over the enveloping algebra induced by a Lie representation. -/
abbrev representationModule (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Module (U L) V :=
  Module.compHom V (lift ℂ π).toRingHom

/-- Lie stability implies stability under the induced enveloping algebra action. -/
def representationSubmodule (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (T : Submodule ℂ V)
    (hT : ∀ X : L, ∀ v ∈ T, π X v ∈ T) :
    letI := representationModule π
    Submodule (U L) V := by
  letI := representationModule π
  refine { carrier := T, add_mem' := T.add_mem, zero_mem' := T.zero_mem, smul_mem' := ?_ }
  intro u v hv
  change lift ℂ π u v ∈ T
  induction u using envInduction generalizing v with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact T.smul_mem c hv
  | ι X =>
    rw [lift_ι_apply]
    exact hT X v hv
  | mul u u' hu hu' =>
    rw [map_mul, Module.End.mul_apply]
    exact hu (hu' hv)
  | add u u' hu hu' =>
    rw [map_add, LinearMap.add_apply]
    exact T.add_mem (hu hv) (hu' hv)

variable (N K : LieSubalgebra ℂ L)

/-- The span of linear terms and quadratic terms with a positive factor on the left or a
compact factor on the right. -/
def rankOneQuadraticRemainder : Submodule ℂ (U L) :=
  Submodule.span ℂ
    (Set.range (ι ℂ : L → U L) ∪
      Set.range (fun p : N × L => ι ℂ (p.1 : L) * ι ℂ p.2) ∪
      Set.range fun p : L × K => ι ℂ p.1 * ι ℂ (p.2 : L))

theorem generator_mem_rankOneQuadraticRemainder (X : L) :
    ι ℂ X ∈ rankOneQuadraticRemainder N K :=
  Submodule.subset_span (Or.inl (Or.inl ⟨X, rfl⟩))

theorem positive_mul_mem_rankOneQuadraticRemainder (X : N) (Y : L) :
    ι ℂ (X : L) * ι ℂ Y ∈ rankOneQuadraticRemainder N K :=
  Submodule.subset_span (Or.inl (Or.inr ⟨(X, Y), rfl⟩))

theorem mul_compact_mem_rankOneQuadraticRemainder (X : L) (Y : K) :
    ι ℂ X * ι ℂ (Y : L) ∈ rankOneQuadraticRemainder N K :=
  Submodule.subset_span (Or.inr ⟨(X, Y), rfl⟩)

theorem reverse_mul_mem_rankOneQuadraticRemainder {X Y : L}
    (h : ι ℂ X * ι ℂ Y ∈ rankOneQuadraticRemainder N K) :
    ι ℂ Y * ι ℂ X ∈ rankOneQuadraticRemainder N K := by
  have heq : ι ℂ Y * ι ℂ X = ι ℂ X * ι ℂ Y + ι ℂ ⁅Y, X⁆ := by
    rw [LieHom.map_lie, Ring.lie_def]
    abel
  rw [heq]
  exact (rankOneQuadraticRemainder N K).add_mem h
    (generator_mem_rankOneQuadraticRemainder N K _)

variable (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem action_commute (X Y : L) (v : V) :
    π X (π Y v) = π Y (π X v) + π ⁅X, Y⁆ v := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply]
  abel

/-- A finite-dimensional compact-stable generator space and one quadratic relation in the
split direction imply finite generation over the positive enveloping algebra. -/
theorem moduleFinite_of_rankOne_decomposition (H : L) (F : Submodule ℂ V)
    [FiniteDimensional ℂ F] (hF : ∀ X : K, ∀ v ∈ F, π X v ∈ F)
    (hgen : ∀ T : Submodule ℂ V, F ≤ T →
      (∀ X : L, ∀ v ∈ T, π X v ∈ T) → T = ⊤)
    (hsplit : ∀ X : L, ∃ (Y : N) (c : ℂ) (Z : K), X = (Y : L) + c • H + (Z : L))
    (hHN : ∀ X : N, ⁅H, (X : L)⁆ ∈ N)
    (C : U L) (q c : ℂ) (hq : q ≠ 0)
    (hquad : C - q • (ι ℂ H * ι ℂ H) ∈ rankOneQuadraticRemainder N K)
    (hC : lift ℂ π C = c • 1) :
    letI := representationModule (π.comp N.incl)
    Module.Finite (U N) V := by
  let _ := representationModule (π.comp N.incl)
  have hs (r : ℂ) (v : V) : (algebraMap ℂ (U N) r) • v = r • v := by
    change lift ℂ (π.comp N.incl) (algebraMap ℂ (U N) r) v = _
    rw [AlgHom.commutes]
    rfl
  let _ : IsScalarTower ℂ (U N) V := IsScalarTower.of_algebraMap_smul hs
  let A := F ⊔ F.map (π H)
  have hFfg : F.FG := (Submodule.fg_iff_finiteDimensional F).mpr inferInstance
  have hAfg : A.FG := hFfg.sup (hFfg.map (π H))
  obtain ⟨m, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hAfg
  let S := Submodule.span (U N) (Set.range b)
  let W := S.restrictScalars ℂ
  have hAW : A ≤ W := by
    rw [← hb, Submodule.span_le]
    exact fun _ hx => Submodule.subset_span hx
  have hFW : F ≤ W := le_trans le_sup_left hAW
  have hHFW (v : V) (hv : v ∈ F) : π H v ∈ W :=
    hAW ((le_sup_right : F.map (π H) ≤ A) ⟨v, hv, rfl⟩)
  have hNW (X : N) (v : V) (hv : v ∈ W) : π X v ∈ W := by
    have h := S.smul_mem (ι ℂ X) (show v ∈ S from hv)
    change lift ℂ (π.comp N.incl) (ι ℂ X) v ∈ S at h
    rw [lift_ι_apply] at h
    exact h
  have hclosure (T : Submodule ℂ V) (hAT : A ≤ T)
      (hNT : ∀ X : N, ∀ v ∈ T, π X v ∈ T) : W ≤ T := by
    change S ≤ representationSubmodule (π.comp N.incl) T hNT
    rw [Submodule.span_le]
    intro v hv
    exact hAT (hb ▸ Submodule.subset_span hv)
  have hLF (X : L) (v : V) (hv : v ∈ F) : π X v ∈ W := by
    obtain ⟨Y, r, Z, rfl⟩ := hsplit X
    rw [map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    exact W.add_mem (W.add_mem (hNW Y v (hFW hv)) (W.smul_mem r (hHFW v hv)))
      (hFW (hF Z v hv))
  have hrem (u : U L) (hu : u ∈ rankOneQuadraticRemainder N K) (v : V) (hv : v ∈ F) :
      lift ℂ π u v ∈ W := by
    have hlinear : rankOneQuadraticRemainder N K ≤ W.comap
        ((LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ π).toLinearMap) := by
      rw [rankOneQuadraticRemainder, Submodule.span_le]
      rintro _ ((⟨X, rfl⟩ | ⟨⟨X, Y⟩, rfl⟩) | ⟨⟨X, Y⟩, rfl⟩)
      · change lift ℂ π (ι ℂ X) v ∈ W
        simpa only [lift_ι_apply] using hLF X v hv
      · change lift ℂ π (ι ℂ (X : L) * ι ℂ Y) v ∈ W
        simpa only [map_mul, lift_ι_apply, Module.End.mul_apply] using hNW X _ (hLF Y v hv)
      · change lift ℂ π (ι ℂ X * ι ℂ (Y : L)) v ∈ W
        simpa only [map_mul, lift_ι_apply, Module.End.mul_apply] using hLF X _ (hF Y v hv)
    exact hlinear hu
  have hHH (v : V) (hv : v ∈ F) : π H (π H v) ∈ W := by
    have h := hrem _ hquad v hv
    rw [map_sub, map_smul, map_mul, lift_ι_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, hC, LinearMap.smul_apply, Module.End.one_apply] at h
    have hqv : q • π H (π H v) ∈ W := by
      simpa using W.sub_mem (W.smul_mem c (hFW hv)) h
    exact (W.smul_mem_iff hq).mp hqv
  have hHW (v : V) (hv : v ∈ W) : π H v ∈ W := by
    let T := W ⊓ W.comap (π H)
    have hAT : A ≤ T := by
      apply sup_le
      · exact fun v hv => ⟨hFW hv, hHFW v hv⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨hHFW v hv, hHH v hv⟩
    have hNT (X : N) (v : V) (hv : v ∈ T) : π X v ∈ T := by
      refine ⟨hNW X v hv.1, ?_⟩
      change π H (π X v) ∈ W
      rw [action_commute]
      exact W.add_mem (hNW X _ hv.2) (hNW ⟨_, hHN X⟩ v hv.1)
    exact (hclosure T hAT hNT hv).2
  have hKW (X : K) (v : V) (hv : v ∈ W) : π X v ∈ W := by
    let T := W ⊓ ⨅ X : K, W.comap (π X)
    have hT (v : V) : v ∈ T ↔ v ∈ W ∧ ∀ X : K, π X v ∈ W := by simp [T]
    have hAT : A ≤ T := by
      apply sup_le
      · exact fun v hv => (hT v).mpr ⟨hFW hv, fun Y => hFW (hF Y v hv)⟩
      · rintro _ ⟨v, hv, rfl⟩
        refine (hT _).mpr ⟨hHFW v hv, fun Y => ?_⟩
        rw [action_commute]
        exact W.add_mem (hHFW _ (hF Y v hv)) (hLF _ v hv)
    have hNT (X : N) (v : V) (hv : v ∈ T) : π X v ∈ T := by
      obtain ⟨hv, hvK⟩ := (hT v).mp hv
      refine (hT _).mpr ⟨hNW X v hv, fun Y => ?_⟩
      rw [action_commute]
      refine W.add_mem (hNW X _ (hvK Y)) ?_
      obtain ⟨P, r, Q, hPQ⟩ := hsplit ⁅(Y : L), (X : L)⁆
      rw [hPQ, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply]
      exact W.add_mem (W.add_mem (hNW P v hv) (W.smul_mem r (hHW v hv))) (hvK Q)
    exact ((hT v).mp (hclosure T hAT hNT hv)).2 X
  have hW : W = ⊤ := hgen W hFW (by
    rintro X v hv
    obtain ⟨Y, r, Z, rfl⟩ := hsplit X
    rw [map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply]
    exact W.add_mem (W.add_mem (hNW Y v hv) (W.smul_mem r (hHW v hv))) (hKW Z v hv))
  have hS : S = ⊤ := Submodule.eq_top_iff'.mpr fun v => by
    change v ∈ W
    rw [hW]
    exact Submodule.mem_top
  exact Module.Finite.of_fg_top
    (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m, b, hS⟩)

end Langlands.Algebra.UniversalEnveloping

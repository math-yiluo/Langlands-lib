import Langlands.Stabilization.Local.Archimedean.HarishChandraShiftedMap
import Langlands.Algebra.PolynomialFamilies

/-! # Polynomial preimages under the maps `Γ_C`

For a subspace `Q` of `𝔤` which together with `𝔥` spans `𝔤`, and an endomorphism `C` of `Q`,
let `Γ_C : Sym(Q) ⊗ Sym(𝔥) → U(𝔤)` be the map attached to the operators `R_y - ad_{C y}`.
Every `V ∈ U(𝔤)` has a preimage `u(C)` under `Γ_C` which depends polynomially on `C`. -/

noncomputable section

set_option autoImplicit false

open TensorProduct Langlands.Algebra Langlands.Algebra.UniversalEnveloping

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ (L := L)
local notation "UF" => degreeFiltration ℂ L

variable (H : LieSubalgebra ℂ L) (Q : Submodule ℂ L)

/-- The map `Γ_C : Sym(Q) ⊗ Sym(𝔥) → U(𝔤)` attached to the operators `R_y - ad_{C y}`. -/
abbrev hcFamilyMap (C : Module.End ℂ Q) :
    symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  hcSymMapOf H Q (hcOperator Q (Q.subtype ∘ₗ C))

theorem hcOperator_comp_eq (C : Module.End ℂ Q) (y : Q) :
    hcOperator Q (Q.subtype ∘ₗ C) y = hcOperator Q 0 y -
      ((LinearMap.mul ℂ U - (LinearMap.mul ℂ U).flip) ∘ₗ (ιU).toLinearMap ∘ₗ Q.subtype)
        (C y) := by
  ext u
  simp [hcOperator]

variable [FiniteDimensional ℂ L]

theorem hcOperator_mem_polyFamilies (y : Q) :
    (fun C : Module.End ℂ Q => hcOperator Q (Q.subtype ∘ₗ C) y) ∈
      polyFamilies ℂ (Module.End ℂ Q) (Module.End ℂ U) := by
  simp_rw [hcOperator_comp_eq]
  refine Submodule.sub_mem _ (const_mem_polyFamilies _) ?_
  exact comp_mem_polyFamilies _ (linearMap_mem_polyFamilies (LinearMap.applyₗ y))

theorem lift_hcOperator_mem_polyFamilies (t : TensorAlgebra ℂ Q) :
    (fun C : Module.End ℂ Q => TensorAlgebra.lift ℂ (hcOperator Q (Q.subtype ∘ₗ C)) t) ∈
      polyFamilies ℂ (Module.End ℂ Q) (Module.End ℂ U) := by
  induction t using TensorAlgebra.induction with
  | algebraMap r => simpa using const_mem_polyFamilies (algebraMap ℂ (Module.End ℂ U) r)
  | ι y => simpa using hcOperator_mem_polyFamilies Q y
  | mul a b ha hb => simpa using bilin_mem_polyFamilies (LinearMap.mul ℂ _) ha hb
  | add a b ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext C
    simp

theorem hcFamilyMap_mem_polyFamilies (s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H) :
    (fun C => hcFamilyMap H Q C s) ∈ polyFamilies ℂ (Module.End ℂ Q) U := by
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    simp only [hcFamilyMap, hcSymMapOf, LinearMap.coe_comp, Function.comp_apply,
      TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_coe, id_eq, hcMapOf_tmul]
    exact comp_mem_polyFamilies (LinearMap.applyₗ (cartanEnveloping H m))
      (lift_hcOperator_mem_polyFamilies Q (t : TensorAlgebra ℂ Q))
  | add a b ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext C
    simp

theorem hcFamilyMap_apply_mem_polyFamilies {u : Module.End ℂ Q →
      symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H}
    (hu : u ∈ polyFamilies ℂ (Module.End ℂ Q) _) :
    (fun C => hcFamilyMap H Q C (u C)) ∈ polyFamilies ℂ (Module.End ℂ Q) U := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, hp, s, rfl⟩ := hf
    simpa using polySmul_mem_polyFamilies hp (hcFamilyMap_mem_polyFamilies H Q s)
  | zero => convert (polyFamilies ℂ (Module.End ℂ Q) U).zero_mem using 1; funext C; simp
  | add f g _ _ hf hg =>
    convert Submodule.add_mem _ hf hg using 1; funext C; simp
  | smul c f _ hf =>
    convert Submodule.smul_mem _ c hf using 1; funext C; simp

omit [FiniteDimensional ℂ L] in
theorem cartanEnveloping_one : cartanEnveloping H 1 = 1 := by
  simp [cartanEnveloping]

omit [FiniteDimensional ℂ L] in
theorem degreeFiltration_zero_le_map :
    UF 0 ≤ (boundedSym H Q 0).map (hcSymMapOf H Q (hcOperator Q 0)) ⊔ ⊥ := by
  intro x hx
  rw [degreeFiltration_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
  refine Submodule.mem_sup_left ⟨r • (symPow Q 0 0 ⊗ₜ 1), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, [], by simp, by simp⟩)
  · simp [hcSymMapOf_symPow_tmul, cartanEnveloping_one, Algebra.algebraMap_eq_smul_one]

omit [FiniteDimensional ℂ L] in
theorem hcSymMapOf_eq_of_mem_boundedSym_zero (B : Q →ₗ[ℂ] L)
    {s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H} (hs : s ∈ boundedSym H Q 0) :
    hcSymMapOf H Q (hcOperator Q B) s = hcSymMapOf H Q (hcOperator Q 0) s := by
  suffices boundedSym H Q 0 ≤
      LinearMap.ker (hcSymMapOf H Q (hcOperator Q B) - hcSymMapOf H Q (hcOperator Q 0)) by
    have := this hs
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, p, l, hl, rfl⟩
  obtain rfl : p = 0 := by omega
  simp [hcSymMapOf_symPow_tmul]

omit [FiniteDimensional ℂ L] in
/-- Modulo a submodule `R` with `U_N ≤ Γ_0(boundedSym N) + R`, a polynomial family with values in
`U_N` is the image under `Γ_0` of a polynomial family with values in `boundedSym N`. -/
theorem exists_polyFamily_boundedSym {N : ℕ} {R : Submodule ℂ U}
    (hR : UF N ≤ (boundedSym H Q N).map (hcSymMapOf H Q (hcOperator Q 0)) ⊔ R)
    {v : Module.End ℂ Q → UF N} (hv : v ∈ polyFamilies ℂ (Module.End ℂ Q) (UF N)) :
    ∃ s ∈ polyFamilies ℂ (Module.End ℂ Q) (symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H),
      (∀ C, s C ∈ boundedSym H Q N) ∧
        ∀ C, (v C : U) - hcSymMapOf H Q (hcOperator Q 0) (s C) ∈ R := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, hp, w, rfl⟩ := hf
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, r, hr, hw⟩ := Submodule.mem_sup.mp (hR w.2)
    refine ⟨fun C => p C • s₀, smul_const_mem_polyFamilies hp s₀,
      fun C => Submodule.smul_mem _ _ hs₀, fun C => ?_⟩
    have : ((p C • w : UF N) : U) - hcSymMapOf H Q (hcOperator Q 0) (p C • s₀) = p C • r := by
      rw [Submodule.coe_smul, map_smul, ← smul_sub, ← hw, add_sub_cancel_left]
    rw [this]
    exact R.smul_mem _ hr
  | zero =>
    exact ⟨0, Submodule.zero_mem _, fun C => Submodule.zero_mem _, fun C => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨s, hs, hsN, hsR⟩ := hf
    obtain ⟨s', hs', hsN', hsR'⟩ := hg
    refine ⟨s + s', Submodule.add_mem _ hs hs', fun C => Submodule.add_mem _ (hsN C) (hsN' C),
      fun C => ?_⟩
    have := R.add_mem (hsR C) (hsR' C)
    convert this using 1
    simp only [Pi.add_apply, Submodule.coe_add, map_add]
    abel
  | smul c f _ hf =>
    obtain ⟨s, hs, hsN, hsR⟩ := hf
    refine ⟨c • s, Submodule.smul_mem _ c hs, fun C => Submodule.smul_mem _ c (hsN C),
      fun C => ?_⟩
    have := R.smul_mem c (hsR C)
    convert this using 1
    simp [smul_sub]

/-- Polynomial families with values in `U_N` have polynomial preimages under the maps `Γ_C`. -/
theorem exists_polyFamily_preimage_of_mem
    (hspan : Submodule.span ℂ ((Q : Set L) ∪ (H : Set L)) = ⊤) (N : ℕ) :
    ∀ v ∈ polyFamilies ℂ (Module.End ℂ Q) U, (∀ C, v C ∈ UF N) →
      ∃ u ∈ polyFamilies ℂ (Module.End ℂ Q) (symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H),
        ∀ C, hcFamilyMap H Q C (u C) = v C := by
  induction N with
  | zero =>
    intro v hv hvN
    obtain ⟨v', hv', hvv'⟩ := exists_polyFamilies_subtype hv hvN
    obtain ⟨s, hs, hsN, hsR⟩ :=
      exists_polyFamily_boundedSym H Q (degreeFiltration_zero_le_map H Q) hv'
    refine ⟨s, hs, fun C => ?_⟩
    have h1 := hsR C
    rw [Submodule.mem_bot, sub_eq_zero, hvv'] at h1
    rw [hcFamilyMap, hcSymMapOf_eq_of_mem_boundedSym_zero H Q _ (hsN C), h1]
  | succ N ih =>
    intro v hv hvN
    obtain ⟨v', hv', hvv'⟩ := exists_polyFamilies_subtype hv hvN
    obtain ⟨s, hs, hsN, hsR⟩ :=
      exists_polyFamily_boundedSym H Q (degreeFiltration_le_map_sup H Q hspan (N + 1)) hv'
    have hr : (fun C => v C - hcFamilyMap H Q C (s C)) ∈
        polyFamilies ℂ (Module.End ℂ Q) U :=
      Submodule.sub_mem _ hv (hcFamilyMap_apply_mem_polyFamilies H Q hs)
    obtain ⟨u', hu', hu'v⟩ := ih _ hr (fun C => by
      have h1 := hsR C
      have h2 := hcSymMapOf_sub_mem H Q (Q.subtype ∘ₗ C) (hsN C)
      rw [hvv'] at h1
      rw [Nat.add_sub_cancel] at h1 h2
      have := Submodule.sub_mem _ h1 h2
      convert this using 1
      simp only [hcFamilyMap]
      abel)
    refine ⟨s + u', Submodule.add_mem _ hs hu', fun C => ?_⟩
    simp only [Pi.add_apply, map_add, hu'v C]
    abel

/-- Every `V ∈ U(𝔤)` has a preimage `u(C)` under `Γ_C` which depends polynomially on the
endomorphism `C` of `Q`. -/
theorem exists_polyFamily_preimage
    (hspan : Submodule.span ℂ ((Q : Set L) ∪ (H : Set L)) = ⊤) (V : U) :
    ∃ u ∈ polyFamilies ℂ (Module.End ℂ Q) (symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H),
      ∀ C, hcFamilyMap H Q C (u C) = V := by
  obtain ⟨N, hN⟩ := exists_mem_degreeFiltration ℂ L V
  exact exists_polyFamily_preimage_of_mem H Q hspan N (fun _ => V) (const_mem_polyFamilies V)
    (fun _ => hN)

end Langlands.Stabilization.Local.Archimedean

import Langlands.Representation.RealReductive.HighestWeightVermaTensorSplitting

/-! # Central retractions of highest weight tensor products -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive

open private center_sub_smul_mem_highestWeightTensorSpan from
  Langlands.Representation.RealReductive.HighestWeightTensorFiltration

attribute [local instance 100] LieRing.ofAssociativeRing
variable {L V W F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup F] [Module ℂ F] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- A central element with value one at `χ` maps the module into `T`. -/
def HasCentralImageIn (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ)
    (T : Submodule ℂ V) : Prop :=
  ∃ e : Z, χ e = 1 ∧ ∀ v, lift ℂ d (e : U) v ∈ T

/-- A central image bound gives a retraction onto an embedded module on
which the center acts by the specified character. -/
theorem HasCentralImageIn.splitting {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {d' : L →ₗ⁅ℂ⁆ Module.End ℂ W} {χ : Z →ₐ[ℂ] ℂ} {s : W →ₗ[ℂ] V}
    (h : HasCentralImageIn d χ (LinearMap.range s)) (hinj : Function.Injective s)
    (hs : ∀ Y w, s (d' Y w) = d Y (s w)) (hχ : ∀ e : Z, ∀ w, lift ℂ d' (e : U) w = χ e • w) :
    HasCentralLieSplitting d d' χ := by
  obtain ⟨e, he, hr⟩ := h
  let E := lift ℂ d (e : U)
  let t := LinearEquiv.ofInjective s hinj
  let p := t.symm.toLinearMap.comp (E.codRestrict _ hr)
  have heq (v : V) : s (p v) = lift ℂ d (e : U) v :=
    congrArg Subtype.val (t.apply_symm_apply ((E.codRestrict _ hr) v))
  refine ⟨p, s, e, he, ?_, hs, ?_, heq⟩
  · intro Y v
    apply hinj
    rw [heq, hs, heq, lift_center_commutes_lie]
  · intro w
    apply hinj
    rw [heq, ← envelopingAction_intertwine d' d s hs, hχ, he, one_smul]

/-- Separate all tensor generators except those already in the stable subspace. -/
private theorem exists_center_into_submodule
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (m : V) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dV h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dV Y m = 0)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (χ : Z →ₐ[ℂ] ℂ) (s : Finset I)
    (hs : ∀ i ∈ s, ∀ j, (η i X).re < (η j X).re → j ∈ s)
    (M : Submodule ℂ (V ⊗[ℂ] F)) (hM : ∀ Y v, v ∈ M → tensorLieAction dV dF Y v ∈ M)
    (hmatch : ∀ i, χ = B.highestWeightCharacter hab (ν + η i) → m ⊗ₜ[ℂ] b i ∈ M) :
    ∃ a : Z, χ a = 1 ∧ ∀ v ∈ highestWeightTensorSpan dV dF m b s,
      lift ℂ (tensorLieAction dV dF) (a : U) v ∈ M := by
  classical
  let d := tensorLieAction dV dF
  let S := highestWeightTensorSpan dV dF m b
  let g (i : I) := (η i X).re
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨1, map_one χ, by simp [highestWeightTensorSpan]⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s g hsne
    let r := s.erase i
    have hr (j : I) (hj : j ∈ r) (k : I) (hjk : g j < g k) : k ∈ r :=
      Finset.mem_erase.mpr ⟨fun hki => (hmin j (Finset.mem_of_mem_erase hj)).not_gt (hki ▸ hjk),
        hs j (Finset.mem_of_mem_erase hj) k hjk⟩
    have hiUpper (j : I) (hj : g i < g j) : j ∈ r :=
      Finset.mem_erase.mpr ⟨fun hji => hj.ne (congrArg g hji).symm, hs i hi j hj⟩
    obtain ⟨a, ha, hmem⟩ := ih r (Finset.erase_ssubset hi) hr
    by_cases hχ : χ = B.highestWeightCharacter hab (ν + η i)
    · refine ⟨a, ha, ?_⟩
      suffices h : S s ≤ M.comap (lift ℂ d (a : U)) from fun v hv => h hv
      refine iSup₂_le fun j hj => ?_
      by_cases hji : j = i
      · subst j
        have hle : cyclicLieSubmodule d (m ⊗ₜ[ℂ] b i) ≤ M :=
          cyclicLieSubmodule_le_of_stable d M (fun Y _ hy => hM Y _ hy) (hmatch i hχ)
        intro v hv
        exact cyclicLieSubmodule_le_of_stable d M (fun Y _ hy => hM Y _ hy) (hle hv) ⟨a, rfl⟩
      intro v hv
      exact hmem v (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
        (Finset.mem_erase.mpr ⟨hji, hj⟩) hv))
    obtain ⟨e, he, he0⟩ := exists_normalizedCentralDifference _ _ hχ
    let T := lift ℂ d (e : U)
    have hstable (Y : L) : (S r).comap T ≤ ((S r).comap T).comap (d Y) := by
      intro v hv
      change lift ℂ d (e : U) (d Y v) ∈ S r
      rw [lift_center_commutes_lie]
      exact highestWeightTensorSpan_stable dV dF m b r Y hv
    have hstep : S s ≤ (S r).comap T := by
      apply iSup₂_le
      intro j hj
      apply cyclicLieSubmodule_le_of_stable d _ hstable
      change T (m ⊗ₜ[ℂ] b j) ∈ S r
      by_cases hji : j = i
      · subst j
        have h := center_sub_smul_mem_highestWeightTensorSpan B hab dV dF m ν hm hkill
          b η hb i r hiUpper e
        rw [he0, zero_smul, sub_zero] at h
        exact h
      · have hv : m ⊗ₜ[ℂ] b j ∈ S r :=
          Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mpr ⟨hji, hj⟩)
            (mem_cyclicLieSubmodule d _))
        exact cyclicLieSubmodule_le_of_stable d _
          (highestWeightTensorSpan_stable dV dF m b r) hv ⟨e, rfl⟩
    refine ⟨a * e, by rw [map_mul, ha, he, one_mul], ?_⟩
    intro v hv
    change lift ℂ d ((a : U) * (e : U)) v ∈ M
    rw [map_mul, Module.End.mul_apply]
    exact hmem _ (hstep hv)

/-- The simple Verma module generated by the tensor of two highest vectors
is a central summand if its character occurs only at that basis index. -/
theorem hasCentralLieSplitting_of_highest_tensor [Fintype I]
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (m : V) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dV h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dV Y m = 0)
    (hc : cyclicLieSubmodule dV m = ⊤) (hm0 : m ≠ 0)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) (hi : ∀ Y ∈ positiveRootSubmodule H X, dF Y (b i) = 0)
    (ν' : H →ₗ[ℂ] ℂ) (he : ν' = ν + η i) (χ : Z →ₐ[ℂ] ℂ)
    (hne : ∀ j, χ = B.highestWeightCharacter hab (ν + η j) → j = i)
    (hirr : IsIrreducibleLieRepresentation (highestWeightVermaLieAction H X ν'))
    (hχ : ∀ e : Z, ∀ w, lift ℂ (highestWeightVermaLieAction H X ν') (e : U) w = χ e • w) :
    HasCentralLieSplitting (tensorLieAction dV dF) (highestWeightVermaLieAction H X ν') χ := by
  let d := tensorLieAction dV dF
  let x := m ⊗ₜ[ℂ] b i
  have hxk (Y : L) (hY : Y ∈ positiveRootSubmodule H X) : d Y x = 0 := by
    change dV Y m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF Y (b i) = 0
    rw [hkill Y hY, hi Y hY, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]
  have hxw (h : H) : d h x = ν' h • x := by
    change dV h m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF h (b i) = ν' h • (m ⊗ₜ[ℂ] b i)
    rw [hm, hb, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, he, LinearMap.add_apply, add_smul]
  let s := highestWeightVermaLift d x hxk hxw
  let d' := highestWeightVermaLieAction H X ν'
  let w := (vermaIdeal H X (-ν')).mkQ (1 : U)
  have hs (Y : L) (z) : s (d' Y z) = d Y (s z) := highestWeightVermaLift_lie _ _ _ _ Y z
  have hsw : s w = x := highestWeightVermaLift_unit _ _ _ _
  have hM : ∀ Y v, v ∈ LinearMap.range s → d Y v ∈ LinearMap.range s := by
    rintro Y _ ⟨z, rfl⟩
    exact ⟨_, hs Y z⟩
  have hinj : Function.Injective s := by
    apply LinearMap.ker_eq_bot.mp
    refine (hirr.2 (LinearMap.ker s) ?_).resolve_right ?_
    · intro Y z hz
      exact LinearMap.mem_ker.mpr ((hs Y z).trans (by rw [LinearMap.mem_ker.mp hz, map_zero]))
    intro ht
    have hx : m ⊗ₜ[ℂ] b i = 0 := hsw.symm.trans (LinearMap.mem_ker.mp (ht.symm ▸ Submodule.mem_top))
    have ht' := congrArg (TensorProduct.rid ℂ V ∘ (b.coord i).lTensor V) hx
    exact hm0 (by simpa using ht')
  refine HasCentralImageIn.splitting (s := s) ?_ hinj hs hχ
  obtain ⟨a, ha, hr⟩ := exists_center_into_submodule B hab dV dF m ν hm hkill b η hb χ
    Finset.univ (fun _ _ _ _ => Finset.mem_univ _) _ hM
    (fun j hj => ⟨w, by rw [hne j hj]; exact hsw⟩)
  rw [highestWeightTensorSpan_univ_of_cyclic dV dF m b hc] at hr
  exact ⟨a, ha, fun v => hr v Submodule.mem_top⟩

end Langlands.RealReductive

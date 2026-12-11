import Langlands.Algebra.HarishChandra.CyclicLocalNilpotence
import Langlands.Algebra.HarishChandra.HighestWeightVerma
import Langlands.Algebra.ParabolicCoinvariantAction
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Central operators on a highest-weight tensor product -/

noncomputable section

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- The enveloping span of the tensors of `m` with the selected basis vectors
of the second factor. -/
def highestWeightTensorSpan (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (m : V) (b : Module.Basis I ℂ F) (s : Finset I) :
    Submodule ℂ (V ⊗[ℂ] F) :=
  ⨆ i ∈ s, cyclicLieSubmodule (tensorLieAction dV dF) (m ⊗ₜ[ℂ] b i)

theorem highestWeightTensorSpan_stable (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (m : V) (b : Module.Basis I ℂ F) (s : Finset I) (Y : L) :
    highestWeightTensorSpan dV dF m b s ≤
      (highestWeightTensorSpan dV dF m b s).comap (tensorLieAction dV dF Y) := by
  apply iSup₂_le
  intro i hi y hy
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (cyclicLieSubmodule_stable (tensorLieAction dV dF) _ Y hy))

theorem highestWeightTensorSpan_univ_of_cyclic [Fintype I] (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (m : V) (b : Module.Basis I ℂ F)
    (hm : cyclicLieSubmodule dV m = ⊤) :
    highestWeightTensorSpan dV dF m b Finset.univ = ⊤ := by
  let S := highestWeightTensorSpan dV dF m b Finset.univ
  have hmf (f : F) : m ⊗ₜ[ℂ] f ∈ S := by
    have hspan : Submodule.span ℂ (Set.range b) ≤ S.comap (TensorProduct.mk ℂ V F m) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ i)
        (mem_cyclicLieSubmodule (tensorLieAction dV dF) _))
    exact hspan (b.mem_span f)
  let M := ⨅ f : F, S.comap ((TensorProduct.mk ℂ V F).flip f)
  have hM (Y : L) : M ≤ M.comap (dV Y) := by
    intro y hy
    change dV Y y ∈ M
    refine (Submodule.mem_iInf _).mpr fun f => ?_
    have h₁ : tensorLieAction dV dF Y (y ⊗ₜ[ℂ] f) ∈ S :=
      highestWeightTensorSpan_stable dV dF m b _ Y ((Submodule.mem_iInf _).mp hy f)
    have h₂ : y ⊗ₜ[ℂ] dF Y f ∈ S := (Submodule.mem_iInf _).mp hy (dF Y f)
    rw [tensorLieAction_tmul] at h₁
    change dV Y y ⊗ₜ[ℂ] f ∈ S
    simpa only [add_sub_cancel_right] using S.sub_mem h₁ h₂
  have hMS := cyclicLieSubmodule_le_of_stable dV M hM ((Submodule.mem_iInf _).mpr hmf)
  rw [hm] at hMS
  apply top_unique
  intro y hy
  clear hy
  induction y using TensorProduct.inductionOn with
  | tmul v f => exact (Submodule.mem_iInf _).mp (hMS (Submodule.mem_top : v ∈ ⊤)) f
  | add v w hv hw => exact S.add_mem hv hw

private theorem apply_positive_mem_span_of_weight_lt
    (B : SortedWeightBasis H X) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) {Y : L} (hY : Y ∈ positiveRootSubmodule H X) :
    dF Y (b i) ∈ Submodule.span ℂ (b '' {j | (η i X).re < (η j X).re}) := by
  classical
  let T := dF (X : L)
  let S := Submodule.span ℂ (b '' {j | (η i X).re < (η j X).re})
  let A := (LinearMap.applyₗ (R := ℂ) (b i)).comp dF.toLinearMap
  change Y ∈ S.comap A
  rw [positiveRootSubmodule_eq_span B.b B.w B.mem] at hY
  refine (Submodule.span_le.mpr ?_) hY
  rintro _ ⟨a, ha, rfl⟩
  change dF (B.b a) (b i) ∈ S
  have hcomm : T * dF (B.b a) - dF (B.b a) * T = B.w a X • dF (B.b a) := by
    rw [← Ring.lie_def, ← dF.map_lie, B.lie_eq, map_smul]
  have he := SpecialLinearWeights.eigen_shift hcomm (hb i X)
  have hcoord (j : I) : (b.coord j).comp T = η j X • b.coord j := by
    apply b.ext
    intro k
    change b.coord j (dF X (b k)) = η j X * b.coord j (b k)
    rw [hb k X, map_smul, smul_eq_mul]
    by_cases h : j = k
    · subst k
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, h]
  apply b.mem_span_image.mpr
  intro j hj
  have hc : b.coord j (dF (B.b a) (b i)) ≠ 0 := Finsupp.mem_support_iff.mp hj
  have heq := congrArg (b.coord j) he
  change b.coord j (T (dF (B.b a) (b i))) =
    b.coord j ((η i X + B.w a X) • dF (B.b a) (b i)) at heq
  rw [show b.coord j (T (dF (B.b a) (b i))) =
      η j X * b.coord j (dF (B.b a) (b i)) from LinearMap.congr_fun (hcoord j) _,
    map_smul, smul_eq_mul] at heq
  have hval := congrArg Complex.re (mul_right_cancel₀ hc heq)
  change (η i X).re < (η j X).re
  rw [Complex.add_re] at hval
  change 0 < (B.w a X).re at ha
  linarith

private theorem center_sub_smul_mem_highestWeightTensorSpan
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (m : V) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dV h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dV Y m = 0)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) (s : Finset I) (hs : ∀ j, (η i X).re < (η j X).re → j ∈ s) (z : Z) :
    (UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (z : U) -
        B.highestWeightCharacter hab (ν + η i) z • 1) (m ⊗ₜ[ℂ] b i) ∈
      highestWeightTensorSpan dV dF m b s := by
  let d := tensorLieAction dV dF
  let S := highestWeightTensorSpan dV dF m b s
  let hS := highestWeightTensorSpan_stable dV dF m b s
  let q := Langlands.Algebra.UniversalEnveloping.quotientLieAction d S hS
  let t := m ⊗ₜ[ℂ] b i
  have hqkill (Y : L) (hY : Y ∈ positiveRootSubmodule H X) : q Y (S.mkQ t) = 0 := by
    change S.mkQ (d Y t) = 0
    rw [show d Y t = dV Y m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF Y (b i) from rfl,
      hkill Y hY, TensorProduct.zero_tmul, zero_add]
    have hspan : Submodule.span ℂ (b '' {j | (η i X).re < (η j X).re}) ≤
        S.comap (TensorProduct.mk ℂ V F m) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (hs j hj)
        (mem_cyclicLieSubmodule d _))
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (hspan (apply_positive_mem_span_of_weight_lt B dF b η hb i hY))
  have hqw (h : H) : q h (S.mkQ t) = (ν + η i) h • S.mkQ t := by
    change S.mkQ (d h t) = (ν h + η i h) • S.mkQ t
    rw [show d h t = dV h m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF h (b i) from rfl,
      hm h, hb i h, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_smul]
  have hc := B.lift_apply_eq_highestWeightCharacter_smul hab (ν + η i)
    q (S.mkQ t) hqkill hqw z
  rw [Langlands.Algebra.UniversalEnveloping.quotientLieAction_lift_apply d S hS] at hc
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ ((UniversalEnvelopingAlgebra.lift ℂ d (z : U) -
    B.highestWeightCharacter hab (ν + η i) z • 1) t) = 0
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
    hc, sub_self]

/-- For each central element, the product of the shifted scalar differences
annihilates the tensor of a cyclic highest-weight module with a finite weight basis. -/
theorem aeval_prod_sub_highestWeightCharacter_eq_zero [Fintype I]
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (m : V) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dV h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dV Y m = 0)
    (hcyc : cyclicLieSubmodule dV m = ⊤)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i) (z : Z) :
    Polynomial.aeval (UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (z : U))
      (∏ i : I, (Polynomial.X - Polynomial.C (B.highestWeightCharacter hab (ν + η i) z))) = 0 := by
  classical
  let d := tensorLieAction dV dF
  let T := UniversalEnvelopingAlgebra.lift ℂ d (z : U)
  let S := highestWeightTensorSpan dV dF m b
  let c (i : I) := B.highestWeightCharacter hab (ν + η i) z
  let p (i : I) := Polynomial.X - Polynomial.C (c i)
  let g (i : I) := (η i X).re
  have heval (i : I) : Polynomial.aeval T (p i) = T - c i • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hann (s : Finset I) : (∀ i ∈ s, ∀ j, g i < g j → j ∈ s) →
      S s ≤ (Polynomial.aeval T (∏ i ∈ s, p i)).ker := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simp [S, highestWeightTensorSpan]
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s g hsne
      let r := s.erase i
      have hr (j : I) (hj : j ∈ r) (k : I) (hjk : g j < g k) : k ∈ r :=
        Finset.mem_erase.mpr ⟨fun hki => (hmin j (Finset.mem_of_mem_erase hj)).not_gt (hki ▸ hjk),
          hs j (Finset.mem_of_mem_erase hj) k hjk⟩
      have hiUpper (j : I) (hj : g i < g j) : j ∈ r :=
        Finset.mem_erase.mpr ⟨fun hji => hj.ne (congrArg g hji).symm, hs i hi j hj⟩
      let Q := T - c i • (1 : Module.End ℂ (V ⊗[ℂ] F))
      have hQstable (Y : L) : (S r).comap Q ≤ ((S r).comap Q).comap (d Y) := by
        intro v hv
        have hcomm : d Y * T = T * d Y := by
          dsimp only [T]
          rw [← UniversalEnvelopingAlgebra.lift_ι_apply, ← map_mul, ← map_mul]
          congr 1
          exact (Subalgebra.mem_center_iff.mp z.property) _
        have he : Q (d Y v) = d Y (Q v) := by
          simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            map_sub, map_smul]
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcomm]
        change Q (d Y v) ∈ S r
        rw [he]
        exact highestWeightTensorSpan_stable dV dF m b r Y hv
      have hQr : S s ≤ (S r).comap Q := by
        apply iSup₂_le
        intro j hj
        apply cyclicLieSubmodule_le_of_stable d _ hQstable
        change Q (m ⊗ₜ[ℂ] b j) ∈ S r
        by_cases hji : j = i
        · subst j
          exact center_sub_smul_mem_highestWeightTensorSpan B hab dV dF m ν hm hkill
            b η hb i r hiUpper z
        · have hv : m ⊗ₜ[ℂ] b j ∈ S r :=
            Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mpr ⟨hji, hj⟩)
              (mem_cyclicLieSubmodule d _))
          have hTv : T (m ⊗ₜ[ℂ] b j) ∈ S r :=
            cyclicLieSubmodule_le_of_stable d _
              (highestWeightTensorSpan_stable dV dF m b r) hv ⟨z, rfl⟩
          change T (m ⊗ₜ[ℂ] b j) - c i • (m ⊗ₜ[ℂ] b j) ∈ S r
          exact (S r).sub_mem hTv ((S r).smul_mem _ hv)
      intro v hv
      rw [LinearMap.mem_ker, ← s.prod_erase_mul p hi, map_mul, Module.End.mul_apply, heval]
      exact ih r (Finset.erase_ssubset hi) hr (hQr hv)
  apply LinearMap.ext
  intro v
  exact hann Finset.univ (fun _ _ _ _ => Finset.mem_univ _) (by
    change v ∈ highestWeightTensorSpan dV dF m b Finset.univ
    rw [highestWeightTensorSpan_univ_of_cyclic dV dF m b hcyc]
    exact Submodule.mem_top)

end Langlands.RealReductive

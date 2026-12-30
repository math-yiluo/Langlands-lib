import Langlands.CommutativeAlgebra.HenselianParameters
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetOriginParameterEstimates
import Langlands.Galois.Local.SeparableHenselian

/-! # A criterion for tame parameters using regular functions -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open IsLocalRing LocalGalois LocalGalois.Separable
open scoped NNReal

universe r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

variable {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} (B : TameFrame A)

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "ι" => algebraMap O K
local notation "V" => sepClosureValuation F

private theorem exists_center (z : O) :
    ∃ t : O, z - t ∈ maximalIdeal O ∧ ι t ∈ B.tameField := by
  obtain ⟨w, hw⟩ := (fixedFieldResidueInclusion_bijective F).surjective (residue O z)
  obtain ⟨t, rfl⟩ := residue_surjective w
  refine ⟨fixedFieldIntegerInclusion F t, ?_, (le_sup_left : inertiaFixedField F ≤ B.tameField)
    t.val.property⟩
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← fixedFieldResidueInclusion_residue]
  exact hw.symm

theorem integral_lt (a : O) : a ∈ maximalIdeal O ↔ V (ι a) < 1 :=
  Valuation.mem_maximalIdeal_iff (v := V) (a := a)

private theorem center_bij {n : ℕ} {w t : Fin n → O}
    (ht : ∀ i, w i - t i ∈ maximalIdeal O) :
    Set.BijOn (fun (a : Fin n → O) i => ι (a i) - ι (t i))
      {a | ∀ i, a i - w i ∈ maximalIdeal O} {b | ∀ i, V (b i) < 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha i
    change V (ι (a i) - ι (t i)) < 1
    rw [← map_sub]
    apply (integral_lt (a i - t i)).mp
    simpa only [sub_add_sub_cancel] using (maximalIdeal O).add_mem (ha i) (ht i)
  · intro a _ b _ h
    exact funext fun i => Subtype.ext (sub_left_inj.mp (congrFun h i))
  · intro b hb
    let a : Fin n → O := fun i => ⟨b i, (hb i).le⟩
    have ha : ∀ i, a i ∈ maximalIdeal O :=
      fun i => (integral_lt (a i)).mpr (hb i)
    refine ⟨fun i => a i + t i, fun i => ?_, funext fun i => ?_⟩
    · change a i + t i - w i ∈ maximalIdeal O
      rw [show a i + t i - w i = a i - (w i - t i) by ring]
      exact (maximalIdeal O).sub_mem (ha i) (ht i)
    · change ι (a i + t i) - ι (t i) = b i
      rw [map_add, add_sub_cancel_right]
      rfl

theorem val_galois (σ : Gal(K/F)) (a : K) : V (σ a) = V a := by
  let : NontriviallyNormedField F := localNormedField F
  let : IsUltrametricDist F := localNormedField_ultrametric F
  let : CompleteSpace F := localNormedField_complete F
  apply NNReal.eq
  rw [sepClosureValuation_apply, sepClosureValuation_apply]
  exact (spectralNorm_eq_of_equiv σ a).symm

variable {X : Type u} [MulAction Gal(SeparableClosure F/F) X]
    {D : Type u} [CommRing D] [Algebra (sepClosureIntegers F) D]
    (q : (D →ₐ[sepClosureIntegers F] sepClosureIntegers F) → X)

/-- An integral regular function is realized on sections by an ambient
function defined over a finite tame extension. Every Galois translate,
after undoing the action on the output, is again regular on sections. -/
def HasTameRealization (a : D) : Prop :=
  ∃ (g : X → K) (H : Subgroup Gal(K/F)),
    IsOpen (H : Set Gal(K/F)) ∧ B.tameField.fixingSubgroup ≤ H ∧
    (∀ σ ∈ H, ∀ p : X, g (σ • p) = σ (g p)) ∧
    (∀ y, g (q y) = ι (y a)) ∧
    ∀ σ : Gal(K/F), ∃ b : D, ∀ y, g (σ • q y) = σ (ι (y b))

set_option maxHeartbeats 1000000 in
/-- Selecting parameters from functions with tame realizations suffices.
No stability condition on the image of the residue fibre is needed. -/
theorem of_regular_coordinates [Algebra.Smooth O D]
    (hselect : CommutativeAlgebra.HenselianParametersStatement.{u})
    (x : D →ₐ[O] O)
    (hdet : ∀ t : D →ₐ[O] DualNumber O, (∀ a, (t a).fst = x a) →
      (∀ a, HasTameRealization B q a → (t a).snd ∈ maximalIdeal O) →
        ∀ a, (t a).snd ∈ maximalIdeal O) :
    Nonempty (TameParameters B (q '' {y | ∀ a, y a - x a ∈ maximalIdeal O})) := by
  classical
  let : HenselianLocalRing O := sepClosed_henselian _
  obtain ⟨n, f, hf, hbij, hlin⟩ := hselect x {a | HasTameRealization B q a} hdet
  change ∀ i, HasTameRealization B q (f i) at hf
  unfold HasTameRealization at hf
  choose g H ho ht hdef heval htranslate using hf
  choose t ht0 ht1 using fun i => exists_center B (x (f i))
  let G : X → Fin n → K := fun p i => g i p - ι (t i)
  let J : Subgroup Gal(K/F) := ⨅ i, H i ⊓ MulAction.stabilizer Gal(K/F) (ι (t i))
  have hopen : IsOpen (J : Set Gal(K/F)) := by
    unfold J
    rw [Subgroup.coe_iInf]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [Subgroup.coe_inf]
    exact (ho i).inter (stabilizer_isOpen_of_isIntegral (ι (t i)))
  have htame : B.tameField.fixingSubgroup ≤ J := by
    intro σ hσ
    exact Subgroup.mem_iInf.mpr fun i => Subgroup.mem_inf.mpr
      ⟨ht i hσ, (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _ (ht1 i)⟩
  have := fixingSubgroup_tameField_normal B
  let v : Valuation O ℝ≥0 := (V).comap ι
  have hv : ∀ r, v r ≤ 1 := fun r => r.property
  have hsmall (y : D →ₐ[O] O) (hy : ∀ a, y a - x a ∈ maximalIdeal O) :
      ∀ a, v (y a - x a) < 1 := fun a => (integral_lt (y a - x a)).mp (hy a)
  have hdiff (y z : D →ₐ[O] O) (i : Fin n) :
      G (q y) i - G (q z) i = ι (y (f i) - z (f i)) := by
    simp only [G, heval, sub_sub_sub_cancel_right, map_sub]
  have hbound (y z : D →ₐ[O] O)
      (hy : ∀ a, y a - x a ∈ maximalIdeal O) (hz : ∀ a, z a - x a ∈ maximalIdeal O)
      (c : ℝ≥0) (hc : ∀ i, V (G (q y) i - G (q z) i) ≤ c) :
      ∀ a, v (y a - z a) ≤ c := by
    apply parameter_bound hv hlin (hsmall y hy) (hsmall z hz)
    intro i
    have hi := hc i
    rw [hdiff] at hi
    exact hi
  refine ⟨⟨n, G, ?_, J.normalCore, Subgroup.normalCore_normal J, isOpen_normalCore J hopen,
    Subgroup.normal_le_normalCore.mpr htame, ?_, ?_, ?_⟩⟩
  · have hcomp : Set.BijOn (G ∘ q) {y | ∀ a, y a - x a ∈ maximalIdeal O}
        {a | ∀ i, V (a i) < 1} := by
      apply ((center_bij ht0).comp hbij).congr
      intro y _
      funext i
      simp only [Function.comp_apply, G, heval]
    exact (Set.bijOn_comp_iff (f := q) (g := G) (fun _ hu _ hw he =>
      hcomp.injOn hu hw (congrArg G he))).mp hcomp
  · intro σ hσ p _ i
    obtain ⟨hi, he⟩ := Subgroup.mem_inf.mp (Subgroup.mem_iInf.mp (J.normalCore_le hσ) i)
    change σ (ι (t i)) = ι (t i) at he
    simp only [G, hdef i σ hi p, map_sub, he]
  · rintro σ _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩ c hc i
    obtain ⟨b, hb⟩ := htranslate i σ
    change V ((g i (σ • q y) - ι (t i)) - (g i (σ • q z) - ι (t i))) ≤ c
    rw [sub_sub_sub_cancel_right, hb, hb, ← map_sub, val_galois, ← map_sub]
    exact hbound y z hy hz c hc b
  · rintro σ _ ⟨z, hz, rfl⟩ c hc
    choose b hb using fun i => htranslate i σ
    choose l hl using fun i => hlin (b i)
    let L : (Fin n → K) →ₗ[K] (Fin n → K) :=
      LinearMap.pi fun i => ∑ j, σ (ι (l i j)) • LinearMap.proj j
    refine ⟨L, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ h i
    have he := parameter_error_lt (hsmall y hy) (hsmall z hz) hc (hbound y z hy hz c h) (hl i)
    change V (ι (y (b i) - z (b i) - ∑ j, l i j * (y (f j) - z (f j)))) < c at he
    rw [← val_galois σ] at he
    simp only [hdiff, L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    simpa only [G, hb, sub_sub_sub_cancel_right, map_sub, map_sum, map_mul] using he

end Langlands.Endoscopy.Weighted.Facet.OriginFibre

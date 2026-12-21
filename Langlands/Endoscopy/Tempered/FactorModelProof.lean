import Langlands.Endoscopy.Tempered.FactorModelStatement

/-! # Integrated actions on a finite sum of occurrence spaces -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered

universe u v w i g r o b t f

section
variable {J : Type b} [Fintype J] {Z : J → Type t} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]

/-- The direct sum of finitely many finite-rank maps has the sum of their traces. -/
theorem finiteRankPi (T : ∀ j, finiteRankEnd (Z j)) :
    ∃ S : finiteRankEnd (∀ j, Z j), S.val = LinearMap.piMap (fun j => (T j).val) ∧
      FiniteRankEnd.trace S = ∑ j, FiniteRankEnd.trace (T j) := by
  let inc := LinearMap.single ℂ Z
  let pr (j : J) : (∀ i, Z i) →ₗ[ℂ] Z j := LinearMap.proj j
  let S (j : J) : finiteRankEnd (∀ i, Z i) :=
    ⟨inc j ∘ₗ ((T j).val ∘ₗ pr j), ((T j).property.comp_right (pr j)).comp_left (inc j)⟩
  refine ⟨∑ j, S j, ?_, ?_⟩
  · rw [Submodule.coe_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact LinearMap.sum_single_apply Z (fun j => (T j).val (x j))
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (FiniteRankEnd.trace_comp_of_hasNoetherianRange ((T j).val ∘ₗ pr j)
      ((T j).property.comp_right (pr j)) (inc j)).trans ?_
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    change (T j).val ∘ₗ (pr j ∘ₗ inc j) = _
    rw [show pr j ∘ₗ inc j = LinearMap.id from LinearMap.proj_comp_single_same ℂ Z j,
      LinearMap.comp_id]

/-- Realize a weighted sum of finite-rank traces on the product of the occurrence
spaces, with the weights acting by scalars on the respective coordinates. -/
theorem scalarAction {F : Type f} (wt : J → ℂ) (A : ∀ j, F → finiteRankEnd (Z j))
    (val : F → ℂ) (hv : ∀ f, val f = ∑ j, wt j * FiniteRankEnd.trace (A j f)) :
    Nonempty (OccurrenceAction.{f,b,t,max b t} (fun j => (LinearMap.id : Module.End ℂ (Z j)))
      wt A val) := by
  refine ⟨⟨(∀ j, Z j), LinearMap.single ℂ Z, fun j => LinearMap.proj j, ?_,
    LinearMap.piMap (fun j => wt j • (LinearMap.id : Module.End ℂ (Z j))), ?_,
    fun f => LinearMap.piMap (fun j => (A j f).val), ?_, ?_⟩⟩
  · apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact LinearMap.sum_single_apply Z x
  · intro j x
    change wt j • ((Pi.single j x : ∀ i, Z i) j) = wt j • x
    rw [Pi.single_eq_same]
  · intro j f x
    funext k
    change (A k f).val ((Pi.single j x : ∀ i, Z i) k) = (Pi.single j ((A j f).val x) : ∀ i, Z i) k
    by_cases h : k = j
    · subst k; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  · intro f
    obtain ⟨S, hs, ht⟩ := finiteRankPi (Z := Z) (fun j => wt j • A j f)
    refine ⟨S, hs, ?_⟩
    rw [ht, hv]
    simp only [map_smul, smul_eq_mul]

end

/-- The connected packet value is the trace of the integrated action weighted
by the pairing at the Arthur element and the inverse factor index. -/
theorem factorModel : FactorModelStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B P π
  apply scalarAction
  intro f
  delta ECR.Spectrum.connectedValue
  delta ECR.Spectrum.distribution
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl

end Langlands.Endoscopy.Tempered

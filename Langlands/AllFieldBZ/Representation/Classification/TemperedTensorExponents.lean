import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Exponents.CentralEigencharacterExtensionProof
import Langlands.Representation.Exponents.JacquetEigenvectorProof

/-! # Central exponents on a finite external tensor product -/

namespace Langlands.AllFieldBZ.Classification

open FiniteTensor
open scoped TensorProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : ι → Type} [∀ i, Group (H i)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

omit [Fintype ι] in
/-- An eigenvector for an action on a single tensor slot detects an eigenvector
in the factor, even if the tensor itself is not pure. -/
theorem slot_eigencharacter (π : ∀ i, Representation ℂ (H i) (V i))
    (j : ι) {A : Type} [CommGroup A] (φ : A →* H j) (χ : A →* ℂˣ)
    {z : ⨂[ℂ] i, V i} (hz : z ≠ 0)
    (he : ∀ a, external π (Pi.mulSingle j (φ a)) z = (χ a : ℂ) • z) :
    IsGeneralizedEigencharacter ((π j).comp φ) χ := by
  let f : A → V j →ₗ[ℂ] V j := fun a => (χ a : ℂ)⁻¹ • π j (φ a)
  have hfix : ∀ a, PiTensorProduct.map (slot j (f a)) z = z := by
    intro a
    rw [show f a = (χ a : ℂ)⁻¹ • π j (φ a) from rfl, slot,
      PiTensorProduct.map_update_smul, LinearMap.smul_apply, ← slot, ← external_mulSingle,
      he, inv_smul_smul₀ (Units.ne_zero _)]
  by_contra h
  have h0 : ∀ w, (∀ a, f a w = w) → (0 : V j →ₗ[ℂ] V j) w = w := by
    intro w hw
    change 0 = w
    by_contra hw0
    apply h
    apply isGeneralizedEigencharacter_of_eigenvector _ χ (Ne.symm hw0)
    intro a
    change π j (φ a) w = (χ a : ℂ) • w
    have e := congrArg (fun x : V j => (χ a : ℂ) • x) (hw a)
    simpa only [f, LinearMap.smul_apply, smul_inv_smul₀ (Units.ne_zero _)] using e
  have hz' := map_slot_eq_of_forall_fixed j f 0 h0 z hfix
  have e : PiTensorProduct.map (slot j (0 : V j →ₗ[ℂ] V j)) = 0 :=
    (PiTensorProduct.mapMultilinear ℂ V V).map_update_zero _ j
  rw [e, LinearMap.zero_apply] at hz'
  exact hz hz'.symm

/-- Bound a central exponent restricted along `β` by bounds in each factor
at the corresponding component of `β b`. -/
theorem norm_le_one_of_external_exponent [∀ i, TopologicalSpace (H i)]
    (π : ∀ i, Representation ℂ (H i) (V i)) (hπ : ∀ i, IsAdmissible (π i))
    {A : ι → Type} [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, SeparatelyContinuousMul (A i)] (φ : ∀ i, A i →* H i)
    (hc : ∀ i, Continuous (φ i)) (hz : ∀ i a g, Commute (φ i a) g)
    {B : Type} [Monoid B] (β : B →* ∀ i, A i) (χ : B →* ℂˣ)
    (hχ : IsGeneralizedEigencharacter (((external π).comp
      (MonoidHom.pi fun i => (φ i).comp (Pi.evalMonoidHom A i))).comp β) χ)
    (b : B) (hbound : ∀ i (ψ : A i →* ℂˣ), IsOpen (ψ.ker : Set (A i)) →
      IsGeneralizedEigencharacter ((π i).comp (φ i)) ψ → ‖(ψ (β b i) : ℂ)‖ ≤ 1) :
    ‖(χ b : ℂ)‖ ≤ 1 := by
  let Φ := MonoidHom.pi fun i => (φ i).comp (Pi.evalMonoidHom A i)
  have hΦ : Continuous Φ := continuous_pi fun i => (hc i).comp (continuous_apply i)
  have hcentral : ∀ a g, Commute (Φ a) g := fun a g =>
    funext fun i => (hz i (a i) (g i)).eq
  have had := isAdmissible_external π hπ
  obtain ⟨ψ, hop, ⟨k, hk⟩, rfl⟩ :=
    exists_eigencharacter_extension _ had Φ hΦ hcentral β χ hχ
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨K, hK⟩ := had.1 v
  have : Module.Finite ℂ (fixedVectors (external π) K.toSubgroup) := had.2 K
  have hstab : ∀ a, ∀ w ∈ fixedVectors (external π) K.toSubgroup,
      ((external π).comp Φ) a w ∈ fixedVectors (external π) K.toSubgroup := by
    intro a w hw x
    change external π x.val (external π (Φ a) w) = external π (Φ a) w
    rw [← Module.End.mul_apply, ← map_mul, ← (hcentral a x.val).eq, map_mul,
      Module.End.mul_apply, show external π x.val w = w from hw x]
  obtain ⟨z, hz0, he⟩ := exists_eigenvector_of_mem_characterSpace _ ψ k _ hstab hv0 hK hv
  change ‖Units.coeHom ℂ ((ψ.comp β) b)‖ ≤ 1
  rw [MonoidHom.comp_apply, ← Finset.univ_prod_mulSingle (β b), map_prod,
    map_prod (Units.coeHom ℂ), norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  apply hbound j (ψ.comp (MonoidHom.mulSingle A j)) (hop.preimage (continuous_mulSingle j))
  apply slot_eigencharacter π j _ _ hz0
  intro a
  have eq : Φ (Pi.mulSingle j a) = Pi.mulSingle j (φ j a) := by
    funext i
    change φ i (Pi.mulSingle j a i) = _
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [← eq]
  exact he _

end Langlands.AllFieldBZ.Classification

import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationTransportStatement
import Langlands.Analysis.FunctionFiniteEvaluation

/-! # Intertwining integrals of joint transports over finitely many archimedean places

Given the transport of the intertwining integral from the standard realization to an arbitrary
Levi realization at one place (`RealizationTransportStatement`), the intertwining integral over
all places of the joint transport `jointTransport s Θ` of a joint realization `Θ` is the joint
transport of the permuted joint realization `jointPermuted σ Θ` at the images of the sections
under the intertwining maps. The places are integrated one at a time: at each stage the places
already integrated carry the permuted data and the others the original data, both written in
the coefficients and Levi points of `Θ` (`LeviState`). -/

noncomputable section

open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis Stages

section OnePlace

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The data a place contributes to the value of a joint realization: a coefficient vector, a
Levi point and a scalar factor. -/
abbrev LeviState (π : Blocks F B) := LeviCoefficients π × B.Levi F × ℂ

/-- The state of a section `f ∈ I(π, s)` at a point `y`: the Levi tensor of its slice at the
unitary factor of `y`, the Levi projection of the parabolic factor and the inducing character
there, for the chosen factorization `y = p k`. -/
def sourceState {π : Blocks F B} (s : Fin B.length → ℂ) (f : inducedKFinite π s)
    (y : Langlands.GeneralLinear N F) : LeviState π :=
  (leviTensorSlice s (iwasawaCompact B y) f, B.leviProjection F (iwasawaParabolic B y),
    inducingCharacter B s (B.leviProjection F (iwasawaParabolic B y)))

/-- The state of a section `f'` of the permuted induction `I(σπ, σs)` at `y`, read back in the
coefficients and Levi points of `π` through the reindexing by `σ`. -/
def permutedState {π : Blocks F B} (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (f' : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s))
    (y : Langlands.GeneralLinear N F) : LeviState π :=
  ((PiTensorProduct.reindex ℂ (fun b => (π b).KFinite) σ).symm
      (leviTensorSlice (permutedParameter σ s) (iwasawaCompact (permutedShape B σ) y) f'),
    (reindexLevi B σ).symm ((permutedShape B σ).leviProjection F
      (iwasawaParabolic (permutedShape B σ) y)),
    inducingCharacter (permutedShape B σ) (permutedParameter σ s)
      ((permutedShape B σ).leviProjection F (iwasawaParabolic (permutedShape B σ) y)))

end OnePlace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

/-- The value of a joint realization at a family of place states:
`(∏_i χ_i) · Θ(c ⊗ ⨂_i v_i)((m_i)_i)`. -/
def stateValue (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c : W)
    (st : ∀ i, LeviState (π i)) : ℂ :=
  (∏ i, (st i).2.2) * Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => (st i).1) fun i => (st i).2.1

omit [DecidableEq ι] in
/-- The joint transport is the value at the source states of the sections. -/
theorem jointTransport_eq_stateValue (s : ι → Fin B.length → ℂ)
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f) g =
      stateValue Θ c fun i => sourceState (s i) (f i) (g i) := by
  simp [jointTransport, jointValue, jointSlice, stateValue, sourceState,
    PiTensorProduct.map_tprod]

omit [DecidableEq ι] in
/-- The joint transport of the permuted joint realization is the value at the permuted states. -/
theorem jointTransport_jointPermuted_eq_stateValue (σ : Equiv.Perm (Fin B.length))
    (s : ι → Fin B.length → ℂ) (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c : W)
    (f' : ∀ i, inducedKFinite (permutedBlocks σ (π i)) (permutedParameter σ (s i)))
    (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    jointTransport (fun i => permutedParameter σ (s i)) (jointPermuted σ Θ)
        (c ⊗ₜ PiTensorProduct.tprod ℂ f') g =
      stateValue Θ c fun i => permutedState σ (s i) (f' i) (g i) := by
  change jointValue _ _ _ _ _ = _
  rw [jointValue_tmul_tprod, jointPermuted_apply]
  rfl

/-- With the states at the other places fixed, the value at the source state of `f` at `y` is a
one-place transport of the slot map. -/
theorem stateValue_update_sourceState {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (c : W) (st : ∀ i, LeviState (π i)) (b : ι)
    {s : Fin B.length → ℂ} (f : inducedKFinite (π b) s) (y : Langlands.GeneralLinear N (𝕜 b)) :
    stateValue Θ c (Function.update st b (sourceState s f y)) =
      (∏ j ∈ Finset.univ.erase b, (st j).2.2) *
        transportRealization s
          (slotRealization Θ b c (fun j => (st j).1) (fun j => (st j).2.1)) f y := by
  conv_rhs => rw [iwasawa_eq B y]
  rw [transportRealization_parabolic (hΘ b c _ _) f (iwasawaParabolic B y) (iwasawaCompact B y),
    slotRealization_apply, stateValue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
  have h₁ : (fun i => (Function.update st b (sourceState s f y) i).1) =
      Function.update (fun j => (st j).1) b (leviTensorSlice s (iwasawaCompact B y) f) := by
    funext i
    by_cases hi : i = b
    · subst hi; simp [sourceState]
    · simp [Function.update_of_ne hi]
  have h₂ : (fun i => (Function.update st b (sourceState s f y) i).2.1) =
      Function.update (fun j => (st j).2.1) b (B.leviProjection (𝕜 b) (iwasawaParabolic B y)) := by
    funext i
    by_cases hi : i = b
    · subst hi; simp [sourceState]
    · simp [Function.update_of_ne hi]
  have h₃ : ∏ j ∈ Finset.univ.erase b, (Function.update st b (sourceState s f y) j).2.2 =
      ∏ j ∈ Finset.univ.erase b, (st j).2.2 :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h₁, h₂, h₃, Function.update_self]
  simp only [sourceState]
  ring

/-- With the states at the other places fixed, the value at the permuted state of `f'` at `y` is
the one-place transport of the permuted slot map. -/
theorem stateValue_update_permutedState (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ))
    (c : W) (st : ∀ i, LeviState (π i)) (b : ι) (σ : Equiv.Perm (Fin B.length))
    {s : Fin B.length → ℂ} (hρ : IsLeviRealization
      (slotRealization Θ b c (fun j => (st j).1) (fun j => (st j).2.1)))
    (f' : inducedKFinite (permutedBlocks σ (π b)) (permutedParameter σ s))
    (y : Langlands.GeneralLinear N (𝕜 b)) :
    stateValue Θ c (Function.update st b (permutedState σ s f' y)) =
      (∏ j ∈ Finset.univ.erase b, (st j).2.2) *
        transportRealization (permutedParameter σ s)
          (permutedRealization σ
            (slotRealization Θ b c (fun j => (st j).1) (fun j => (st j).2.1))) f' y := by
  conv_rhs => rw [iwasawa_eq (permutedShape B σ) y]
  rw [transportRealization_parabolic (hρ.permuted σ) f' (iwasawaParabolic (permutedShape B σ) y)
      (iwasawaCompact (permutedShape B σ) y), stateValue,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
  change _ = _ * (_ * slotRealization Θ b c _ _ _ _)
  rw [slotRealization_apply]
  have h₁ : (fun i => (Function.update st b (permutedState σ s f' y) i).1) =
      Function.update (fun j => (st j).1) b (permutedState σ s f' y).1 := by
    funext i
    by_cases hi : i = b
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have h₂ : (fun i => (Function.update st b (permutedState σ s f' y) i).2.1) =
      Function.update (fun j => (st j).2.1) b (permutedState σ s f' y).2.1 := by
    funext i
    by_cases hi : i = b
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have h₃ : ∏ j ∈ Finset.univ.erase b, (Function.update st b (permutedState σ s f' y) j).2.2 =
      ∏ j ∈ Finset.univ.erase b, (st j).2.2 :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h₁, h₂, h₃, Function.update_self]
  simp only [permutedState, LinearEquiv.coe_coe]
  rw [mul_comm (∏ j ∈ Finset.univ.erase b, (st j).2.2), mul_right_comm]
  rfl

/-! ### Integration over all places -/

section Integration

variable [∀ i, MeasurableSpace (𝕜 i)] [∀ i, BorelSpace (𝕜 i)]

/-- **Slot integrability.** At every place `b`, for every `c ∈ W`, all coefficient vectors and
Levi arguments at the other places, every section `f` at `b` and every point `y`, the integrand of
the intertwining integral at `b` of the transport of `f` through the slot map of `Θ` is
integrable. -/
def IsSlotIntegrable (μ : ∀ i, AdditiveHaarMeasure (𝕜 i)) (σ : Equiv.Perm (Fin B.length))
    (s : ι → Fin B.length → ℂ) (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) : Prop :=
  ∀ (b : ι) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B)
    (f : inducedKFinite (π b) (s b)) (y : Langlands.GeneralLinear N (𝕜 b)),
    Integrable (fun x : InversionCoordinates B σ → 𝕜 b =>
      transportRealization (s b) (slotRealization Θ b c w m) f
        ((weylRepresentative (𝕜 b) B σ)⁻¹ * inversionRadical (𝕜 b) B σ x * y))
      (Measure.pi fun _ => (μ b).measure)

variable {μ : ∀ i, AdditiveHaarMeasure (𝕜 i)} {σ : Equiv.Perm (Fin B.length)}
  {s : ι → Fin B.length → ℂ}
  {A : ∀ i, InducedMap (π i) (s i) (permutedBlocks σ (π i)) (permutedParameter σ (s i))}
  {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}

/-- The intertwining integral at one place `b`, the states at the other places being fixed: the
integrand is integrable and its integral is the value at the permuted state of the image of the
section. -/
theorem integral_stateValue_update (hT : RealizationTransportStatement)
    (hΘ : IsJointRealization Θ) (hadm : ∀ i k, IsAdmissibleGKModule (π i k).gkRep)
    (hA : ∀ i, IsIntertwiningIntegral (μ i) σ (π i) (s i) (A i))
    (hslot : IsSlotIntegrable μ σ s Θ) (b : ι) (c : W) (st : ∀ i, LeviState (π i))
    (f : inducedKFinite (π b) (s b)) (y : Langlands.GeneralLinear N (𝕜 b)) :
    Integrable (fun x : InversionCoordinates B σ → 𝕜 b => stateValue Θ c (Function.update st b
        (sourceState (s b) f
          ((weylRepresentative (𝕜 b) B σ)⁻¹ * inversionRadical (𝕜 b) B σ x * y))))
      (Measure.pi fun _ => (μ b).measure) ∧
    ∫ x, stateValue Θ c (Function.update st b (sourceState (s b) f
        ((weylRepresentative (𝕜 b) B σ)⁻¹ * inversionRadical (𝕜 b) B σ x * y)))
        ∂(Measure.pi fun _ => (μ b).measure) =
      stateValue Θ c (Function.update st b (permutedState σ (s b) ((A b).val f) y)) := by
  simp_rw [stateValue_update_sourceState hΘ]
  refine ⟨(hslot b c _ _ f y).const_mul _, ?_⟩
  rw [integral_const_mul,
    hT (μ b) σ (π b) (s b) (A b) _ (hadm b) (hΘ b c _ _) (hA b) f (hslot b c _ _ f) y,
    stateValue_update_permutedState Θ c st b σ (hΘ b c _ _)]

/-- **Intertwining integrals of joint transports.** For sections `f j` at every place and
coefficients `c j`, if the summed integrand over all places is integrable, the intertwining
integral over all places of the sum of the joint transports `T_Θ(c j ⊗ ⨂_i f j i)` is the sum of
the joint transports of the permuted joint realization at the images `A_i (f j i)`. -/
theorem integral_sum_jointTransport (hT : RealizationTransportStatement)
    (hΘ : IsJointRealization Θ) (hadm : ∀ i k, IsAdmissibleGKModule (π i k).gkRep)
    (hA : ∀ i, IsIntertwiningIntegral (μ i) σ (π i) (s i) (A i))
    (hslot : IsSlotIntegrable μ σ s Θ) {d : ℕ} (c : Fin d → W)
    (f : Fin d → ∀ i, inducedKFinite (π i) (s i)) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i))
    (hint : Integrable (fun x : ∀ i, InversionCoordinates B σ → 𝕜 i =>
        ∑ j, jointTransport s Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (f j))
          fun i => (weylRepresentative (𝕜 i) B σ)⁻¹ * inversionRadical (𝕜 i) B σ (x i) * g i)
      (Measure.pi fun i => Measure.pi fun _ => (μ i).measure)) :
    ∫ x, ∑ j, jointTransport s Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (f j))
        (fun i => (weylRepresentative (𝕜 i) B σ)⁻¹ * inversionRadical (𝕜 i) B σ (x i) * g i)
        ∂(Measure.pi fun i => Measure.pi fun _ => (μ i).measure) =
      ∑ j, jointTransport (fun i => permutedParameter σ (s i)) (jointPermuted σ Θ)
        (c j ⊗ₜ PiTensorProduct.tprod ℂ fun i => (A i).val (f j i)) g := by
  simp_rw [jointTransport_jointPermuted_eq_stateValue]
  simp_rw [jointTransport_eq_stateValue] at hint ⊢
  refine Langlands.Analysis.MultilinearFiniteEvaluation.integral_sum_pi_of_update
    (μ := fun i => Measure.pi fun _ => (μ i).measure)
    (src := fun i f x => sourceState (s i) f
      ((weylRepresentative (𝕜 i) B σ)⁻¹ * inversionRadical (𝕜 i) B σ x * g i))
    (val := fun i f => permutedState σ (s i) ((A i).val f) (g i))
    (fun j => stateValue Θ (c j)) f (fun b st _ => ?_) hint
  rw [integral_finsetSum _ fun j _ =>
    (integral_stateValue_update hT hΘ hadm hA hslot b (c j) (st j) (f j b) (g b)).1]
  exact Finset.sum_congr rfl fun j _ =>
    (integral_stateValue_update hT hΘ hadm hA hslot b (c j) (st j) (f j b) (g b)).2

end Integration

end Langlands.NormalizedIntertwining.Archimedean

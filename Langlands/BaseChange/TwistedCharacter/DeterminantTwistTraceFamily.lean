import Langlands.BaseChange.TwistedCharacter.DeterminantStableLanglandsData
import Langlands.BaseChange.TwistedCharacter.CharacterInducedTrace
import Langlands.BaseChange.TwistedCharacter.StandardTraceFamily

/-! # Regular families of determinant-twisted induced traces

Let `χ` be a character of `E^×` and `χ_m = χ ∘ det` on `GL_m(E)`. For blocks `R_j` of a
standard Levi with `χ`-twisting isomorphisms `A_j : χ_{n_j} ⊗ R_j ≅ R_j`, the operator
`f ↦ (g ↦ χ(det g) • (A_1 ⊗ ⋯ ⊗ A_r)(f(g)))` is a `χ_N`-twisting isomorphism of the induction of
every unramified twist of `κ ⊗ (R_1 ⊗ ⋯ ⊗ R_r)`. This module proves that its twisted trace at
a fixed test function is a Laurent polynomial in the unramified parameters, and that the
`χ_n`-twisted trace of the standard module of a tempered Langlands datum is the value of this
family at the parameters of the real exponents. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Classification GeneralLinear HarmonicAnalysis MeasureTheory Induction
open PadicField.TopologicalData

universe v w

section Blocks

variable {F : Type*} [Field F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Operators `A_i` with `R_i(g) ∘ A_i = χ(det g) • (A_i ∘ R_i(g))` give
`(⊗ R_i)(l) ∘ (⊗ A_i) = ∏ χ(det l_i) • ((⊗ A_i) ∘ (⊗ R_i)(l))`. -/
theorem blockTensor_map_determinantTwist (χ : Fˣ →* ℂˣ)
    (R : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i))
    (hA : ∀ i g, R i g ∘ₗ A i = (χ (determinant g) : ℂ) • (A i ∘ₗ R i g)) (l : B.Levi F) :
    B.blockTensor R l ∘ₗ PiTensorProduct.map A =
      ((∏ i, χ (determinant (l i)) : ℂˣ) : ℂ) • (PiTensorProduct.map A ∘ₗ B.blockTensor R l) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    PiTensorProduct.map_tprod, BlockShape.blockTensor_tprod]
  · have hv : (fun i => R i (l i) (A i (v i))) =
        fun i => (χ (determinant (l i)) : ℂ) • A i (R i (l i) (v i)) := by
      funext i
      exact LinearMap.congr_fun (hA i (l i)) (v i)
    rw [hv, MultilinearMap.map_smul_univ, Units.coe_prod]

end Blocks

section Twist

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G W}

/-- A `χ`-twisting isomorphism of `ρ` satisfies `ρ(g) ∘ A = χ(g) • (A ∘ ρ(g))`. -/
theorem rep_comp_characterTwistEquiv (χ : G →* ℂˣ) (A : (twist χ ρ).Equiv ρ) (g : G) :
    ρ g ∘ₗ A.toLinearMap = (χ g : ℂ) • (A.toLinearMap ∘ₗ ρ g) := by
  ext v
  have h : A ((χ g : ℂ) • ρ g v) = ρ g (A v) :=
    Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g v
  rw [map_smul] at h
  exact h.symm

end Twist

section Family

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {N : ℕ} (C : BlockShape N) {r : ℕ} (g : Fin C.length → Fin r)
  {V : Fin C.length → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (R : ∀ j, Representation ℂ (GeneralLinear (C.size j) E) (V j))
  (χ : Eˣ →* ℂˣ)
  (A : ∀ j, (twist (χ.comp determinant) (R j)).Equiv (R j))
  (κ : C.Levi E →* ℂˣ) (hκ : IsOpen (κ.ker : Set (C.Levi E)))
  (hχ : IsOpen ((χ.comp determinant : GeneralLinear N E →* ℂˣ).ker : Set (GeneralLinear N E)))

/-- The tensor product `A_1 ⊗ ⋯ ⊗ A_r` of the block twisting isomorphisms. -/
def blockTwistTensor : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ V :=
  PiTensorProduct.congr fun j => (A j).toLinearEquiv

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- For every character `ψ` of the Levi, `A_1 ⊗ ⋯ ⊗ A_r` satisfies
`(ψ ⊗ κ ⊗ (⊗ R_j))(x) ∘ (⊗ A_j) = χ(det x) • ((⊗ A_j) ∘ (ψ ⊗ κ ⊗ (⊗ R_j))(x))` on the
parabolic. -/
theorem blockTwistTensor_relation (ψ : C.Levi E →* ℂˣ) (x : C.parabolic E) :
    twist ψ (familyInducing C R κ) (C.leviProjection E x) ∘ₗ
        (blockTwistTensor C R χ A).toLinearMap =
      ((χ.comp determinant) (x : GeneralLinear N E) : ℂ) •
        ((blockTwistTensor C R χ A).toLinearMap ∘ₗ
          twist ψ (familyInducing C R κ) (C.leviProjection E x)) := by
  have hBop : (blockTwistTensor C R χ A).toLinearMap =
      PiTensorProduct.map fun j => (A j).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, blockTwistTensor,
      PiTensorProduct.congr_tprod, PiTensorProduct.map_tprod]
    rfl
  have hT := blockTensor_map_determinantTwist C χ R (fun j => (A j).toLinearMap)
    (fun j g => rep_comp_characterTwistEquiv (χ.comp determinant) (A j) g)
    (C.leviProjection E x)
  have hdet : ∏ j, χ (determinant (C.leviProjection E x j)) =
      (χ.comp determinant) (x : GeneralLinear N E) := by
    rw [← map_prod, ← CuspidalProductContragredient.determinant_parabolic C x]
    rfl
  rw [hdet] at hT
  have hΞ : twist ψ (familyInducing C R κ) (C.leviProjection E x) =
      (ψ (C.leviProjection E x) : ℂ) •
        ((κ (C.leviProjection E x) : ℂ) • C.blockTensor R (C.leviProjection E x)) := rfl
  rw [hBop, hΞ]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul]
  rw [hT]
  simp only [smul_smul]
  congr 1
  ring

variable [MeasurableSpace (GeneralLinear N E)] [BorelSpace (GeneralLinear N E)]
  [T2Space (GeneralLinear N E)] [LocallyCompactSpace (GeneralLinear N E)]
  [TotallyDisconnectedSpace (GeneralLinear N E)]
  (μ : Measure (GeneralLinear N E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The `χ_N`-twisted trace of the induction of the unramified twist of
`κ ⊗ (R_1 ⊗ ⋯ ⊗ R_r)`, with operator `f ↦ (g ↦ χ(det g) • (⊗ A_j)(f(g)))`, as a function of
the unramified parameters. -/
def characterFamilyTrace (hR : ∀ j, IsAdmissible (R j)) (z : Fin r → ℂˣ) :
    Distribution (GeneralLinear N E) :=
  twistedDistribution μ _ (isAdmissible_familyInduced C g R κ hκ hR z)
    (inducedCharacterTwistEquiv (C.parabolic E) (C.leviProjection E)
      (twist (leviUnramified E C g z) (familyInducing C R κ)) (χ.comp determinant) hχ
      (blockTwistTensor C R χ A)
      (blockTwistTensor_relation C R χ A κ (leviUnramified E C g z))).toLinearMap

/-- Every test function evaluates the family to a Laurent polynomial in the parameters. -/
theorem characterFamilyTrace_regular (hR : ∀ j, IsAdmissible (R j))
    (f : SchwartzBruhat (GeneralLinear N E)) :
    ∃ q : AddMonoidAlgebra ℂ (Fin r → ℤ), ∀ z,
      characterFamilyTrace C g R χ A κ hκ hχ μ hR z f = Plancherel.finiteLaurentEvaluation z q := by
  let T := LocalFieldData.ofInstances E
  let : CompactSpace (LeftQuotient (C.parabolic E)) :=
    AllField.Parabolic.parabolicQuotientCompact E T C
  have hInfl : IsAdmissible ((familyInducing C R κ).comp (C.leviProjection E)) :=
    (AllField.Parabolic.leviInflationAdmissibility E T C _ _).mpr
      (isAdmissible_familyInducing C R κ hκ hR)
  obtain ⟨c, hc⟩ := exists_inducedCharacterTwistedDistribution_coefficients μ (C.parabolic E)
    (C.isClosed_parabolic E) (C.leviProjection E) (C.leviProjectionContinuous E).continuous
    (familyInducing C R κ) hInfl (χ.comp determinant) hχ (blockTwistTensor C R χ A).toLinearMap f
  refine ⟨∑ m ∈ c.support, AddMonoidAlgebra.single (leviUnramifiedExponent E C g m) (c m),
    fun z => ?_⟩
  have h := hc (leviUnramified E C g z) (isUnramifiedCharacter_leviUnramified E C g z)
    (isAdmissible_familyInduced C g R κ hκ hR z)
    (inducedCharacterTwistEquiv (C.parabolic E) (C.leviProjection E)
      (twist (leviUnramified E C g z) (familyInducing C R κ)) (χ.comp determinant) hχ
      (blockTwistTensor C R χ A)
      (blockTwistTensor_relation C R χ A κ (leviUnramified E C g z))).toLinearMap
    (fun v x => eval_inducedCharacterTwistEquiv (C.parabolic E) (C.leviProjection E)
      (twist (leviUnramified E C g z) (familyInducing C R κ)) (χ.comp determinant) hχ
      (blockTwistTensor C R χ A)
      (blockTwistTensor_relation C R χ A κ (leviUnramified E C g z)) v x)
  change characterFamilyTrace C g R χ A κ hκ hχ μ hR z f = _ at h
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_eq_mul, Plancherel.finiteLaurentEvaluation_single, leviUnramified_eq_prod_exponent,
    mul_comm]

end Family

section Padic

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  (χ : letI := T.topology; SmoothCharacter ℂ E.Carrierˣ)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The value of the unramified family at the real exponents is the twisted trace of a
twisting isomorphism of the standard module. -/
theorem exists_standardCharacterTrace_eq_familyTrace {n : ℕ} (t : T.TemperedLanglandsDatum.{w} n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [IsFiniteMeasureOnCompacts μ]
      [μ.IsMulLeftInvariant]
      (A : ∀ i, (twist (smoothDeterminantCharacter T χ (t.shape.size i))
        (t.blocks i).representation).Equiv (t.blocks i).representation),
      ∃ Astd : (twist (smoothDeterminantCharacter T χ n) t.standardModule.representation).Equiv
          t.standardModule.representation,
        twistedDistribution μ t.standardModule.representation (temperedStandard_isAdmissible T t)
            Astd.toLinearMap =
          characterFamilyTrace t.shape id (fun i => (t.blocks i).representation) χ.toMonoidHom A
            (T.leviHalfModulus t.shape) (T.isOpen_ker_leviHalfModulus t.shape)
            (isOpen_ker_smoothDeterminantCharacter T χ n) μ
            (temperedDatum_blocks_isAdmissible T t)
            (fun i => realPowerParameter T (t.exponent i)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ _ _ _ _ μ _ _ A
  let C := t.shape
  let R (i : Fin C.length) := (t.blocks i).representation
  let δ := T.leviHalfModulus C
  let z (i : Fin C.length) := realPowerParameter T (t.exponent i)
  let ψ := leviUnramified E.Carrier C id z
  let Ξ := twist ψ (familyInducing C R δ)
  let Ξstd := twist δ (C.blockTensor fun i =>
    (T.twistedBlocks C t.blocks t.exponent i).representation)
  have h : Ξ = Ξstd := by
    change twist ψ (familyInducing C R δ) = twist δ _
    rw [twist_familyInducing]
    congr 2
    funext i
    change twist _ _ = twist (T.determinantPowerCharacter (t.shape.size i) (t.exponent i)) _
    rw [determinantPowerCharacter_eq_determinantUnramified]
    rfl
  let P := C.parabolic E.Carrier
  let p := C.leviProjection E.Carrier
  let I := smoothInduced P (Ξ.comp p)
  let χn := smoothDeterminantCharacter T χ n
  let AI : (twist χn I).Equiv I := inducedCharacterTwistEquiv P p Ξ χn
    (isOpen_ker_smoothDeterminantCharacter T χ n) (blockTwistTensor C R χ.toMonoidHom A)
    (blockTwistTensor_relation C R χ.toMonoidHom A δ ψ)
  let e : I.Equiv t.standardModule.representation :=
    smoothInducedEquiv P (equivOfRepresentationEq (congrArg (fun τ => τ.comp p) h))
  let Astd := ((twistEquiv χn e).symm.trans AI).trans e
  refine ⟨Astd, ?_⟩
  have hI := isAdmissible_familyInduced C id R δ (T.isOpen_ker_leviHalfModulus C)
    (temperedDatum_blocks_isAdmissible T t) z
  change twistedDistribution μ _ _ (e.toLinearEquiv.conj AI.toLinearMap) =
    twistedDistribution μ I hI AI.toLinearMap
  exact twistedDistribution_eq_of_equivalent μ hI (temperedStandard_isAdmissible T t) e AI.toLinearMap

end Padic

end Langlands.BaseChange

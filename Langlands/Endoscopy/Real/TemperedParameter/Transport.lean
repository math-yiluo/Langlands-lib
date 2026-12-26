import Langlands.Endoscopy.Real.TemperedParameter.Presentation

/-! # Imaginary twists and conjugation for bounded parameters of real classical groups

Shifting the imaginary exponents of the inducing data shifts the exponents of the block data
(`Matches.twist`), so that, given the tempered induction statement, the irreducible
subrepresentations of the twisted induced representation have the parameter of the shifted
block data. Conjugation by an element of the general linear group normalizing the classical
group keeps the parameters (`NormalizerStatement`, stated). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Langlands.RealReductive Langlands.Endoscopy.GenericIntertwining Complex

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Add `s i` to the real exponent of the `i`-th block. -/
def shiftExp {α : Type} {k : ℕ} (p : Fin k → α × ℝ) (s : Fin k → ℝ) : Fin k → α × ℝ :=
  fun i => ((p i).1, (p i).2 + s i)

@[simp] theorem shiftExp_fst {α : Type} {k : ℕ} (p : Fin k → α × ℝ) (s : Fin k → ℝ) (i : Fin k) :
    (shiftExp p s i).1 = (p i).1 := rfl

@[simp] theorem shiftExp_snd {α : Type} {k : ℕ} (p : Fin k → α × ℝ) (s : Fin k → ℝ) (i : Fin k) :
    (shiftExp p s i).2 = (p i).2 + s i := rfl

theorem complexDual_add_apply {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
    (ν μ : P.ComplexDual) (H : P.splitPart) : (ν + μ) H = ν H + μ H := rfl

/-! ## Twists of the block data -/

namespace OrthoBlocks

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {ι : Type} [Fintype ι] [DecidableEq ι] {a c r z : ℕ}

/-- If `(P, δ, ν)` has the block data `(line, plane, weight)`, then for the split coordinates
`x_i, β_j` of these data, `(P, δ, ν + μ)` with `μ = Σ_i i s_i x_i + Σ_j 2 i s'_j β_j` has the
block data with exponents `ν_i + s_i` and `ν'_j + s'_j`. -/
theorem Matches.twist {std : 𝔸 →ₐ[ℝ] Matrix ι ι ℂ} {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {line : Fin a → Bool × ℝ} {plane : Fin c → ℕ × ℝ} {weight : Fin r → ℤ}
    (h : Matches (z := z) std P δ ν line plane weight) :
    ∃ (x : Fin a → P.splitPart →ₗ[ℝ] ℝ) (β : Fin c → P.splitPart →ₗ[ℝ] ℝ),
      ∀ (s : Fin a → ℝ) (s' : Fin c → ℝ) (μ : P.ComplexDual),
        (∀ H, μ H = ∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H) →
          Matches (z := z) std P δ (ν + μ) (shiftExp line s) (shiftExp plane s') weight := by
  obtain ⟨C, vb, x, β, e, t, hw, hν, hl, hs⟩ := h
  refine ⟨x, β, fun s s' μ hμ => ⟨C, vb, x, β, e, t, hw, fun H => ?_, hl, fun i => hs i⟩⟩
  rw [complexDual_add_apply, hν H, hμ H]
  simp only [shiftExp_snd, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]
  ring

end OrthoBlocks

/-- The block data with the exponents of the `GL_1(ℝ)` blocks shifted by `s` and those of the
`GL_2(ℝ)` blocks by `s'`. -/
def BCData.twist {b : SplitBC.Family} (D : BCData b) (s : Fin D.lines → ℝ)
    (s' : Fin D.planes → ℝ) : BCData b :=
  { D with line := shiftExp D.line s, plane := shiftExp D.plane s' }

/-- The even orthogonal block data with shifted exponents. -/
def EvenData.twist {η : Bool} (D : EvenData η) (s : Fin D.lines → ℝ) (s' : Fin D.planes → ℝ) :
    EvenData η :=
  { D with line := shiftExp D.line s, plane := shiftExp D.plane s' }

/-- The unitary block data with the exponents of the `GL_1(ℂ)` blocks shifted by `s`. -/
def UData.twist {N : ℕ} (D : UData N) (s : Fin D.blocks → ℝ) : UData N :=
  { D with block := shiftExp D.block s }

theorem BCData.Matches.twist {b : SplitBC.Family} {D : BCData b} {n : ℕ}
    {P : ParabolicPair (ClassicalForm.bcReal b n)}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : D.Matches P δ ν) :
    ∃ (x : Fin D.lines → P.splitPart →ₗ[ℝ] ℝ) (β : Fin D.planes → P.splitPart →ₗ[ℝ] ℝ),
      ∀ (s : Fin D.lines → ℝ) (s' : Fin D.planes → ℝ) (μ : P.ComplexDual),
        (∀ H, μ H = ∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H) →
          (D.twist s s').Matches P δ (ν + μ) :=
  OrthoBlocks.Matches.twist h

theorem EvenData.Matches.twist {η : Bool} {D : EvenData η} {m : ℕ}
    {P : ParabolicPair (ClassicalForm.specialReal m (!η))}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : D.Matches P δ ν) :
    ∃ (x : Fin D.lines → P.splitPart →ₗ[ℝ] ℝ) (β : Fin D.planes → P.splitPart →ₗ[ℝ] ℝ),
      ∀ (s : Fin D.lines → ℝ) (s' : Fin D.planes → ℝ) (μ : P.ComplexDual),
        (∀ H, μ H = ∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H) →
          (D.twist s s').Matches P δ (ν + μ) :=
  OrthoBlocks.Matches.twist h

/-- The unitary analogue of `OrthoBlocks.Matches.twist`. -/
theorem UData.Matches.twist {N : ℕ} {D : UData N} {P : ParabolicPair (ClassicalForm.unitaryReal N)}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : D.Matches P δ ν) :
    ∃ β : Fin D.blocks → P.splitPart →ₗ[ℝ] ℝ,
      ∀ (s : Fin D.blocks → ℝ) (μ : P.ComplexDual), (∀ H, μ H = ∑ j, 2 * I * s j * β j H) →
        (D.twist s).Matches P δ (ν + μ) := by
  obtain ⟨C, vb, β, e, t, hw, hν, hl⟩ := h
  refine ⟨β, fun s μ hμ => ⟨C, vb, β, e, t, hw, fun H => ?_, hl⟩⟩
  rw [complexDual_add_apply, hν H, hμ H]
  simp only [UData.twist, shiftExp_snd, Complex.ofReal_add, mul_add, add_mul,
    Finset.sum_add_distrib]
  rfl

/-! ## Parameters of twisted induced representations -/

theorem re_twist_eq_zero {k l : ℕ} {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (x : Fin k → 𝔞 →ₗ[ℝ] ℝ) (β : Fin l → 𝔞 →ₗ[ℝ] ℝ) (s : Fin k → ℝ) (s' : Fin l → ℝ) (H : 𝔞) :
    (∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H).re = 0 := by
  simp [Complex.re_sum]

/-- Given the tempered induction statement, the irreducible subrepresentations of the induced
representation from basic data twisted by `μ = Σ_i i s_i x_i + Σ_j 2 i s'_j β_j` have the
parameter of the shifted block data. -/
theorem BCData.isBCParameter_twist (hI : InductionStatement.{w}) {b : SplitBC.Family} {m : ℕ}
    {P : ParabolicPair (ClassicalForm.bcReal b (m + 1))}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual} {D : BCData b}
    (h : D.rank = m + 1) (hb : P.IsBasicData δ ν) (hre : ∀ a, (ν a).re = 0)
    (hm : D.Matches P δ ν) :
    ∃ (x : Fin D.lines → P.splitPart →ₗ[ℝ] ℝ) (β : Fin D.planes → P.splitPart →ₗ[ℝ] ℝ),
      ∀ (s : Fin D.lines → ℝ) (s' : Fin D.planes → ℝ) (μ : P.ComplexDual),
        (∀ H, μ H = ∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H) →
        ∀ π : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ), π.IsIrreducible →
          IsSubrepresentation π (P.normalizedInduction δ (ν + μ)) →
            IsBCParameter b m π ((D.twist s s').parameter h) := by
  obtain ⟨x, β, hx⟩ := hm.twist
  refine ⟨x, β, fun s s' μ hμ π hπ hsub => hI.1 b m P δ (ν + μ) (D.twist s s') h π hb
    (fun H => ?_) (hx s s' μ hμ) hπ hsub⟩
  rw [complexDual_add_apply, Complex.add_re, hre H, hμ H, re_twist_eq_zero, add_zero]

theorem EvenData.isEvenParameter_twist (hI : InductionStatement.{w}) {m : ℕ} {η : Bool}
    {P : ParabolicPair (ClassicalForm.specialReal m (!η))}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual} {D : EvenData η}
    (h : D.rank = m + 1) (hb : P.IsBasicData δ ν) (hre : ∀ a, (ν a).re = 0)
    (hm : D.Matches P δ ν) :
    ∃ (x : Fin D.lines → P.splitPart →ₗ[ℝ] ℝ) (β : Fin D.planes → P.splitPart →ₗ[ℝ] ℝ),
      ∀ (s : Fin D.lines → ℝ) (s' : Fin D.planes → ℝ) (μ : P.ComplexDual),
        (∀ H, μ H = ∑ i, I * s i * x i H + ∑ j, 2 * I * s' j * β j H) →
        ∀ π : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ), π.IsIrreducible →
          IsSubrepresentation π (P.normalizedInduction δ (ν + μ)) →
            IsEvenParameter m η π ((D.twist s s').parameter h) := by
  obtain ⟨x, β, hx⟩ := hm.twist
  refine ⟨x, β, fun s s' μ hμ π hπ hsub => hI.2.1 m η P δ (ν + μ) (D.twist s s') h π hb
    (fun H => ?_) (hx s s' μ hμ) hπ hsub⟩
  rw [complexDual_add_apply, Complex.add_re, hre H, hμ H, re_twist_eq_zero, add_zero]

theorem UData.isUnitaryParameter_twist (hI : InductionStatement.{w}) {N : ℕ}
    {P : ParabolicPair (ClassicalForm.unitaryReal N)}
    {δ : HilbertRepresentation.{0, w} P.zeroLeviSubgroup} {ν : P.ComplexDual} {D : UData N}
    (hb : P.IsBasicData δ ν) (hre : ∀ a, (ν a).re = 0) (hm : D.Matches P δ ν) :
    ∃ β : Fin D.blocks → P.splitPart →ₗ[ℝ] ℝ,
      ∀ (s : Fin D.blocks → ℝ) (μ : P.ComplexDual), (∀ H, μ H = ∑ j, 2 * I * s j * β j H) →
        ∀ π : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N),
          π.IsIrreducible → IsSubrepresentation π (P.normalizedInduction δ (ν + μ)) →
            IsUnitaryParameter N π (D.twist s).parameter := by
  obtain ⟨β, hx⟩ := hm.twist
  refine ⟨β, fun s μ hμ π hπ hsub => hI.2.2 N P δ (ν + μ) (D.twist s) π hb
    (fun H => ?_) (hx s μ hμ) hπ hsub⟩
  rw [complexDual_add_apply, Complex.add_re, hre H, hμ H]
  simp [Complex.re_sum]

/-! ## Conjugation by the normalizer -/

/-- **Conjugation.** Let `g` be an element of the general linear group normalizing the classical
group (`h ∈ G ↔ g h g⁻¹ ∈ G`), and let an isometric equivalence `e` intertwine `π(h)` with
`π'(g h g⁻¹)`. Then `π` and `π'` have the same parameters. For `SO_{2n}` and `g` in the full
orthogonal group this is `ReflectionStatement`. -/
def NormalizerStatement : Prop :=
  (∀ (b : SplitBC.Family) (m : ℕ) (g : GeneralLinear (SplitBC.size b (m + 1)) ℝ),
    (∀ h, h ∈ SplitBC.points b (m + 1) ℝ ↔ g * h * g⁻¹ ∈ SplitBC.points b (m + 1) ℝ) →
    ∀ (π π' : HilbertRepresentation.{0, w} (SplitBC.points b (m + 1) ℝ))
      (e : π.Space ≃ₗᵢ[ℂ] π'.Space),
      (∀ (h h' : SplitBC.points b (m + 1) ℝ),
        (h' : GeneralLinear (SplitBC.size b (m + 1)) ℝ) = g * h * g⁻¹ →
          ∀ x, e (π.action h x) = π'.action h' (e x)) →
      ∀ φ, IsBCParameter b m π φ → IsBCParameter b m π' φ) ∧
  (∀ (m : ℕ) (η : Bool) (g : GeneralLinear (SplitBC.size .sp (m + 1)) ℝ),
    (∀ h, h ∈ ClassicalForm.evenSO m (!η) ℝ ↔ g * h * g⁻¹ ∈ ClassicalForm.evenSO m (!η) ℝ) →
    ∀ (π π' : HilbertRepresentation.{0, w} (ClassicalForm.evenSO m (!η) ℝ))
      (e : π.Space ≃ₗᵢ[ℂ] π'.Space),
      (∀ (h h' : ClassicalForm.evenSO m (!η) ℝ),
        (h' : GeneralLinear (SplitBC.size .sp (m + 1)) ℝ) = g * h * g⁻¹ →
          ∀ x, e (π.action h x) = π'.action h' (e x)) →
      ∀ φ, IsEvenParameter m η π φ → IsEvenParameter m η π' φ) ∧
  ∀ (N : ℕ) (g : GeneralLinear N ℂ),
    (∀ h, h ∈ QuasiSplitUnitary.groupOf Complex.conjAe N ↔
      g * h * g⁻¹ ∈ QuasiSplitUnitary.groupOf Complex.conjAe N) →
    ∀ (π π' : HilbertRepresentation.{0, w} (QuasiSplitUnitary.groupOf Complex.conjAe N))
      (e : π.Space ≃ₗᵢ[ℂ] π'.Space),
      (∀ (h h' : QuasiSplitUnitary.groupOf Complex.conjAe N),
        (h' : GeneralLinear N ℂ) = g * h * g⁻¹ → ∀ x, e (π.action h x) = π'.action h' (e x)) →
      ∀ φ, IsUnitaryParameter N π φ → IsUnitaryParameter N π' φ

/-- Conjugation by any isometry preserves the subgroup of determinant one. -/
theorem evenSO_conjugate (m : ℕ) (s : Bool) (g : ClassicalForm.evenO m s ℝ)
    (h : GeneralLinear (SplitBC.size .sp (m + 1)) ℝ) :
    h ∈ ClassicalForm.evenSO m s ℝ ↔ g * h * g⁻¹ ∈ ClassicalForm.evenSO m s ℝ := by
  let O := ClassicalForm.evenO m s ℝ
  have forward (a : O) (b : GeneralLinear (SplitBC.size .sp (m + 1)) ℝ)
      (hb : b ∈ ClassicalForm.evenSO m s ℝ) :
      (a : GeneralLinear _ ℝ) * b * (a : GeneralLinear _ ℝ)⁻¹ ∈ ClassicalForm.evenSO m s ℝ := by
    refine ⟨O.mul_mem (O.mul_mem a.property hb.1) (O.inv_mem a.property), ?_⟩
    have hbdet : GeneralLinear.determinant b = 1 := hb.2
    change GeneralLinear.determinant ((a : GeneralLinear _ ℝ) * b * (a : GeneralLinear _ ℝ)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hbdet,
      mul_one, mul_inv_cancel]
  refine ⟨forward g h, fun hg => ?_⟩
  simpa only [Subgroup.coe_inv, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one] using forward g⁻¹ _ hg

/-- The even orthogonal case of normalizer invariance gives reflection invariance. -/
theorem reflection_of_normalizer (hN : NormalizerStatement.{w}) : ReflectionStatement.{w} := by
  intro m η g
  exact hN.2.1 m η g (evenSO_conjugate m (!η) g)

end Langlands.Endoscopy.Real.TemperedParameter

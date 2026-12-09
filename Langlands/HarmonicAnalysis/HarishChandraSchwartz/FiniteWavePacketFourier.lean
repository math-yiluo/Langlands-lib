import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitWavePacketFourier

/-! # The pairing and Fourier transform of a finite sum of wave packets -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open scoped ComplexConjugate

namespace Langlands.HarishChandraSchwartz

universe u uV

section Pairing

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {A : Subgroup G} (hA : IsClosed (A : Set G))
  [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  {μA : Measure A} [SFinite μA] [μA.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μA]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG] {ν : Measure (LeftQuotient A)}
  {ι : Type*} {O : ι → Type*} [∀ w, MeasurableSpace (O w)] (ρ : ∀ w, Measure (O w))

include hA in
/-- **The pairing of a function with central character `η` and a finite sum of wave packets.**
Let `K(a g) = η(a) K(g)` and, for every `w` in a finite set `W`, `e_w(ω)(a g) = cc_w(ω)(a)
e_w(ω)(g)` for `a ∈ A` and `ω` in a measure space `O_w`. Suppose that for every `w ∈ W` and `g`
the integrand `a ↦ η(a⁻¹) ∫_{O_w} e_w(ω)(g) cc_w(ω)(a) dω` is integrable on `A` with integral
`c ∑_{ω ∈ S_w} e_w(ω)(g)` over a finite set `S_w`. Then for `f(g) = ∑_{w ∈ W} ∫_{O_w} e_w(ω)(g) dω`,
`∫_G conj(K) f = c ∑_{w ∈ W} ∑_{ω ∈ S_w} ∫_{A\G} conj(K(q̇)) e_w(ω)(q̇) dν(q)`. Only the sum `f`,
not each packet, is assumed integrable against `conj K`. -/
theorem integral_conj_mul_sum_integral_eq_sum_finsum [MeasurableMul A]
    (hν : IsCompatible A μG μA ν)
    {eta : A →* Circle} (hη : Measurable fun a => (eta a : ℂ))
    {K : G → ℂ} (hK : ∀ (a : A) (g : G), K ((a : G) * g) = (eta a : ℂ) * K g)
    (W : Finset ι) {e : ∀ w, O w → G → ℂ} {cc : ∀ w, O w → A →* Circle}
    (he : ∀ w ω (a : A) (g : G), e w ω ((a : G) * g) = (cc w ω a : ℂ) * e w ω g)
    (hint : Integrable (fun g => conj (K g) * ∑ w ∈ W, ∫ ω, e w ω g ∂ρ w) μG)
    {c : ℂ} {S : ∀ w, Set (O w)} (hS : ∀ w, (S w).Finite)
    (hintA : ∀ w ∈ W, ∀ g, Integrable (fun a => ((eta a⁻¹ : Circle) : ℂ) *
      ∫ ω, e w ω g * (cc w ω a : ℂ) ∂ρ w) μA)
    (hinv : ∀ w ∈ W, ∀ g, ∫ a, ((eta a⁻¹ : Circle) : ℂ) *
      ∫ ω, e w ω g * (cc w ω a : ℂ) ∂ρ w ∂μA = c * ∑ᶠ ω ∈ S w, e w ω g)
    (hintS : ∀ w ∈ W, ∀ ω ∈ S w,
      Integrable (fun q : LeftQuotient A => conj (K q.out) * e w ω q.out) ν) :
    ∫ g, conj (K g) * ∑ w ∈ W, ∫ ω, e w ω g ∂ρ w ∂μG =
      c * ∑ w ∈ W, ∑ᶠ ω ∈ S w, ∫ q, conj (K q.out) * e w ω q.out ∂ν := by
  have hχv : ∀ a, (((Circle.toUnits.comp eta) a : ℂˣ) : ℂ) = (eta a : ℂ) := fun a => rfl
  have hχ : IsUnitaryCharacter (Circle.toUnits.comp eta) :=
    ⟨fun a => by rw [hχv, Circle.norm_coe], by simpa only [hχv] using hη⟩
  rw [← integral_centralProjection_mul_conj hA hν hχ (K := K)
    (fun a g => by rw [hK, hχv]) hint]
  have hproj : ∀ g, centralProjection μA (Circle.toUnits.comp eta)
      (fun g => ∑ w ∈ W, ∫ ω, e w ω g ∂ρ w) g = c * ∑ w ∈ W, ∑ᶠ ω ∈ S w, e w ω g := by
    intro g
    have hpt : ∀ a : A, (((Circle.toUnits.comp eta a)⁻¹ : ℂˣ) : ℂ) *
        ∑ w ∈ W, ∫ ω, e w ω ((a : G) * g) ∂ρ w =
        ∑ w ∈ W, ((eta a⁻¹ : Circle) : ℂ) * ∫ ω, e w ω g * (cc w ω a : ℂ) ∂ρ w := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [he, Units.val_inv_eq_inv_val, hχv, map_inv, Circle.coe_inv]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    unfold centralProjection
    simp_rw [hpt]
    rw [integral_finsetSum _ fun w hw => hintA w hw g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw => hinv w hw g
  simp_rw [hproj]
  have hfinq : ∀ q : LeftQuotient A, ∑ w ∈ W, ∑ᶠ ω ∈ S w, e w ω q.out =
      ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset, e w ω q.out := fun q =>
    Finset.sum_congr rfl fun w _ => finsum_mem_eq_finite_toFinset_sum _ (hS w)
  have hfinI : ∑ w ∈ W, ∑ᶠ ω ∈ S w, ∫ q, conj (K q.out) * e w ω q.out ∂ν =
      ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset, ∫ q, conj (K q.out) * e w ω q.out ∂ν :=
    Finset.sum_congr rfl fun w _ => finsum_mem_eq_finite_toFinset_sum _ (hS w)
  calc ∫ q, (c * ∑ w ∈ W, ∑ᶠ ω ∈ S w, e w ω q.out) * conj (K q.out) ∂ν
      = ∫ q, ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset, c * (conj (K q.out) * e w ω q.out) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        simp only [hfinq q, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset, c * ∫ q, conj (K q.out) * e w ω q.out ∂ν := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rw [integral_finsetSum]
          · exact Finset.sum_congr rfl fun ω _ => integral_const_mul _ _
          · intro ω hω
            exact (hintS w hw ω ((hS w).mem_toFinset.mp hω)).const_mul c
        · intro w hw
          exact integrable_finsetSum _ fun ω hω =>
            (hintS w hw ω ((hS w).mem_toFinset.mp hω)).const_mul c
    _ = c * ∑ w ∈ W, ∑ᶠ ω ∈ S w, ∫ q, conj (K q.out) * e w ω q.out ∂ν := by
        rw [hfinI, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm

end Pairing

section ReadOff

open Langlands.Plancherel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  [Nonempty (CompactOpenSubgroup G)]
  {A : Subgroup G} (hA : IsClosed (A : Set G))
  [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  {μA : Measure A} [SFinite μA] [μA.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μA]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
  [μG.IsMulRightInvariant] [μG.IsInvInvariant] {ν : Measure (LeftQuotient A)}
  {ι : Type*} {O : ι → Type*} [∀ w, MeasurableSpace (O w)] (ρ : ∀ w, Measure (O w))

include hA in
/-- **Reading off the Fourier transform of a finite sum of wave packets.** Let `P` be an
admissible representation of `G` with tempered coefficients on which the central subgroup `A`
acts by `η`, `b` a positive invariant form on `P` and `d ≠ 0`. Let `f ∈ C(G)` be
`f(g) = ∑_{w ∈ W} ∫_{O_w} e_w(ω)(g) dω`, where the functions `e_w(ω)` satisfy the hypotheses
of `integral_conj_mul_sum_integral_eq_sum_finsum` with constant `c` and finite sets `S_w`.
Suppose that for `ω ∈ S_w` and every `ψ' ∈ P ⊗ P̃` the function
`q ↦ conj((E ψ')(q̇)) e_w(ω)(q̇)` is integrable on `A\G` with integral
`d⁻¹ (ψ', T_w(ω))` for some `T_w(ω) ∈ P ⊗ P̃`, the form being induced by `b`. Then the Fourier
transform of `f` with factor `d` at `P` is `c ∑_{w ∈ W} ∑_{ω ∈ S_w} T_w(ω)`. -/
theorem coefficientFourierTransform_eq_smul_sum_finsum [MeasurableMul A]
    (hAc : A ≤ Subgroup.center G) (hν : IsCompatible A μG μA ν)
    {Ξ σ : G → ℝ} (P : SmoothRep.{0, u, uV} ℂ G) (hw : L2Weights μG Ξ σ)
    (hP : IsAdmissible P.representation) (hT : HasTemperedCoefficients Ξ σ P.representation)
    (hΞ : ∀ g, Ξ g⁻¹ = Ξ g) (hσ : ∀ g, σ g⁻¹ = σ g)
    (b : InvariantPositiveForm P.representation) {d : ℝ} (hd : d ≠ 0)
    {eta : A →* Circle} (hη : Measurable fun a => (eta a : ℂ))
    (hPη : ∀ (a : A) (x : P), P.representation a x = (eta a : ℂ) • x)
    (W : Finset ι) {e : ∀ w, O w → G → ℂ} {cc : ∀ w, O w → A →* Circle}
    (he : ∀ w ω (a : A) (g : G), e w ω ((a : G) * g) = (cc w ω a : ℂ) * e w ω g)
    (f : Space Ξ σ) (hf : ∀ g, f g = ∑ w ∈ W, ∫ ω, e w ω g ∂ρ w)
    {c : ℂ} {S : ∀ w, Set (O w)} (hS : ∀ w, (S w).Finite)
    (hintA : ∀ w ∈ W, ∀ g, Integrable (fun a => ((eta a⁻¹ : Circle) : ℂ) *
      ∫ ω, e w ω g * (cc w ω a : ℂ) ∂ρ w) μA)
    (hinv : ∀ w ∈ W, ∀ g, ∫ a, ((eta a⁻¹ : Circle) : ℂ) *
      ∫ ω, e w ω g * (cc w ω a : ℂ) ∂ρ w ∂μA = c * ∑ᶠ ω ∈ S w, e w ω g)
    (Tw : ∀ w, O w → CoefficientTensor P)
    (hpair : ∀ w ∈ W, ∀ ω ∈ S w, ∀ ψ' : CoefficientTensor P,
      Integrable (fun q : LeftQuotient A =>
        conj (coefficientTensorMap P ψ' q.out) * e w ω q.out) ν ∧
      ∫ q, conj (coefficientTensorMap P ψ' q.out) * e w ω q.out ∂ν =
        ((d : ℂ))⁻¹ *
          (coefficientTensorInvariantForm P CompactOpenSubgroup.cofinal hP b).inner ψ'
            (Tw w ω)) :
    coefficientFourierTransform P hw hP hT hΞ hσ d f =
      c • ∑ w ∈ W, ∑ᶠ ω ∈ S w, Tw w ω := by
  have hd' : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hf' : (⇑f : G → ℂ) = fun g => ∑ w ∈ W, ∫ ω, e w ω g ∂ρ w := funext hf
  rw [coefficientFourierTransform_eq_smul_of_forall_integral P hw hP hT hΞ hσ b d f
    (c * ((d : ℝ) : ℂ)⁻¹) (∑ w ∈ W, ∑ᶠ ω ∈ S w, Tw w ω) fun ψ' => ?_]
  · rw [mul_left_comm, mul_inv_cancel₀ hd', mul_one]
  set B := coefficientTensorInvariantForm P CompactOpenSubgroup.cofinal hP b with hB
  have hint := integrable_conj_coefficientTensorMap_mul P hw hP hT ψ' f
  rw [hf'] at hint
  have hK : ∀ (a : A) (g : G), coefficientTensorMap P ψ' ((a : G) * g) =
      (eta a : ℂ) * coefficientTensorMap P ψ' g := by
    intro a g
    rw [← Subgroup.mem_center_iff.mp (hAc a.2) g]
    exact coefficientTensorMap_mul_of_central A (χ := Circle.toUnits.comp eta) hPη ψ' g a
  rw [hf', integral_conj_mul_sum_integral_eq_sum_finsum hA ρ hν hη hK W he hint hS hintA hinv
    fun w hw ω hω => (hpair w hw ω hω ψ').1]
  let L : CoefficientTensor P →+ ℂ := AddMonoidHom.mk' (fun y => B.inner ψ' y)
    fun y z => B.add_right ψ' y z
  have hL : ∀ y, L y = B.inner ψ' y := fun y => rfl
  have hfin : ∑ w ∈ W, ∑ᶠ ω ∈ S w, Tw w ω = ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset, Tw w ω :=
    Finset.sum_congr rfl fun w _ => finsum_mem_eq_finite_toFinset_sum _ (hS w)
  have hfinI : ∑ w ∈ W, ∑ᶠ ω ∈ S w,
      ∫ q, conj (coefficientTensorMap P ψ' q.out) * e w ω q.out ∂ν =
      ∑ w ∈ W, ∑ ω ∈ (hS w).toFinset,
        ∫ q, conj (coefficientTensorMap P ψ' q.out) * e w ω q.out ∂ν :=
    Finset.sum_congr rfl fun w _ => finsum_mem_eq_finite_toFinset_sum _ (hS w)
  rw [hfin, hfinI, ← hL, map_sum, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [hL, (hpair w hw ω ((hS w).mem_toFinset.mp hω) ψ').2]

end ReadOff

section CoefficientPairing

open Langlands.Plancherel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G)
  [MeasurableSpace (G ⧸ A)] [BorelSpace (G ⧸ A)]
  (μ : Measure (G ⧸ A)) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
  [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
  {ν : Measure (LeftQuotient A)} (hνμ : ν.map (normalLeftQuotientHomeomorph A) = μ)
  {eta : A →* Circle} {P B : SmoothRep.{0, u, uV} ℂ G}
  (hPη : ∀ (a : A) (x : P), P.representation a x = (eta a : ℂ) • x)
  (hBη : ∀ (a : A) (x : B), B.representation a x = (eta a : ℂ) • x)
  (hsqP : IsSquareIntegrableModCentralSubgroup A hA P.representation μ)
  (hiP : P.representation.IsIrreducible)
  (hsqB : IsSquareIntegrableModCentralSubgroup A hA B.representation μ)

include hcof hνμ hPη hBη hsqP hiP hsqB in
/-- For irreducible representations `B` and `P`, square integrable modulo the central subgroup
`A` and on which `A` acts by the same character, `q ↦ conj((E ψ')(q̇)) (E τ)(q̇)` is integrable
on `A\G` for all coefficient tensors `ψ'` of `P` and `τ` of `B`. -/
theorem integrable_conj_coefficientTensorMap_mul_leftQuotient (ψ' : CoefficientTensor P)
    (τ : CoefficientTensor B) :
    Integrable (fun q : LeftQuotient A =>
      conj (coefficientTensorMap P ψ' q.out) * coefficientTensorMap B τ q.out) ν := by
  obtain ⟨bP⟩ := isUnitarizable_of_isSquareIntegrable A hA μ
    (χ := Circle.toUnits.comp eta) hPη hcof hsqP hiP
  exact integrable_leftQuotient_of_hermitianCoefficientIntegrand A μ hνμ
    (χ := Circle.toUnits.comp eta) hBη hPη (fun a => Circle.norm_coe _) ψ' τ
    (integrable_hermitianCoefficientIntegrand A hA μ hcof _ _ _ hsqB hsqP bP ψ' τ)

include hcof hνμ hPη hBη hsqP hiP hsqB in
/-- **Hermitian III.1 (2) on `A\G`**: if moreover `B` is irreducible and not equivalent to
`P`, then `∫_{A\G} conj((E ψ')(q̇)) (E τ)(q̇) dν(q) = 0`. -/
theorem integral_conj_coefficientTensorMap_mul_leftQuotient_eq_zero
    (hiB : B.representation.IsIrreducible)
    (hne : IsEmpty (B.representation.Equiv P.representation)) (ψ' : CoefficientTensor P)
    (τ : CoefficientTensor B) :
    ∫ q, conj (coefficientTensorMap P ψ' q.out) * coefficientTensorMap B τ q.out ∂ν = 0 := by
  rw [integral_leftQuotient_eq_hermitianCoefficientPairing A μ hνμ
    (χ := Circle.toUnits.comp eta) hBη hPη (fun a => Circle.norm_coe _)]
  exact hermitianCoefficientPairing_eq_zero A hA μ hcof _ _ _ hsqB hsqP hiB hiP hne ψ' τ

include hνμ hBη in
/-- **Hermitian III.1 (3) on `A\G` for equivalent representations**: for an equivalence
`ε : B ≃ P`, `∫_{A\G} conj((E ψ')(q̇)) (E τ)(q̇) dν(q) = d(P)⁻¹ (ψ', ε_* τ)`, the form on
`P ⊗ P̃` being induced by a positive invariant form `b` on `P`. -/
theorem integral_conj_coefficientTensorMap_mul_leftQuotient_of_equiv
    (ε : B.representation.Equiv P.representation) (b : InvariantPositiveForm P.representation)
    (ψ' : CoefficientTensor P) (τ : CoefficientTensor B) :
    ∫ q, conj (coefficientTensorMap P ψ' q.out) * coefficientTensorMap B τ q.out ∂ν =
      ((formalDegree A hA μ (χ := Circle.toUnits.comp eta) hPη hcof hsqP hiP : ℝ) : ℂ)⁻¹ *
        (coefficientTensorInvariantForm P hcof hsqP.1 b).inner ψ'
          (coefficientTensorCongr ε τ) := by
  rw [integral_leftQuotient_eq_hermitianCoefficientPairing A μ hνμ
    (χ := Circle.toUnits.comp eta) hBη hPη (fun a => Circle.norm_coe _)]
  exact hermitianCoefficientPairing_eq_inner_of_equiv A hA μ hcof _ _ _ ε hsqP hiP b ψ' τ

end CoefficientPairing

end Langlands.HarishChandraSchwartz

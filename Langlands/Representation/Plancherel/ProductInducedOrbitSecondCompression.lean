import Langlands.Representation.Plancherel.ProductInducedOrbitCoefficientSmoothness
import Langlands.Representation.Plancherel.ProductInducedOrbitFixedDimension
import Langlands.Representation.Jacquet.StableCompressionPropagation
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartRecurrence

/-! # Orbit coefficients along inverse powers as matrix coefficients of a compression

Let `s` be a smooth section over a unitary orbit of product-induced coefficient objects, fixed
by a compact open subgroup `H` in both factors, and let `b` be an Iwahori contraction for `H`.
At a representative `A` of the orbit, the values `g ↦ E(s)_A(b⁻ⁿ)` of the orbit coefficient
are the matrix coefficients `ℓ_A(T_Aⁿ v_A)` of the compression `T_A` of `(1, b)` on the
`H × H`-fixed vectors of the fiber at `A`, with `v_A = s(A)` and `ℓ_A` the value at `1` of
the coefficient. Every nonzero eigenvalue `μ` of `T_A` is a compression eigenvalue of `b` on
the normalized induction of the contragredient of `A`, and therefore gives a central exponent
`χ` of the normalized Jacquet module with `χ(b) = δ^{-1/2}(b) μ`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open CategoryTheory MeasureTheory
open scoped NNReal TensorProduct

namespace Langlands.Jacquet

universe uG uV

/-- **A compression eigenvalue gives a central exponent.** Let `z` be central in `M` and an
Iwahori contraction for `K`. Every nonzero eigenvalue `μ` of the compression of `z` on the
`K`-fixed vectors of an admissible representation `A` is, up to the factor
`δ^{-1/2}(z)`, the value at `z` of a central exponent `χ` of the normalized Jacquet module of
`A` along `N`: `χ(z) = δ^{-1/2}(z) μ`. -/
theorem exists_centralExponent_of_compression_hasEigenvalue
    {Γ : Type uG} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
    [NonarchimedeanGroup Γ] (N M Nbar : Subgroup Γ)
    (hN : IsClosed (N : Set Γ)) (hMN : M ≤ Subgroup.normalizer N)
    (hbasis : HasIwahoriContractionBasis N M Nbar)
    (A : SmoothRep.{0, uG, uV} ℂ Γ) (hA : A.IsAdmissible)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (z : Subgroup.center M)
    (h : IsIwahoriContraction K N M Nbar ((z : M) : Γ))
    {μ : ℂ} (hμ0 : μ ≠ 0)
    (hμ : (compressedAction A.representation hA.1 K hK ((z : M) : Γ)).HasEigenvalue μ) :
    ∃ χ : Subgroup.center M →* ℂˣ,
      IsCentralExponent
        ((Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A).representation χ ∧
      (χ z : ℂ) = (HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  obtain ⟨heigen, hx0⟩ := hx
  let Q := (Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A
  have hQ : Q.IsAdmissible :=
    Aubert.General.isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
      N M Nbar hN hMN hbasis A hA
  let σ : Representation ℂ M (Jacquet.Localization.Coinvariants A.representation N 1) :=
    Langlands.twist (HaarModulus.closedInverseHalfCharacter N hN M hMN)
      (Jacquet.Localization.action A.representation N 1 M hMN
        (Jacquet.Localization.isInvariant_one N M hMN))
  have hσ : IsAdmissible σ := hQ
  let y := Jacquet.Localization.mk A.representation N 1 (x : A)
  have hy : y ≠ 0 := by
    intro hy
    have hm := jacquet_mk_ne_zero_of_compression_eigenvector A.representation hA.1
      K hK N M Nbar hMN ((z : M) : Γ) h hμ0 x hx0 heigen
    apply hm
    have ht := congrArg (Jacquet.Localization.trivialEquiv A.representation N M hMN) hy
    simpa only [y, map_zero, Jacquet.Localization.trivialEquiv_mk] using ht
  have hmk : Jacquet.mk A.representation N (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A) := by
    rw [← Jacquet.action_mk A.representation N M hMN (z : M)]
    rw [← mk_compressedAction_of_iwahoriContraction A.representation hA.1 hK h hMN x]
    simp only [heigen, SetLike.val_smul, map_smul]
  have hloc :
      Jacquet.Localization.mk A.representation N 1
          (A.representation ((z : M) : Γ) (x : A)) = μ • y := by
    apply (Jacquet.Localization.trivialEquiv A.representation N M hMN).injective
    rw [map_smul]
    change Jacquet.mk A.representation N
        (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A)
    exact hmk
  have hyeigen : σ (z : M) y =
      ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y := by
    change (HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) •
      Jacquet.Localization.mk A.representation N 1
        (A.representation ((z : M) : Γ) (x : A)) = _
    rw [hloc, smul_smul]
  obtain ⟨χ, hχ, hχz⟩ := exists_centralExponent_of_generalized_eigenvector σ hσ
    z ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) 1
    hy (by
      rw [pow_one]
      change σ (z : M) y -
        ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y = 0
      exact sub_eq_zero.mpr hyeigen)
  exact ⟨χ, hχ, hχz⟩

end Langlands.Jacquet

namespace Langlands.Plancherel

open Aubert.General Induction CompactInduction Jacquet

universe uG uI uV uJ

variable {G : Type uG} [Group G] [TopologicalSpace G] {P M U : Subgroup G}
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace P]
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hP : IsClosed (P : Set G)) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ p : P, Measure.modularCharacter p =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer p : ℝ≥0))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
  [MeasurableSpace (M ⧸ C)]
  (μ : Measure (M ⧸ C)) [μ.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μ)
  {J : Type uJ} [Fintype J]
  (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))

set_option hygiene false in
local notation "sec" => productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he

set_option hygiene false in
local notation "coefO" => unitaryOrbitCoefficientMap h hU hP K hK hPK hG hδ ν π hν hr C hC μ hsq e

set_option hygiene false in
local notation "fib" A:max => (productInducedCoefficientObject h hU (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indA" A:max => ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indAc" A:max =>
  ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj.contragredient)

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace P] in
/-- The value at a representative `A` of a section fixed by `H` in both factors is fixed by
`H × H` in the fiber at `A`. -/
theorem section_mem_fixedVectors_fiber (he : HasLaurentUnitaryCoordinates ν e)
    (H : OpenSubgroup G)
    (s : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (hs₁ : ∀ k : H, (sec) ((k : G), 1) s = s) (hs₂ : ∀ k : H, (sec) (1, (k : G)) s = s)
    (A : UnitaryOrbitRepresentative ν π) :
    s.val A ∈ fixedVectors (fib A).representation (H.prod H).toSubgroup := by
  rintro ⟨⟨k1, k2⟩, hk⟩
  change (fib A).representation (k1, k2) (s.val A) = s.val A
  have h1 : (sec) (k1, 1) s = s := hs₁ ⟨k1, hk.1⟩
  have h2 : (sec) (1, k2) s = s := hs₂ ⟨k2, hk.2⟩
  have hsplit : ((k1, k2) : G × G) = (k1, 1) * (1, k2) := by simp
  have h3 : (sec) (k1, k2) s = s := by
    rw [hsplit, map_mul, Module.End.mul_apply, h2, h1]
  exact congrArg (fun s' => s'.val A) h3

/-- The value at `1` of the coefficient of an `H × H`-fixed vector of the fiber at a
representative `A`. -/
def fixedFiberIdentityCoefficient (A : UnitaryOrbitRepresentative ν π) (H : OpenSubgroup G) :
    fixedVectors (fib A).representation (H.prod H).toSubgroup →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1) ∘ₗ (LocallyConstant.coeFnₗ ℂ) ∘ₗ
    (unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A) ∘ₗ
      (fixedVectors (fib A).representation (H.prod H).toSubgroup).subtype

include hG hδ in
/-- **Orbit coefficients along inverse powers of an Iwahori contraction.** Let `s` be a section
fixed by `H` in both factors and `b` an Iwahori contraction for `H`. At the orbit point of a
representative `A`, the value of the orbit coefficient of `s` at `b⁻ⁿ` is the value at `1` of
the coefficient of `T_Aⁿ s(A)`, where `T_A` is the compression of `(1, b)` on the
`H × H`-fixed vectors of the fiber at `A`. -/
theorem unitaryOrbitCoefficient_inv_pow_eq_fixedFiber
    (he : HasLaurentUnitaryCoordinates ν e) (H : OpenSubgroup G) (hH : IsCompact (H : Set G))
    {N L Nbar : Subgroup G} {b : G} (hb : IsIwahoriContraction H N L Nbar b)
    (s : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (hs₁ : ∀ k : H, (sec) ((k : G), 1) s = s) (hs₂ : ∀ k : H, (sec) (1, (k : G)) s = s)
    (A : UnitaryOrbitRepresentative ν π) (n : ℕ) :
    coefO s (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A) (b ^ n)⁻¹ =
      fixedFiberIdentityCoefficient h hU hP K hK hPK hG hδ ν π hr A H
        ((compressedAction (fib A).representation (fib A).isSmooth (H.prod H)
          (isCompact_prod_self H hH) (1, b) ^ n)
          ⟨s.val A, section_mem_fixedVectors_fiber h hU hP K hK hPK ν π hν hr e he H s hs₁ hs₂ A⟩) := by
  let cA : (fib A) →ₗ[ℂ] G → ℂ := (LocallyConstant.coeFnₗ ℂ).comp
    (unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A)
  have hcA : ∀ (x : G × G) (v : fib A) (g : G),
      cA ((fib A).representation x v) g = cA v (x.2⁻¹ * g * x.1) :=
    fun x v g => CompactInduction.coefficientMap_action h hU A.val.obj K hK hP hr _ hG hδ
      A.val.property.2 x v g
  have key := coefficient_compressedAction_inr_pow (fib A).representation (fib A).isSmooth H hH
    hb cA hcA n
    ⟨s.val A, section_mem_fixedVectors_fiber h hU hP K hK hPK ν π hν hr e he H s hs₁ hs₂ A⟩
  rw [unitaryOrbitCoefficientMap_representative]
  exact key.symm

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace P] in
include hr in
/-- The `H × H`-fixed vectors of each fiber of the orbit are finite-dimensional. (For `H ≤ K`,
the common bound on their dimension by the fixed vectors of the compact picture is
`finrank_fixedVectors_fiber_le`.) -/
theorem finiteDimensional_fixedVectors_fiber
    (hcof : CompactOpenCofinal M) [CompactSpace (Induction.LeftQuotient P)]
    (H : OpenSubgroup G) (hH : IsCompact (H : Set G)) (A : UnitaryOrbitRepresentative ν π) :
    FiniteDimensional ℂ (fixedVectors (fib A).representation (H.prod H).toSubgroup) := by
  have hIA : (indA A).IsAdmissible :=
    normalizedInductionFunctor_obj_isAdmissible h hU hr A.val.obj A.val.property.2
  have hIAc : (indAc A).IsAdmissible :=
    normalizedInductionFunctor_obj_isAdmissible h hU hr _
      ((SmoothRep.isAdmissible_contragredient_iff hcof _).mpr A.val.property.2)
  have := hIA.2 H
  have := hIAc.2 H
  exact (finiteDimensional_fixedVectors_of_tensorEquiv _ _ (indA A).isSmooth (indAc A).isSmooth
    _ (fib A).isSmooth
    (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
    H hH).1

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace P] in
/-- **Eigenvalues of the second-factor compression on a fiber.** Every eigenvalue of the
compression of `(1, b)` on the `H × H`-fixed vectors of the fiber at `A` is an eigenvalue of
the compression of `b` on the `H`-fixed vectors of the normalized induction of the
contragredient of `A`. -/
theorem hasEigenvalue_inducedContragredient_of_fixedFiber
    [CompactSpace (Induction.LeftQuotient P)] (A : UnitaryOrbitRepresentative ν π)
    (H : OpenSubgroup G) (hH : IsCompact (H : Set G)) (b : G) {ev : ℂ}
    (hev : (compressedAction (fib A).representation (fib A).isSmooth (H.prod H)
      (isCompact_prod_self H hH) (1, b)).HasEigenvalue ev) :
    (compressedAction (indAc A).representation (indAc A).isSmooth H hH b).HasEigenvalue ev := by
  obtain ⟨Y, hY⟩ := hev.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hY
  obtain ⟨heig, hY0⟩ := hY
  let x : fixedVectors ((fib A).representation.comp (MonoidHom.inr G G)) H.toSubgroup :=
    ⟨Y, mem_fixedVectors_inr_of_mem_prod Y.property⟩
  have hx : x ≠ 0 := by
    intro hx0
    apply hY0
    exact Subtype.ext (show (Y : fib A) = 0 from congrArg Subtype.val hx0)
  have hxe : compressedAction ((fib A).representation.comp (MonoidHom.inr G G))
      (isSmooth_comp_inr _ (fib A).isSmooth) H hH b x = ev • x := by
    apply Subtype.ext
    rw [← compressedAction_prod_inr_coe (fib A).representation (fib A).isSmooth H hH b Y, heig]
    rfl
  exact hasEigenvalue_of_tensorEquiv_inr (indA A).representation (indAc A).representation
    (fib A).representation (fib A).isSmooth
    (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
    (indAc A).isSmooth H hH b x hx hxe

include hG hδ in
/-- **Continuity of the weak part over the orbit.** Let `s` be a section fixed by `H ≤ K` in
both factors and `b` an Iwahori contraction for `H`. Let `F_ω` be functions on a group `M'`,
right finite under `j : ℤ → M'`, with `F_ω(x j(n)) = c₀ c₁ⁿ E(s)_ω(b⁻ⁿ)` for all large `n`
(the threshold may depend on `ω`), where `c₁ ≠ 0`. Suppose that for every representative `A`
and every eigenvalue `ev` of the compression of `b` on the `H`-fixed vectors of the normalized
induction of the contragredient of `A`, the number `c₁ ev` has absolute value `1` or at most
`θ < 1`. Then `ω ↦ F_ω^w(x)`, the weak part along `j`, is continuous on the orbit. -/
theorem continuous_weakPart_of_unitaryOrbitCoefficient
    (he : HasLaurentUnitaryCoordinates ν e) (hec : Continuous e)
    [CompactSpace (Induction.LeftQuotient P)] (hcof : CompactOpenCofinal M)
    (H : OpenSubgroup G) (hH : IsCompact (H : Set G)) (hHK : H ≤ K)
    {N L Nbar : Subgroup G} {b : G} (hb : IsIwahoriContraction H N L Nbar b)
    (s : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK)
    (hs₁ : ∀ k : H, (sec) ((k : G), 1) s = s) (hs₂ : ∀ k : H, (sec) (1, (k : G)) s = s)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (c₀ c₁ : ℂ) (hc₁ : c₁ ≠ 0)
    (hev : ∀ (A : UnitaryOrbitRepresentative ν π) (ev : ℂ),
      (compressedAction (indAc A).representation (indAc A).isSmooth H hH b).HasEigenvalue ev →
      ‖c₁ * ev‖ = 1 ∨ ‖c₁ * ev‖ ≤ θ)
    {M' : Type*} [Group M'] (j : Multiplicative ℤ →* M')
    (F : discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq) → M' → ℂ)
    (hF : ∀ ω, HarishChandraSchwartz.IsRightFinite j.range (F ω)) (x : M')
    (hFc : ∀ ω, ∃ Nω : ℕ, ∀ n : ℕ, Nω ≤ n →
      F ω (x * j (Multiplicative.ofAdd (n : ℤ))) = c₀ * (c₁ ^ n * coefO s ω (b ^ n)⁻¹)) :
    Continuous fun ω => HarishChandraSchwartz.weakPart j (F ω) x := by
  classical
  choose Aω hAω using unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq
  have hfin : ∀ ω, FiniteDimensional ℂ
      (fixedVectors (fib (Aω ω)).representation (H.prod H).toSubgroup) :=
    fun ω => finiteDimensional_fixedVectors_fiber h hU ν π hr hcof H hH (Aω ω)
  have hD : ∀ ω, Module.finrank ℂ
      (fixedVectors (fib (Aω ω)).representation (H.prod H).toSubgroup) ≤
      Module.finrank ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
        (compactProductFixedSubgroup K H)) :=
    fun ω => (finrank_fixedVectors_fiber_le ν π e h hU K hP hK hν hr hPK (Aω ω) H hHK).2
  have hval : ∀ ω (n : ℕ),
      (c₀ • fixedFiberIdentityCoefficient h hU hP K hK hPK hG hδ ν π hr (Aω ω) H)
        (((c₁ • compressedAction (fib (Aω ω)).representation (fib (Aω ω)).isSmooth (H.prod H)
          (isCompact_prod_self H hH) (1, b)) ^ n)
          ⟨s.val (Aω ω), section_mem_fixedVectors_fiber h hU hP K hK hPK ν π hν hr e he H s
            hs₁ hs₂ (Aω ω)⟩) =
        c₀ * (c₁ ^ n * coefO s ω (b ^ n)⁻¹) := by
    intro ω n
    have h1 := unitaryOrbitCoefficient_inv_pow_eq_fixedFiber h hU hP K hK hPK hG hδ ν π hν hr
      C hC μ hsq e he H hH hb s hs₁ hs₂ (Aω ω) n
    rw [hAω ω] at h1
    rw [h1]
    simp only [smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact mul_left_comm _ _ _
  refine HarishChandraSchwartz.continuous_weakPart_of_compression j F hF x _ 0 hθ0 hθ
    (fun ω => fixedVectors (fib (Aω ω)).representation (H.prod H).toSubgroup) hD
    (fun ω => c₁ • compressedAction (fib (Aω ω)).representation (fib (Aω ω)).isSmooth
      (H.prod H) (isCompact_prod_self H hH) (1, b)) ?_
    (fun ω => c₀ • fixedFiberIdentityCoefficient h hU hP K hK hPK hG hδ ν π hr (Aω ω) H)
    (fun ω => ⟨s.val (Aω ω), section_mem_fixedVectors_fiber h hU hP K hK hPK ν π hν hr e he H s
      hs₁ hs₂ (Aω ω)⟩) ?_ ?_
  · intro ω ev hev'
    obtain ⟨y, hy⟩ := hev'.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hy
    obtain ⟨hyeig, hy0⟩ := hy
    have hCy : compressedAction (fib (Aω ω)).representation (fib (Aω ω)).isSmooth (H.prod H)
        (isCompact_prod_self H hH) (1, b) y = (c₁⁻¹ * ev) • y := by
      have h2 := congrArg (fun w => c₁⁻¹ • w) hyeig
      simp only [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc₁, one_smul] at h2
      exact h2
    have hev2 : (compressedAction (fib (Aω ω)).representation (fib (Aω ω)).isSmooth (H.prod H)
        (isCompact_prod_self H hH) (1, b)).HasEigenvalue (c₁⁻¹ * ev) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hCy, hy0⟩)
    have h3 := hev (Aω ω) _
      (hasEigenvalue_inducedContragredient_of_fixedFiber h hU ν π (Aω ω) H hH b hev2)
    rwa [mul_inv_cancel_left₀ hc₁] at h3
  · intro ω
    obtain ⟨Nω, hN⟩ := hFc ω
    exact ⟨Nω, fun n hn => (hN n hn).trans (hval ω n).symm⟩
  · intro n _
    refine (continuous_const.mul (continuous_const.mul
      (continuous_unitaryOrbitCoefficient h hU hP K hK hPK hG hδ ν π hν hr e C hC μ hsq he hec
        s (b ^ n)⁻¹))).congr fun ω => (hval ω n).symm

end Langlands.Plancherel

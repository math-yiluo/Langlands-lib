import Langlands.Representation.Plancherel.ProductInducedOrbitCoefficientSmoothness
import Langlands.Representation.Plancherel.ProductInducedOrbitFixedDimension
import Langlands.Representation.Jacquet.ProductCompressionDecay
import Langlands.Representation.Jacquet.StableCompressionPropagation
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction

/-! # Uniform compression bounds for orbit coefficients -/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open CategoryTheory MeasureTheory
open scoped NNReal TensorProduct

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

include hG hδ in
/-- Action law for the coefficient map of one fiber. -/
theorem unitaryOrbitRepresentativeCoefficientMap_action
    (A : UnitaryOrbitRepresentative ν π) (x : G × G)
    (F : productInducedCoefficientObject h hU A.val.obj) (g : G) :
    unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A
        ((productInducedCoefficientObject h hU A.val.obj).representation x F) g =
      unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A F
        (x.2⁻¹ * g * x.1) :=
  CompactInduction.coefficientMap_action h hU A.val.obj K hK hP hr _ hG hδ A.val.property.2 x F g

/-- Evaluation of smooth orbit sections at one representative, as an
intertwiner of the first factors. -/
def sectionEvalFirst (he : HasLaurentUnitaryCoordinates ν e) (A : UnitaryOrbitRepresentative ν π) :
    Representation.IntertwiningMap ((sec).comp (MonoidHom.inl G G))
      ((productInducedCoefficientObject h hU A.val.obj).representation.comp (MonoidHom.inl G G)) :=
  ({ toFun := fun q => q.val A
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
      productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK →ₗ[ℂ]
        productInducedCoefficientObject h hU A.val.obj).intertwiningMap_of_isIntertwiningMap
    ((sec).comp (MonoidHom.inl G G))
    ((productInducedCoefficientObject h hU A.val.obj).representation.comp (MonoidHom.inl G G))
    (fun _ _ => rfl)

set_option hygiene false in
local notation "fib" A:max => (productInducedCoefficientObject h hU (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indA" A:max => ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indAc" A:max =>
  ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj.contragredient)

include hG hδ in
/-- Uniform geometric decay of orbit coefficients under first-factor
compression by an Iwahori contraction `b`, normalized by `c₀ ^ (2n)`, when the
compression eigenvalues of `b` on both induced factors are at most `c₀ θ` at
every point of the orbit. -/
theorem exists_unitaryOrbitCoefficient_compression_bound
    (he : HasLaurentUnitaryCoordinates ν e) (hec : Continuous e)
    [CompactSpace (Induction.LeftQuotient P)]
    [CompactSpace (discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq))]
    (hcof : CompactOpenCofinal M)
    (H : OpenSubgroup G) (hH : IsCompact (H : Set G)) (hHK : H ≤ K)
    {N L Nbar : Subgroup G} {b : G} (hb : IsIwahoriContraction H N L Nbar b)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hσ : ∀ (A : UnitaryOrbitRepresentative ν π) (ev : ℂ),
      (compressedAction (indA A).representation (indA A).isSmooth H hH b).HasEigenvalue ev →
      ‖ev‖ ≤ c₀ * θ)
    (hτ : ∀ (A : UnitaryOrbitRepresentative ν π) (ev : ℂ),
      (compressedAction (indAc A).representation (indAc A).isSmooth H hH b).HasEigenvalue ev →
      ‖ev‖ ≤ c₀ * θ)
    (ρ₁ : Representation ℂ G (productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK))
    (hρ₁ : ρ₁ = (sec).comp (MonoidHom.inl G G)) (hρ₁s : IsSmooth ρ₁)
    (c : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK →ₗ[ℂ]
      (discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq) → LocallyConstant G ℂ))
    (hc : c = coefO)
    (q : fixedVectors ρ₁ H.toSubgroup)
    (hq : ∀ k : H, (sec) (1, (k : G)) q.val = q.val) :
    ∃ B : ℝ, ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (ω : discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq)) (n : ℕ),
        ‖c ((compressedAction ρ₁ hρ₁s H hH b ^ n) q).val ω (b ^ n)⁻¹‖ ≤
          c₀ ^ (n + n) * (B * (1 / 2) ^ (n / Q) * (1 / 2) ^ (n / Q)) := by
  classical
  subst hρ₁ hc
  have hsec := productInducedSmoothOrbitRepresentation_isSmooth h hU ν π K hP hK hν hr hPK e he
  set C₁ := compressedAction ((sec).comp (MonoidHom.inl G G)) hρ₁s H hH b with hC₁
  have hIA : ∀ A : UnitaryOrbitRepresentative ν π, (indA A).IsAdmissible :=
    fun A => normalizedInductionFunctor_obj_isAdmissible h hU hr A.val.obj A.val.property.2
  have hIAc : ∀ A : UnitaryOrbitRepresentative ν π, (indAc A).IsAdmissible :=
    fun A => normalizedInductionFunctor_obj_isAdmissible h hU hr _
      ((SmoothRep.isAdmissible_contragredient_iff hcof _).mpr A.val.property.2)
  have hfin : ∀ A : UnitaryOrbitRepresentative ν π,
      FiniteDimensional ℂ (fixedVectors (fib A).representation (H.prod H).toSubgroup) := by
    intro A
    have := (hIA A).2 H
    have := (hIAc A).2 H
    exact (finiteDimensional_fixedVectors_of_tensorEquiv _ _ (indA A).isSmooth (indAc A).isSmooth
      _ (fib A).isSmooth
      (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
      H hH).1
  set D := Module.finrank ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
    (compactProductFixedSubgroup K H)) with hDdef
  have hD : ∀ A : UnitaryOrbitRepresentative ν π,
      Module.finrank ℂ (fixedVectors (fib A).representation (H.prod H).toSubgroup) ≤ D := by
    intro A
    have := hfin A
    exact (finrank_fixedVectors_fiber_le ν π e h hU K hP hK hν hr hPK A H hHK).2
  obtain ⟨Q, hQ1, hQ⟩ := exists_coefficient_inl_pow_decay (G := G) D hθ0 hθ
  have hcont : ∀ j k : ℕ, Continuous (fun ω : discreteSeriesOrbit C hC μ ν
      (discreteSeriesClass C hC μ π hsq) => ‖coefO ((C₁ ^ j) q).val ω (b ^ k)⁻¹‖) :=
    fun j k => (continuous_unitaryOrbitCoefficient h hU hP K hK hPK hG hδ ν π hν hr e C hC μ hsq
      he hec ((C₁ ^ j) q).val (b ^ k)⁻¹).norm
  have hbdd : ∀ j k : ℕ, ∃ Bjk : ℝ, ∀ ω : discreteSeriesOrbit C hC μ ν
      (discreteSeriesClass C hC μ π hsq), ‖coefO ((C₁ ^ j) q).val ω (b ^ k)⁻¹‖ ≤ Bjk := by
    intro j k
    obtain ⟨Bjk, hB⟩ := (isCompact_range (hcont j k)).bddAbove
    exact ⟨Bjk, fun ω => hB ⟨ω, rfl⟩⟩
  choose Bf hBf using hbdd
  set Nw := Q * (D + 1) with hNw
  set M' : ℝ := ∑ j ∈ Finset.range Nw, ∑ k ∈ Finset.range Nw, |Bf j k| / c₀ ^ (j + k) with hM'
  refine ⟨4 ^ D * M', Q, hQ1, ?_⟩
  intro ω n
  obtain ⟨A, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq ω
  have hρA := (fib A).isSmooth
  have hqA : q.val.val A ∈ fixedVectors (fib A).representation (H.prod H).toSubgroup := by
    rintro ⟨⟨k1, k2⟩, hk⟩
    change (fib A).representation (k1, k2) (q.val.val A) = q.val.val A
    have h1 : (sec) (k1, 1) q.val = q.val := q.property ⟨k1, hk.1⟩
    have h2 : (sec) (1, k2) q.val = q.val := hq ⟨k2, hk.2⟩
    have hsplit : ((k1, k2) : G × G) = (k1, 1) * (1, k2) := by simp
    have h3 : (sec) (k1, k2) q.val = q.val := by
      rw [hsplit, map_mul, Module.End.mul_apply, h2, h1]
    exact congrArg (fun s => s.val A) h3
  let F : fixedVectors (fib A).representation (H.prod H).toSubgroup := ⟨q.val.val A, hqA⟩
  have hnat : ∀ j : ℕ, (((C₁ ^ j) q).val).val A =
      ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) := by
    intro j
    have hm := LinearMap.congr_fun (compressedAction_pow_natural_map
      (hρ := hρ₁s) (hσ := isSmooth_comp_inl _ hρA) (K := H) (hK := hH)
      (g := b) (f := sectionEvalFirst h hU hP K hK hPK ν π hν hr e he A) (b := j)) q
    exact congrArg Subtype.val hm
  let cA : (fib A) →ₗ[ℂ] G → ℂ := (LocallyConstant.coeFnₗ ℂ).comp
    (unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A)
  have hcA : ∀ (x : G × G) (v : fib A) (g : G),
      cA ((fib A).representation x v) g = cA v (x.2⁻¹ * g * x.1) :=
    fun x v g => unitaryOrbitRepresentativeCoefficientMap_action h hU hP K hK hPK hG hδ ν π hr A x v g
  have hval : ∀ j k : ℕ, coefO ((C₁ ^ j) q).val
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A) (b ^ k)⁻¹ =
      cA ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) (b ^ k)⁻¹ := by
    intro j k
    rw [unitaryOrbitCoefficientMap_representative, ← hnat j]
    rfl
  have := (hIA A).2 H
  have := (hIAc A).2 H
  have hwin : ∀ j < Nw, ∀ k < Nw,
      ‖cA ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) (b ^ k)⁻¹‖ ≤
        M' * c₀ ^ (j + k) := by
    intro j hj k hk
    rw [← hval]
    have hpos : 0 < c₀ ^ (j + k) := pow_pos hc₀ _
    have hterm : |Bf j k| / c₀ ^ (j + k) ≤ M' := by
      rw [hM']
      have hk' : |Bf j k| / c₀ ^ (j + k) ≤
          ∑ k' ∈ Finset.range Nw, |Bf j k'| / c₀ ^ (j + k') :=
        Finset.single_le_sum (f := fun k' => |Bf j k'| / c₀ ^ (j + k'))
          (fun k' _ => div_nonneg (abs_nonneg _) (pow_pos hc₀ _).le) (Finset.mem_range.mpr hk)
      exact hk'.trans (Finset.single_le_sum
        (f := fun j' => ∑ k' ∈ Finset.range Nw, |Bf j' k'| / c₀ ^ (j' + k'))
        (fun j' _ => Finset.sum_nonneg fun k' _ => div_nonneg (abs_nonneg _) (pow_pos hc₀ _).le)
        (Finset.mem_range.mpr hj))
    calc ‖coefO ((C₁ ^ j) q).val (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A)
          (b ^ k)⁻¹‖ ≤ Bf j k := hBf j k _
      _ ≤ |Bf j k| := le_abs_self _
      _ = |Bf j k| / c₀ ^ (j + k) * c₀ ^ (j + k) := by field_simp
      _ ≤ M' * c₀ ^ (j + k) := mul_le_mul_of_nonneg_right hterm hpos.le
  have hmain := hQ (fib A).representation hρA (indA A).representation (indAc A).representation
    (indA A).isSmooth (indAc A).isSmooth
    (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
    H hH hb c₀ hc₀ (hσ A) (hτ A) (hD A) cA hcA F M' hwin n
  rw [hval]
  exact hmain

end Langlands.Plancherel

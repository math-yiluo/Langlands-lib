import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationReduction

/-!
# Proof of the reduction of the exceptional factorization to the second realization

This module proves `KPExceptionalLongIntertwinerFactorizationReductionStatement`: the
factorization `KPExceptionalLongIntertwinerFactorizationStatement` of the long intertwining
integral near an exceptional point follows from its form in the second realization,
`KPExceptionalStarFactorizationStatement`, and the inversion formulas of Kazhdan and Patterson
(p. 109) for the realization through a maximal abelian subgroup, `KPStarInverseTransferStatement`.

Let `E` be the function of the second-realization factorization and `W = E(·, 0)`. The sum
`V = T W` of `W` over the rational torus modulo `H_{*,k}` (`kpStarTransfer`) is a finite sum at
every point, and its average is `Φ V = W`. Since `W` does not vanish identically, neither does
`V`; choose `g` with `V g ≠ 0` and an Iwasawa diagonal `t` of the image of `g`. For the finite set
`S` of classes `q` for which `E(σ(q) g, ·)` does not vanish identically on `Ω`, put
`E_g(ν) = ∑_{q ∈ S} E(σ(q) g, ν)`; it is holomorphic on `Ω` and `E_g(0) = V g ≠ 0`. Let
`ν ∈ Ω` lie in the range of absolute convergence, with every `Λᵢⱼ` analytic at `zᵢⱼ` and at
`1 + zᵢⱼ`. The height-normalized intertwining integral `M_ν` lies in `𝓕₀(ω₁)`, so the family
`q ↦ Φ M_ν(σ(q) g)` has sum `M_ν(g)` by the first inversion formula. Multiplying by
`∏ Λ(1 + z)` and inserting the second-realization identity termwise gives
`(∏ Λ(1 + z)) M_ν(g) = (∏ Λ(z)) E_g(ν)` without division, and
`I_{w₀}(F ν)(g) = ‖t‖^{w₀ν} M_ν(g)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The average `kpSectionAverage` of the zero function vanishes. -/
theorem kpSectionAverage_zero_fun {E : Type*} [Group E] {p : E →* AdelicGL K r}
    {H S : Subgroup E} (hB : H ≤ borelPreimage p) (χ : H →* ℂˣ)
    [MeasurableSpace (H ⧸ S.subgroupOf H)] (ν : Measure (H ⧸ S.subgroupOf H)) (g : E) :
    kpSectionAverage p H S hB χ ν (fun _ => 0) g = 0 := by
  simp [kpSectionAverage, kpSectionAverageIntegrand]

/-- The second-realization factorization near an exceptional point and the inversion formulas of
p. 109 together give the factorization of the long intertwining integral. -/
theorem kpExceptionalLongIntertwinerFactorizationProperties_of_star
    (h1 : KPExceptionalStarFactorizationProperties D c hOpen hπ hA σ hσ ε μ)
    (h2 : KPStarInverseTransferProperties D c hOpen hπ hA σ hσ ε) :
    KPExceptionalLongIntertwinerFactorizationProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl hexc χ hχ Λ hΛ
  obtain ⟨f, hf, F, hF, ω₁, -, hω₁, H, hH, hc, hT, ω', hω', μ', hμ'1, hμ'2, Ω, E, hΩo, hΩc,
    hΩ0, hΩd, hEd, hElaw, hEfin, ⟨x₀, hx₀⟩, hid⟩ := h1 ω l hω hl hexc χ hχ Λ hΛ
  obtain ⟨hsum, hinv⟩ := h2 ω₁ hω₁ H hH hc hT ω' hω' μ' hμ'1 hμ'2
  -- `W = E(·, 0)` and its transfer `V = T W`.
  set W : D.cocycle.Extension → ℂ := fun x => E x 0 with hW
  have hWlaw : ∀ (h : kpAdelicLocalProduct D H) (x : D.cocycle.Extension),
      W ((h : D.cocycle.Extension) * x) =
        (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D)
          ⟨h, hT.trans (kpAdelicTorusPreimage_le_borelPreimage D) h.2⟩ : ℂ) * W x :=
    fun h x => hElaw 0 hΩ0 h x
  have hWfin : ∀ x : D.cocycle.Extension,
      (Function.support fun q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H =>
        W (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x)).Finite :=
    fun x => (hEfin x).subset fun q hq => ⟨0, hΩ0, hq⟩
  have hΦV := hinv W hWlaw hWfin
  -- The transfer `V` does not vanish identically.
  obtain ⟨g, hg⟩ : ∃ g, kpStarTransfer D σ H W g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hV : kpStarTransfer D σ H W = fun _ => 0 := funext hcon
    have := hΦV x₀
    rw [hV, kpSectionAverage_zero_fun] at this
    exact hx₀ this.symm
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)
  set S := (hEfin g).toFinset with hS
  have hout : ∀ q ∉ S, ∀ ν ∈ Ω,
      E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν = 0 := by
    intro q hq ν hν
    by_contra hne
    exact hq ((hEfin g).mem_toFinset.mpr ⟨ν, hν, hne⟩)
  refine ⟨f, hf, F, hF, g, t, ht, Ω,
    fun ν => ∑ q ∈ S,
      E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν,
    hΩo, hΩc, hΩ0, hΩd, DifferentiableOn.fun_sum fun q _ => hEd _, ?_, ?_⟩
  · -- `E_g(0) = V g ≠ 0`.
    have hV : kpStarTransfer D σ H W g = ∑ q ∈ S,
        E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) 0 :=
      tsum_eq_sum fun q hq => hout q hq 0 hΩ0
    exact fun h0 => hg (hV.trans h0)
  · intro ν hν hdom hAn
    obtain ⟨hMmem, hMid⟩ := hid ν hν hdom
    set P₁ := ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) with hP₁
    set P₀ := ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      Λ p.1 p.2 (n * (ν p.1 - ν p.2)) with hP₀
    set M := kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm (F ν) ν with hM
    have h₁ := (hsum M hMmem g).mul_left P₁
    have h₁' : HasSum (fun q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H => P₀ *
          E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν)
        (P₁ * M g) := by
      convert h₁ using 1
      funext q
      exact (hMid hAn _).symm
    have h₂ : HasSum (fun q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H => P₀ *
          E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν)
        (∑ q ∈ S, P₀ *
          E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν) :=
      hasSum_sum_of_ne_finset_zero fun q hq => by rw [hout q hq ν hν, mul_zero]
    have hkey : P₁ * M g = P₀ * ∑ q ∈ S,
        E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g) ν := by
      rw [Finset.mul_sum]
      exact h₁'.unique h₂
    have hI := borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ
      Fin.revPerm (F ν) ν ht
    have hrev : (fun i => ν (Fin.revPerm⁻¹ i)) = fun i => ν (Fin.rev i) := by
      funext i
      simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
    rw [hrev] at hI
    show P₁ * _ = _
    rw [hI, mul_left_comm, hkey, mul_assoc]

end Properties

/-- Proof of `KPExceptionalLongIntertwinerFactorizationReductionStatement`: apply
`kpExceptionalLongIntertwinerFactorizationProperties_of_star` to the Kazhdan–Patterson cover. -/
theorem kpExceptionalLongIntertwinerFactorizationStatement_of_star :
    KPExceptionalLongIntertwinerFactorizationReductionStatement.{u} := by
  intro h1 h2 K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpExceptionalLongIntertwinerFactorizationProperties_of_star _ c hOpen hπ _ _ _ ε μ
    (h1 K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (h2 K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson

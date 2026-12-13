import Langlands.Analysis.LineDerivWordCalculus
import Langlands.Representation.RealReductive.InvariantIntegralLeviModel
import Langlands.Representation.RealReductive.InvariantIntegralLeviPrefactor
import Langlands.Representation.RealReductive.InvariantIntegralRegularBound

/-!
# Schwartz bounds for the invariant integral from the Levi reduction

Let `𝔥` be a θ-stable Cartan subalgebra, `P = MAN` a parabolic pair with split component
`𝔞 = 𝔥 ∩ 𝔭` and `Φ` a positive system adapted to `P`. Given integrability of the regular
orbital weight, the parametric regularity theorem
on compact Cartan subgroups (`ParametricCompactCartanInvariantIntegralStatement`), the
continuity of the constant term (`ConstantTermContinuityStatement`) and the reduction to the
Levi factor (`InvariantIntegralLeviReductionStatement`), every weighted derivative
`(1 + σ(h))^r |∂(u) F_f(x)|` of the invariant integral is bounded on `H̃''` by finitely many
Schwartz seminorms of `f` (`ParabolicPair.invariantIntegral_schwartzBound_of_levi`), and the
same holds for every positive system (`invariantIntegral_schwartzBound`); these are the
Schwartz bounds of clause (a) of `InvariantIntegralRegularityStatement` (Wallach 1988, 7.4.10,
printed pp. 249–250).

At a regular point `x₀ = (t₀ exp Y₀, z₀)`, the Levi reduction formula in the exponential chart
reads `F(x₀ exp~ Y') = K₀ e^{λ(Y')} Θ(Y'_𝔨, Y₀ + Y'_𝔭)` with `K₀ = c z₀ e^{−ρ(Y₀)} / w₀`, a fixed
linear functional `λ` and `Θ(e, a) = E^L((t₀, w₀) exp~ e, a)`. The Leibniz rule bounds the
derivatives at `0` through the mixed derivatives of `Θ` at `(0, Y₀)` along words of basis
vectors; these are derivatives on the ρ-cover of the compact Cartan subgroup of `⁰L` of the
`𝔞₀`-derivatives of the parametrized invariant integral, bounded by the parametric theorem
through Schwartz seminorms on `⁰L` of the `𝔞₀`-derivatives of the constant term at `Y₀`; the
continuity of the constant term bounds these, with the weight `(1 + σ(exp Y₀))^r`, by Schwartz
seminorms of `f`. The prefactor `K₀` is bounded (`exists_bound_levi_prefactor`) and
`σ(t₀ exp Y₀) = σ(exp Y₀)` since `t₀ ∈ K`. The bound passes from the regular points to `H̃''` by
continuity (`weightedNorm_le_of_regular`).
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology ENNReal NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G}

/-- **Domination by Schwartz seminorms**: `Φ` is bounded on the Schwartz space of `⁰G` by a
constant multiple of a finite sum of Schwartz seminorms. -/
def IsSeminormDominated (d : R.IwasawaCoordinates) (Φ : (R.zeroGroup → ℂ) → ℝ≥0∞) : Prop :=
  ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
    ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      Φ f ≤ (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f

namespace IsSeminormDominated

variable {d : R.IwasawaCoordinates}

theorem mono {Φ Ψ : (R.zeroGroup → ℂ) → ℝ≥0∞} (h : IsSeminormDominated d Ψ)
    (hle : ∀ f, R.schwartzSpace d f → Φ f ≤ Ψ f) : IsSeminormDominated d Φ := by
  obtain ⟨C, n, l, r, s, hC⟩ := h
  exact ⟨C, n, l, r, s, fun f hf => (hle f hf).trans (hC f hf)⟩

theorem zero : IsSeminormDominated d (fun _ => 0) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => zero_le⟩

theorem add {Φ Ψ : (R.zeroGroup → ℂ) → ℝ≥0∞} (hΦ : IsSeminormDominated d Φ)
    (hΨ : IsSeminormDominated d Ψ) : IsSeminormDominated d (fun f => Φ f + Ψ f) := by
  obtain ⟨C₁, n₁, l₁, r₁, s₁, h₁⟩ := hΦ
  obtain ⟨C₂, n₂, l₂, r₂, s₂, h₂⟩ := hΨ
  refine ⟨max C₁ C₂, n₁ + n₂, Fin.append l₁ l₂, Fin.append r₁ r₂, Fin.append s₁ s₂,
    fun f hf => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [mul_add]
  exact add_le_add ((h₁ f hf).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl))
    ((h₂ f hf).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl))

theorem const_mul {Φ : (R.zeroGroup → ℂ) → ℝ≥0∞} (hΦ : IsSeminormDominated d Φ) {a : ℝ≥0∞}
    (ha : a ≠ ⊤) : IsSeminormDominated d (fun f => a * Φ f) := by
  obtain ⟨C, n, l, r, s, h⟩ := hΦ
  refine ⟨a.toNNReal * C, n, l, r, s, fun f hf => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal ha, mul_assoc]
  exact mul_le_mul' le_rfl (h f hf)

theorem finset_sum {ι : Type*} (S : Finset ι) {Φ : ι → (R.zeroGroup → ℂ) → ℝ≥0∞}
    (h : ∀ i ∈ S, IsSeminormDominated d (Φ i)) :
    IsSeminormDominated d (fun f => ∑ i ∈ S, Φ i f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero : IsSeminormDominated d fun _ => 0)
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end IsSeminormDominated

end RealReductiveGroup

namespace ParabolicPair

open RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- **The weighted slice seminorms of the constant term are dominated** (from clause (c) of
`ConstantTermContinuityStatement`): `sup_Y (1 + σ(exp Y))^r ν_s(u_{f,k,w,Y})`, with the
Schwartz seminorm `ν_s` on `⁰L` of the `𝔞₀`-derivatives `u_{f,k,w,Y}` of the constant term, is
bounded by finitely many Schwartz seminorms of `f`. -/
theorem isSeminormDominated_constantTerm_slice (h2i : ConstantTermContinuityStatement.{u, v})
    (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] (k : ℕ)
    (w : Fin k → P.splitZeroPart) (left right : List P.leviGroup.zeroGroupLieAlgebra) (s : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    R.IsSeminormDominated d (fun f => ⨆ Y : P.splitZeroPart,
      ENNReal.ofReal ((1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)) ^ r) *
        schwartzDerivativeSeminorm dL left right s (fun m : P.leviGroup.zeroGroup =>
          iteratedFDeriv ℝ k (fun Y' : P.splitZeroPart =>
            P.constantTerm μN (R.conjugationAverage f)
              (P.leviZeroToSlice m * P.splitZeroExp Y')) Y w)) := by
  obtain ⟨C, n, l, rr, ss, hC⟩ := (h2i 𝔸 G R P d dL μN).2.2 k w left right (max r s)
    (hr.trans (le_max_left r s))
  refine ⟨C, n, l, rr, ss, fun f hf => iSup_le fun Y => le_trans ?_ (hC f hf Y)⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (R.cartanLength_nonneg _)) (le_max_left r s)))
    (HarishChandraSchwartz.nu_mono (fun _ => P.leviGroup.cartanLength_nonneg _)
      (le_max_right r s) _)

/-- `σ(t exp Y) = σ(exp Y)` for `t` in the Cartan subgroup of the Levi Cartan of `⁰L`, which
lies in `K`. -/
theorem cartanLength_leviZeroToSlice_mul_splitZeroExp (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart) :
    R.cartanLength ((((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y :
        P.leviSlice) : R.zeroGroup) : G)) =
      R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G) := by
  have hk := P.coe_leviZeroToSlice_mem_maximalCompact h𝔥 hSplit t
  have h := R.cartanLength_mul_exp_mul ⟨_, hk⟩ 1
    ⟨⟨((Y : P.splitPart) : 𝔸), P.splitPart_le (Y : P.splitPart).2⟩,
      P.dagger_eq _ (Y : P.splitPart).2⟩
  simp only [OneMemClass.coe_one, mul_one] at h
  rw [coe_splitZeroExp]
  exact h

/-- A linear map out of a finite-dimensional normed space is smooth. -/
private theorem contDiff_linearMap' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    ContDiff ℝ ∞ f :=
  (LinearMap.toContinuousLinearMap f).contDiff

/-- **Schwartz bounds from the Levi reduction.** Let `P` be a parabolic pair with split
component `𝔥 ∩ 𝔭` and `Φ` a positive system adapted to `P`. Given integrability of the regular
orbital weight, the parametric regularity
theorem on compact Cartan subgroups, the continuity of the constant term and the reduction to
the Levi factor, for every word `u` and `r ≥ 0` finitely many Schwartz seminorms of `f` bound
the Schwartz seminorm on `H̃''` of every smooth extension `E` of the invariant integral `F_f`
from the regular set. -/
theorem invariantIntegral_schwartzBound_of_levi
    (h0 : RegularOrbitalWeightIntegrableStatement R)
    (h1' : ParametricCompactCartanInvariantIntegralStatement.{u, v})
    (h2i : ConstantTermContinuityStatement.{u, v})
    (h2ii : InvariantIntegralLeviReductionStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (word : List (R.cartanZeroLieAlgebra 𝔥)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∀ E : R.rhoCover 𝔥 Φ → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 Φ (R.rhoCoverImaginaryRegularSet 𝔥 Φ) E →
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, E x = R.invariantIntegral 𝔥 Φ ν f x) →
          R.rhoCoverSchwartzSeminorm 𝔥 Φ (R.rhoCoverImaginaryRegularSet 𝔥 Φ) word r E ≤
            (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f := by
  classical
  -- the Levi group, its compact Cartan subgroup and the measures
  have hRL : P.leviGroup.IsConnectedRealPoints :=
    P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR
  have hBe := P.leviCartan_isElliptic h𝔥 hSplit
  have hS : P.leviGroup.IsCartanPositiveSystem (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) :=
    P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit zeroLeviLieAlgebraStatement hΦ
  obtain ⟨dL⟩ := P.leviGroup.nonempty_iwasawaCoordinates
  have : LocallyCompactSpace P.leviGroup.zeroGroup := P.leviGroup.locallyCompactSpace_zeroGroup
  let μL : Measure P.leviGroup.zeroGroup := Measure.haar
  obtain ⟨μT, _, _, νL, hcL⟩ := exists_isCompatible_cartanSubgroup hRL hBe.1 μL
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  have : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  have : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let μN : Measure P.nilradicalSubgroup := Measure.haar
  obtain ⟨c, -, hcF⟩ := h2ii 𝔸 G R 𝔥 h𝔥 P hSplit Φ hΦ hadapt μ μH ν hc μL μT νL hcL μN
  obtain ⟨B, hB⟩ := P.exists_bound_levi_prefactor hR h𝔥 hSplit hΦ hadapt
  have h1L := h1' 𝔸 P.leviSubgroup P.leviGroup hRL (P.leviCartan 𝔥) hBe
    (P.fullLeviPositiveSystem Φ) hS dL μL μT νL hcL
  choose C1 n1 l1 r1 s1 hC1 using fun us => h1L.2.1 us 0 le_rfl
  -- coordinates of the exponential chart
  let V := P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥)
  let W := P.splitZeroPart
  let bV := Module.finBasis ℝ V
  let bW := Module.finBasis ℝ W
  let kp := P.cartanCompactProj h𝔥 hSplit
  let sp := P.cartanSplitProj h𝔥 hSplit
  let T : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] V × W := LinearMap.toContinuousLinearMap (kp.prod sp)
  let A : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ :=
    R.rhoFunctional 𝔥 Φ ∘ₗ R.cartanZeroToCartan 𝔥
  let A' : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ :=
    P.leviGroup.rhoFunctional (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) ∘ₗ
      P.leviGroup.cartanZeroToCartan (P.leviCartan 𝔥) ∘ₗ kp
  let ρs : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ :=
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ P.rho ∘ₗ P.splitZeroPart.subtype ∘ₗ sp
  let lam : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ := A - ρs - A'
  let φ : R.cartanZeroLieAlgebra 𝔥 → ℂ := fun Y' => Complex.exp (lam Y')
  have hφ : ContDiff ℝ ∞ φ := (contDiff_linearMap' lam).cexp
  let M : ℝ := ∑ j, ‖LinearMap.toContinuousLinearMap ((bV.prod bW).coord j)‖
  let usq : ∀ {k : ℕ}, (Fin k → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W)) →
      List V := fun q => ((List.ofFn q).filterMap Sum.getLeft?).map bV
  let vsq : ∀ {k : ℕ}, (Fin k → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W)) →
      List W := fun q => ((List.ofFn q).filterMap Sum.getRight?).map bW
  let wt : P.splitZeroPart → ℝ := fun Y =>
    (1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)) ^ r
  let slice : ∀ {k : ℕ} (q : Fin k → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W)),
      Fin (n1 (usq q)) → (R.zeroGroup → ℂ) → ℝ≥0∞ := fun q ℓ f =>
    ⨆ Y : W, ENNReal.ofReal (wt Y) *
      schwartzDerivativeSeminorm dL (l1 (usq q) ℓ) (r1 (usq q) ℓ) (s1 (usq q) ℓ)
        (fun m : P.leviGroup.zeroGroup => iteratedFDeriv ℝ (vsq q).length (fun Y' : W =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y'))
            Y (vsq q).get)
  let a : ℕ → ℝ := fun i => (word.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ 0‖ *
    (‖T‖ ^ (word.length - i) * M ^ (word.length - i))
  let Kc : ℝ := ‖(c : ℂ)‖ * max B 0 * ∏ i, ‖word.get i‖
  let Ψ : (R.zeroGroup → ℂ) → ℝ≥0∞ := fun f => ENNReal.ofReal Kc *
    ∑ i ∈ Finset.range (word.length + 1), ENNReal.ofReal (a i) *
      ∑ q : Fin (word.length - i) → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W),
        (C1 (usq q) : ℝ≥0∞) * ∑ ℓ, slice q ℓ f
  have hΨ : R.IsSeminormDominated d Ψ := by
    refine IsSeminormDominated.const_mul ?_ ENNReal.ofReal_ne_top
    refine IsSeminormDominated.finset_sum _ fun i _ => ?_
    refine IsSeminormDominated.const_mul ?_ ENNReal.ofReal_ne_top
    refine IsSeminormDominated.finset_sum _ fun q _ => ?_
    refine IsSeminormDominated.const_mul ?_ ENNReal.coe_ne_top
    exact IsSeminormDominated.finset_sum _ fun ℓ _ =>
      P.isSeminormDominated_constantTerm_slice h2i d dL μN _ _ _ _ _ hr
  obtain ⟨C, N, left, right, s, hCΨ⟩ := hΨ
  refine ⟨C, N, left, right, s, fun f hf E hE hEF => le_trans ?_ (hCΨ f hf)⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => by simp only [a, M]; positivity
  have hKc0 : 0 ≤ Kc := mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hwt0 : ∀ Y, 0 ≤ wt Y := fun Y => Real.rpow_nonneg
    (add_nonneg zero_le_one (R.cartanLength_nonneg _)) r
  obtain ⟨hu1, hu2, hu3⟩ := P.constantTerm_family_hypotheses h2i d dL μN hf
  obtain ⟨EL, hELs, hELe⟩ := h1L.2.2 P.splitZeroPart _ hu1 hu2 hu3
  have hELe0 : ∀ y ∈ P.leviGroup.rhoCoverRegularSet (P.leviCartan 𝔥)
      (P.fullLeviPositiveSystem Φ), ∀ a : P.splitZeroPart,
      EL y a = P.leviGroup.invariantIntegral (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) νL
        (fun m : P.leviGroup.zeroGroup =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp a))
        y := by
    intro y hy a
    simpa only [iteratedFDeriv_zero_apply] using hELe y hy 0 Fin.elim0 a
  have hELreg : ∀ y ∈ P.leviGroup.rhoCoverRegularSet (P.leviCartan 𝔥)
      (P.fullLeviPositiveSystem Φ), ∀ a₀ : P.splitZeroPart,
      ContDiffAt ℝ ∞
        (fun p : P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥) × P.splitZeroPart =>
          P.leviGroup.rhoCoverExtend (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)
            (fun y => EL y p.2)
            (P.leviGroup.rhoCoverCurve (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)
              (y : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × ℂˣ) p.1)) (0, a₀) :=
    fun y hy a₀ => hELs y (fun α hα _ => hy α hα) a₀
  -- the bound at the regular points
  have key : ∀ x₀ ∈ R.rhoCoverRegularSet 𝔥 Φ,
      ENNReal.ofReal ((1 + R.cartanLength ((((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1 :
        R.zeroGroup) : G))) ^ r * ‖R.rhoCoverIteratedDerivative 𝔥 Φ word E x₀‖) ≤ Ψ f := by
    intro x₀ hx₀
    obtain ⟨t₀, Y₀, he₀⟩ := P.exists_leviZeroToSlice_mul_splitZeroExp h𝔥 hSplit hR
      (x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1
    obtain ⟨w₀, hw₀⟩ : ∃ w : ℂˣ,
        (t₀, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
        ((P.leviGroup.rhoSquareCharacter (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) t₀ :
          ℂˣ) : ℂ) (n := 2) (by norm_num)
      have hz0 : z ≠ 0 := by
        rintro rfl
        have h := hz.symm
        rw [zero_pow two_ne_zero] at h
        exact Units.ne_zero _ h
      exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
    let y₀ : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) :=
      ⟨(t₀, w₀), hw₀⟩
    have hy₀ : y₀ ∈ P.leviGroup.rhoCoverRegularSet (P.leviCartan 𝔥)
        (P.fullLeviPositiveSystem Φ) :=
      P.mem_leviRhoCoverRegularSet h𝔥 hSplit hR hx₀ he₀ hw₀
    -- the slice function `Θ(e, a) = E^L(y₀ exp~ e, a)`
    let Θ : V × W → ℂ := fun p => EL (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS p.1) p.2
    let AΘ : Set (V × W) :=
      chartRegular y₀ (P.leviGroup.IsNoncompactImaginaryCartanRoot (P.leviCartan 𝔥)) ×ˢ univ
    have hAΘ : IsOpen AΘ := (isOpen_chartRegular y₀ _).prod isOpen_univ
    have hmemL : ∀ e ∈ chartRegular y₀
        (P.leviGroup.IsNoncompactImaginaryCartanRoot (P.leviCartan 𝔥)),
        y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS e ∈
          P.leviGroup.rhoCoverNoncompactRegularSet (P.leviCartan 𝔥)
            (P.fullLeviPositiveSystem Φ) :=
      fun e he => (mul_rhoCoverExp_mem_iff hRL hBe.1 hS y₀ _ e).2 he
    have hΘ : ContDiffOn ℝ ∞ Θ AΘ := fun p hp =>
      (contDiffAt_mul_rhoCoverExp_prod hRL hBe.1 hS hELs y₀ (hmemL p.1 hp.1) p.2).contDiffWithinAt
    have h0L : (0 : V) ∈ chartRegular y₀
        (P.leviGroup.IsNoncompactImaginaryCartanRoot (P.leviCartan 𝔥)) := by
      refine (mul_rhoCoverExp_mem_iff hRL hBe.1 hS y₀ _ 0).1 ?_
      rw [rhoCoverExp_zero hRL hBe.1 hS, mul_one]
      exact fun α hα _ => hy₀ α hα
    have hc0 : ((0 : V), Y₀) ∈ AΘ := ⟨h0L, mem_univ _⟩
    -- the local model `F(x₀ exp~ Y') = K₀ e^{λ(Y')} Θ(Y'_𝔨, Y₀ + Y'_𝔭)`
    let K₀ : ℂ := (c : ℂ) * (((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
      (Real.exp (-P.rho (Y₀ : P.splitPart)) : ℂ) / (w₀ : ℂ))
    have he : ∀ Y', ((P.leviZeroToSlice
        ((((y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y') :
          P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) :
          P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × ℂˣ).1 : P.leviGroup.zeroGroup)) *
          P.splitZeroExp (Y₀ + sp Y') : P.leviSlice) : R.zeroGroup) =
        (((x₀ * R.rhoCoverExp hR h𝔥 hΦ Y' : R.rhoCover 𝔥 Φ) :
          R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) := by
      intro Y'
      have h1 := P.leviChart_mul_cartanZeroExp h𝔥 hSplit (t₀ : P.leviGroup.zeroGroup) Y₀ Y'
      rw [he₀] at h1
      exact h1.symm
    have hΩ : IsOpen (chartRegular x₀ (fun _ => True)) := isOpen_chartRegular x₀ _
    have h0Ω : (0 : R.cartanZeroLieAlgebra 𝔥) ∈ chartRegular x₀ (fun _ => True) := by
      refine (mul_rhoCoverExp_mem_regularSet_iff hR h𝔥 hΦ x₀ 0).1 ?_
      rw [rhoCoverExp_zero hR h𝔥 hΦ, mul_one]
      exact hx₀
    have hmodel : ∀ Y' ∈ chartRegular x₀ (fun _ => True),
        E (x₀ * R.rhoCoverExp hR h𝔥 hΦ Y') = K₀ * (φ Y' * Θ (((0 : V), Y₀) + T Y')) := by
      intro Y' hY'
      have hxreg := (mul_rhoCoverExp_mem_regularSet_iff hR h𝔥 hΦ x₀ Y').2 hY'
      have hlreg := P.mem_leviRhoCoverRegularSet h𝔥 hSplit hR hxreg (he Y')
        (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y')).2
      have hfc := continuous_of_isSmoothOnZeroGroup (connectedRealPointsInnerType _ _ R hR) hf.1
      have hint := integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet hR h0 h𝔥 hΦ
        d μ μH ν hc hf hxreg
      have h := (hcF f hfc _ hxreg hint _ _ (he Y')).2 _
        (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y')).2
      rw [← hELe0 _ hlreg] at h
      have hΘY : Θ (((0 : V), Y₀) + T Y') =
          EL (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y')) (Y₀ + sp Y') := by
        show EL (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (0 + kp Y')) (Y₀ + sp Y') = _
        rw [zero_add]
      have hρ : P.rho ((Y₀ + sp Y' : P.splitZeroPart) : P.splitPart) =
          P.rho (Y₀ : P.splitPart) + P.rho ((sp Y' : P.splitZeroPart) : P.splitPart) := by
        rw [Submodule.coe_add, map_add]
      rw [hEF _ hxreg, h, hΘY]
      calc _ = (c : ℂ) * ((((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * Complex.exp (A Y')) *
              (Real.exp (-(P.rho (Y₀ : P.splitPart) +
                P.rho ((sp Y' : P.splitZeroPart) : P.splitPart))) : ℂ) /
              ((w₀ : ℂ) * Complex.exp (A' Y'))) *
            EL (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y')) (Y₀ + sp Y') := by
            rw [hρ]
            rfl
        _ = K₀ * (φ Y' * EL (y₀ * P.leviGroup.rhoCoverExp hRL hBe.1 hS (kp Y'))
              (Y₀ + sp Y')) := by
            simp only [K₀, φ, lam, ρs, LinearMap.sub_apply, LinearMap.comp_apply,
              Submodule.subtype_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
            push_cast
            simp only [Complex.exp_sub, Complex.exp_add, Complex.exp_neg, neg_add]
            have hw0 : (w₀ : ℂ) ≠ 0 := Units.ne_zero _
            field_simp
    -- the derivative at `x₀` is a derivative of the local model at `0`
    have hderiv : R.rhoCoverIteratedDerivative 𝔥 Φ word E x₀ =
        Langlands.Analysis.lineDerivWord word
          (fun Y' => K₀ * (φ Y' * Θ (((0 : V), Y₀) + T Y'))) 0 := by
      have h := rhoCoverIteratedDerivative_mul_rhoCoverExp hR h𝔥 hΦ E x₀ word 0
      rw [rhoCoverExp_zero hR h𝔥 hΦ, mul_one] at h
      rw [h]
      exact (Langlands.Analysis.lineDerivWord_eventuallyEq word
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds h0Ω) hmodel)).eq_of_nhds
    have hbound := @Langlands.Analysis.norm_lineDerivWord_mul_comp_affine_le V _ _ W
      (Submodule.normedAddCommGroup W) (Submodule.normedSpace W) _ _ _ _ _ _ _ _ _ _ _ bV bW _
      hAΘ _ hΘ T _ hc0 _ hφ K₀ word
    have hK₀ : ‖K₀‖ ≤ ‖(c : ℂ)‖ * max B 0 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB x₀ t₀ Y₀ he₀ w₀ _ hw₀).trans (le_max_left _ _))
        (norm_nonneg _)
    have hwt : (1 + R.cartanLength ((((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1 :
        R.zeroGroup) : G))) ^ r = wt Y₀ := by
      show _ = (1 + R.cartanLength ((P.splitZeroExp Y₀ : R.zeroGroup) : G)) ^ r
      rw [← P.cartanLength_leviZeroToSlice_mul_splitZeroExp h𝔥 hSplit t₀ Y₀, he₀]
    -- the mixed derivatives of `Θ` are derivatives of the Levi invariant integrals
    have hmixed : ∀ {k : ℕ} (q : Fin k → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W)),
        ENNReal.ofReal (wt Y₀ * ‖Langlands.Analysis.lineDerivWord (usq q)
          (fun e => Langlands.Analysis.lineDerivWord (vsq q) (fun a => Θ (e, a)) Y₀) 0‖) ≤
        (C1 (usq q) : ℝ≥0∞) * ∑ ℓ, slice q ℓ f := by
      intro k q
      let Gq : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) → ℂ :=
        fun y => iteratedFDeriv ℝ (vsq q).length (EL y) Y₀ (vsq q).get
      have hmix : Langlands.Analysis.lineDerivWord (usq q)
          (fun e => Langlands.Analysis.lineDerivWord (vsq q) (fun a => Θ (e, a)) Y₀) 0 =
          P.leviGroup.rhoCoverIteratedDerivative (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)
            (usq q) Gq y₀ := by
        have h := rhoCoverIteratedDerivative_mul_rhoCoverExp hRL hBe.1 hS Gq y₀ (usq q) 0
        rw [rhoCoverExp_zero hRL hBe.1 hS, mul_one] at h
        rw [h]
        refine (Langlands.Analysis.lineDerivWord_eventuallyEq (usq q)
          (Filter.eventuallyEq_of_mem ((isOpen_chartRegular y₀ _).mem_nhds h0L)
            fun e he => ?_)).eq_of_nhds
        have hsm : ContDiff ℝ ∞ (fun a => Θ (e, a)) :=
          contDiff_iff_contDiffAt.2 fun a =>
            (contDiffAt_mul_rhoCoverExp_prod hRL hBe.1 hS hELs y₀ (hmemL e he) a).comp a
              (contDiffAt_const.prodMk contDiffAt_id)
        show Langlands.Analysis.lineDerivWord (vsq q) (fun a => Θ (e, a)) Y₀ =
          iteratedFDeriv ℝ (vsq q).length (fun a => Θ (e, a)) Y₀ (vsq q).get
        conv_lhs => rw [← List.ofFn_get (vsq q)]
        exact Langlands.Analysis.lineDerivWord_ofFn isOpen_univ hsm.contDiffOn _ _ Y₀
          (mem_univ _)
      have h2 := hC1 (usq q) P.splitZeroPart _ hu1 hu2 hu3 EL hELreg hELe (vsq q).length
        (vsq q).get Y₀
      have h3 : ENNReal.ofReal ‖P.leviGroup.rhoCoverIteratedDerivative (P.leviCartan 𝔥)
          (P.fullLeviPositiveSystem Φ) (usq q) Gq y₀‖ ≤
          (C1 (usq q) : ℝ≥0∞) * ∑ ℓ, schwartzDerivativeSeminorm dL (l1 (usq q) ℓ)
            (r1 (usq q) ℓ) (s1 (usq q) ℓ) (fun m : P.leviGroup.zeroGroup =>
              iteratedFDeriv ℝ (vsq q).length (fun Y' : W =>
                P.constantTerm μN (R.conjugationAverage f)
                  (P.leviZeroToSlice m * P.splitZeroExp Y')) Y₀ (vsq q).get) := by
        refine le_trans ?_ h2
        unfold RealReductiveGroup.rhoCoverSchwartzSeminorm
        refine le_iSup₂_of_le y₀ hy₀ ?_
        rw [Real.rpow_zero, one_mul]
      rw [hmix, ENNReal.ofReal_mul (hwt0 _)]
      refine (mul_le_mul_of_nonneg_left h3 zero_le).trans ?_
      rw [mul_left_comm, Finset.mul_sum]
      gcongr with ℓ
      exact le_iSup_of_le Y₀ le_rfl
    -- the real bound
    have hreal : wt Y₀ * ‖R.rhoCoverIteratedDerivative 𝔥 Φ word E x₀‖ ≤
        Kc * ∑ i ∈ Finset.range (word.length + 1), a i *
          ∑ q : Fin (word.length - i) → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W),
            wt Y₀ * ‖Langlands.Analysis.lineDerivWord (usq q)
              (fun e => Langlands.Analysis.lineDerivWord (vsq q) (fun a => Θ (e, a)) Y₀) 0‖ := by
      rw [hderiv]
      refine (mul_le_mul_of_nonneg_left (hbound.trans
        (mul_le_mul_of_nonneg_right hK₀ (by positivity))) (hwt0 _)).trans (le_of_eq ?_)
      simp only [Kc, a, M, usq, vsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
      ring!
    show _ ≤ ENNReal.ofReal Kc * ∑ i ∈ Finset.range (word.length + 1), ENNReal.ofReal (a i) *
      ∑ q : Fin (word.length - i) → Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W),
        (C1 (usq q) : ℝ≥0∞) * ∑ ℓ, slice q ℓ f
    rw [hwt]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul hKc0, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha0 i)
      (Finset.sum_nonneg fun q _ => mul_nonneg (hwt0 _) (norm_nonneg _))]
    gcongr with i hi
    rw [ENNReal.ofReal_mul (ha0 i), ENNReal.ofReal_sum_of_nonneg fun q _ =>
      mul_nonneg (hwt0 _) (norm_nonneg _)]
    gcongr with q
    exact hmixed q
  by_cases hfin : Ψ f = ⊤
  · rw [hfin]
    exact le_top
  unfold RealReductiveGroup.rhoCoverSchwartzSeminorm
  refine iSup₂_le fun x hx => ?_
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (weightedNorm_le_of_regular hR h𝔥 hΦ hE word
    (fun y hy => (ENNReal.ofReal_le_iff_le_toReal hfin).1 (key y hy)) x hx)

end ParabolicPair

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- **Schwartz bounds for the invariant integral** (Wallach 1988, 7.4.10, printed
pp. 249–250): for a θ-stable Cartan subalgebra `𝔥` and any positive system `P`, the weighted
sup-norms over `H̃''` of the derivatives of a smooth extension of the invariant integral of a
Schwartz function `f` are bounded by finitely many Schwartz seminorms of `f`. The parabolic
pair with split component `𝔥 ∩ 𝔭` and a positive system adapted to it come from a
split-regular element of `𝔥 ∩ 𝔭`; the bound for that positive system is transferred to `P`. -/
theorem invariantIntegral_schwartzBound
    (h0 : RegularOrbitalWeightIntegrableStatement R)
    (h1' : ParametricCompactCartanInvariantIntegralStatement.{u, v})
    (h2i : ConstantTermContinuityStatement.{u, v})
    (h2ii : InvariantIntegralLeviReductionStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (word : List (R.cartanZeroLieAlgebra 𝔥)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        ∀ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E →
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) →
          R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) word r E ≤
            (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f := by
  obtain ⟨A, hAp, hReg⟩ := exists_cartan_splitRegular h𝔥
  obtain ⟨Q, -, hQA, hQsplit⟩ := exists_cuspidalParabolic_of_cartan_splitRegular h𝔥 hAp hReg
  obtain ⟨Φ, hΦ, -, hΦA⟩ := exists_adapted_cartanPositiveSystem h𝔥 hP A hReg
  have hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((Q.regularElement : Q.splitPart) : 𝔸) → 0 < (α H₀).re := by
    intro α hα hni H₀ hH₀
    have h : H₀ = A := Subtype.ext (Subtype.ext (hH₀.trans hQA))
    rw [h]
    exact hΦA α hα hni
  obtain ⟨C, n, left, right, s, hb⟩ := Q.invariantIntegral_schwartzBound_of_levi h0 h1' h2i h2ii
    hR h𝔥 hQsplit hΦ hadapt d μ μH ν hc word hr
  exact ⟨C, n, left, right, s, fun f hf E hEs hEe =>
    rhoCoverSchwartzSeminorm_le_transfer hR h𝔥 hΦ hP ν f
      (fun x hx => rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet h𝔥 hΦ hP hx)
      (fun y hy => rhoCoverTransferMap_mem_rhoCoverImaginaryRegularSet h𝔥 hP hΦ hy)
      word r _ (hb f hf) E hEs hEe⟩

end RealReductiveGroup

end Langlands.RealReductive

end

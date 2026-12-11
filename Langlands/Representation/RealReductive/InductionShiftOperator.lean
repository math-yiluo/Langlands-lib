import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.FiniteTranslationRepresentation
import Langlands.Representation.RealReductive.InductionCompactAdmissibility
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftStatement

/-!
# Shifting the exponent of a principal series by multiplication with translation-stable functions
-/

set_option autoImplicit false

noncomputable section

open Module Topology Filter
open scoped TensorProduct

universe u v w

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

-- The normed-space structure on operators between induced spaces is found only after a deep search.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

/-- A set of vectors each of the form `f a b`, with `a` and `b` in finite-dimensional subspaces,
spans a finite-dimensional subspace. -/
theorem finiteDimensional_span_of_forall_eq_apply {M N Q : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup Q] [Module ℂ Q] (f : M →ₗ[ℂ] N →ₗ[ℂ] Q)
    (p : Submodule ℂ M) (q : Submodule ℂ N) [FiniteDimensional ℂ p] [FiniteDimensional ℂ q]
    (s : Set Q) (hs : ∀ y ∈ s, ∃ a ∈ p, ∃ b ∈ q, f a b = y) :
    FiniteDimensional ℂ (Submodule.span ℂ s) := by
  let F : p ⊗[ℂ] q →ₗ[ℂ] Q := TensorProduct.lift ((f.compl₂ q.subtype).comp p.subtype)
  have := LinearMap.finiteDimensional_range F
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range F) ?_
  rw [Submodule.span_le]
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hs y hy
  exact ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, by simp [F]⟩

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The real scalar of a difference quotient acts as the corresponding complex scalar. -/
theorem hasLieDerivativeFrechet_iff_complex (π : FrechetRepresentation.{v, w} G)
    (X : R.lieAlgebra) (x y : π.Space) :
    HasLieDerivativeFrechet R π X x y ↔
      Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (π.action (R.exp (t • X)) x - x)) (𝓝[≠] 0)
        (𝓝 y) :=
  Iff.rfl

/-- **The product rule for difference quotients** with a linear map on `ℂⁿ` taking values in
bounded operators. -/
theorem tendsto_slope_linear_finDim {n : ℕ} {V₂ V₃ : Type*} [NormedAddCommGroup V₂]
    [NormedSpace ℂ V₂] [NormedAddCommGroup V₃] [NormedSpace ℂ V₃]
    (B : (Fin n → ℂ) →ₗ[ℂ] (V₂ →L[ℂ] V₃)) {a : ℝ → Fin n → ℂ} {b : ℝ → V₂}
    {a₀ a' : Fin n → ℂ} {b₀ b' : V₂}
    (ha : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (a t - a₀)) (𝓝[≠] 0) (𝓝 a'))
    (hb : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (b t - b₀)) (𝓝[≠] 0) (𝓝 b')) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (B (a t) (b t) - B a₀ b₀)) (𝓝[≠] 0)
      (𝓝 (B a' b₀ + B a₀ b')) :=
  tendsto_slope_bilinear (LinearMap.toContinuousLinearMap B) ha hb

namespace MinimalPrincipalSeriesData

variable {P : ParabolicPair R}

/-- The same inducing representation with the exponent shifted by `μ`. -/
def shift (d : MinimalPrincipalSeriesData.{u, v, w} P) (μ : P.ComplexDual) :
    MinimalPrincipalSeriesData.{u, v, w} P :=
  { d with exponent := d.exponent + μ }

/-- The action of `c ⊗ X ∈ 𝔤_ℂ` on a Harish-Chandra module of a principal series is `c` times the
derivative along `X`. -/
theorem coe_lieAction_tmul {d : MinimalPrincipalSeriesData.{u, v, w} P}
    (Y : d.HarishChandraModule) (c : ℂ) (X : R.lieAlgebra)
    (x : harishChandraSpace R d.frechetRepresentation) :
    (Y.lieAction (c ⊗ₜ[ℝ] X) x : d.frechetRepresentation.Space) =
      c • lieDerivativeFrechet R d.frechetRepresentation X x := by
  rw [show c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) by rw [TensorProduct.smul_tmul', smul_eq_mul,
    mul_one], map_smul, LinearMap.smul_apply, Submodule.coe_smul,
    Y.isHarishChandraModule.2.1]

variable (d : MinimalPrincipalSeriesData.{u, v, w} P) (μ : P.ComplexDual)
  {E : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ E] (hE : IsTranslationSpace E)
  (hcov : ∀ f ∈ E, P.IsRightCovariant μ f)

/-- The restrictions to `K` of the members of `E`, right invariant under `K ∩ M`. -/
def restrictInvariant : E →ₗ[ℂ] P.compactInvariant where
  toFun f := ⟨ParabolicPair.compactRestrict (hE.continuous f.2),
    ParabolicPair.compactRestrict_mem_compactInvariant _ (hcov f f.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The multiplication operators** `F ↦ f_v|_K F` from `I(σ, ν + μ)` to `I(σ, ν)`, where `f_v`
is the member of `E` with coordinates `v`. -/
def shiftMul : (Fin (finrank ℂ E) → ℂ) →ₗ[ℂ]
    (P.normalizedInductionSpace d.inducing (d.exponent + μ) →L[ℂ]
      P.normalizedInductionSpace d.inducing d.exponent) :=
  ParabolicPair.inductionMul d.inducing d.exponent (d.exponent + μ) ∘ₗ
    restrictInvariant μ hE hcov ∘ₗ (finCoord E).symm.toLinearMap

theorem coe_shiftMul_apply (v : Fin (finrank ℂ E) → ℂ)
    (F : P.normalizedInductionSpace d.inducing (d.exponent + μ)) :
    (shiftMul d μ hE hcov v F : MeasureTheory.Lp d.inducing.Space 2 R.maximalCompactHaar) =
      ParabolicPair.compactMul d.inducing
        (ParabolicPair.compactRestrict (hE.continuous ((finCoord E).symm v).2)) F :=
  rfl

/-- **`G` intertwines the multiplication operators**:
`π_ν(g) (f_v F) = f_{g v} (π_{ν+μ}(g) F)`. -/
theorem normalizedInductionRep_shiftMul (g : G) (v : Fin (finrank ℂ E) → ℂ)
    (F : P.normalizedInductionSpace d.inducing (d.exponent + μ)) :
    P.normalizedInductionRep d.inducing d.exponent g (shiftMul d μ hE hcov v F) =
      shiftMul d μ hE hcov (hE.action g v)
        (P.normalizedInductionRep d.inducing (d.exponent + μ) g F) :=
  ParabolicPair.normalizedInductionRep_inductionMul d.exponent μ
    (hcov _ ((finCoord E).symm v).2) g _ _ (fun _ => rfl)
    (fun k => by
      change (((finCoord E).symm (hE.action g v) : E) : G → ℂ) k = _
      rw [hE.coe_finCoord_symm_action]
      rfl) F

/-- **The product rule**: the derivative along `X` of `f_v F` is `f_{X v} F + f_v (X F)`. -/
theorem hasLieDerivativeFrechet_shiftMul (X : R.lieAlgebra) {v v' : Fin (finrank ℂ E) → ℂ}
    {F F' : P.normalizedInductionSpace d.inducing (d.exponent + μ)}
    (hv : HasLieDerivativeFrechet R hE.frechetRep X v v')
    (hF : HasLieDerivativeFrechet R (d.shift μ).frechetRepresentation X F F') :
    HasLieDerivativeFrechet R d.frechetRepresentation X (shiftMul d μ hE hcov v F)
      (shiftMul d μ hE hcov v' F + shiftMul d μ hE hcov v F') := by
  have hv' : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (hE.action (R.exp (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 v') := hv
  have hF' : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) •
      (P.normalizedInductionRep d.inducing (d.exponent + μ) (R.exp (t • X)) F - F))
      (𝓝[≠] 0) (𝓝 F') := hF
  show Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) •
      (P.normalizedInductionRep d.inducing d.exponent (R.exp (t • X))
        (shiftMul d μ hE hcov v F) - shiftMul d μ hE hcov v F)) (𝓝[≠] 0) (𝓝 _)
  have h := tendsto_slope_linear_finDim (shiftMul d μ hE hcov) hv' hF'
  refine h.congr fun t => ?_
  rw [normalizedInductionRep_shiftMul]

/-- The multiplication operators map Harish-Chandra vectors to Harish-Chandra vectors. -/
theorem shiftMul_mem_harishChandraSpace (v : Fin (finrank ℂ E) → ℂ)
    {F : P.normalizedInductionSpace d.inducing (d.exponent + μ)}
    (hF : F ∈ harishChandraSpace R (d.shift μ).frechetRepresentation) :
    shiftMul d μ hE hcov v F ∈ harishChandraSpace R d.frechetRepresentation := by
  have := d.finiteDimensional
  have hFK := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).1 hF.1
  have hK : shiftMul d μ hE hcov v F ∈ Langlands.Archimedean.kFiniteVectors
      d.frechetRepresentation.linearRepresentation R.maximalCompact := by
    refine (Langlands.Archimedean.mem_kFiniteVectors_iff (W := d.frechetRepresentation.Space)
      _ _ _).2 ?_
    have hFK' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing (d.exponent + μ) (k : G) F)) := hFK
    have h := finiteDimensional_span_of_forall_eq_apply
      ((ContinuousLinearMap.coeLM ℂ) ∘ₗ shiftMul d μ hE hcov) ⊤
      (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing (d.exponent + μ) (k : G) F))
      (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing d.exponent (k : G) (shiftMul d μ hE hcov v F)) (by
          rintro _ ⟨k, rfl⟩
          exact ⟨hE.action (k : G) v, Submodule.mem_top,
            P.normalizedInductionRep d.inducing (d.exponent + μ) (k : G) F,
            Submodule.subset_span ⟨k, rfl⟩,
            (normalizedInductionRep_shiftMul d μ hE hcov _ v F).symm⟩)
    exact h
  exact ⟨hK, kFiniteVectors_le_smoothVectorsFrechet R _
    (P.isAdmissibleLC_normalizedInductionRep d.inducing d.exponent) hK⟩

/-- **The shift map** `T : HC(σ, ν + μ) ⊗ ℂⁿ → HC(σ, ν)`, `T(F ⊗ v) = f_v F`. -/
def shiftMap : harishChandraSpace R (d.shift μ).frechetRepresentation ⊗[ℂ]
      (Fin (finrank ℂ E) → ℂ) →ₗ[ℂ] harishChandraSpace R d.frechetRepresentation :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (F : harishChandraSpace R (d.shift μ).frechetRepresentation) v =>
      (⟨shiftMul d μ hE hcov v F.1, shiftMul_mem_harishChandraSpace d μ hE hcov v F.2⟩ :
        harishChandraSpace R d.frechetRepresentation))
    (fun F₁ F₂ v => Subtype.ext (map_add (shiftMul d μ hE hcov v) F₁.1 F₂.1))
    (fun c F v => Subtype.ext (map_smul (shiftMul d μ hE hcov v) c F.1))
    (fun F v₁ v₂ => Subtype.ext (by
      change shiftMul d μ hE hcov (v₁ + v₂) F.1 = shiftMul d μ hE hcov v₁ F.1 +
        shiftMul d μ hE hcov v₂ F.1
      rw [map_add]
      rfl))
    (fun c F v => Subtype.ext (by
      change shiftMul d μ hE hcov (c • v) F.1 = c • shiftMul d μ hE hcov v F.1
      rw [map_smul]
      rfl)))

theorem coe_shiftMap_tmul (F : harishChandraSpace R (d.shift μ).frechetRepresentation)
    (v : Fin (finrank ℂ E) → ℂ) :
    (shiftMap d μ hE hcov (F ⊗ₜ v) : d.frechetRepresentation.Space) =
      shiftMul d μ hE hcov v F.1 :=
  rfl

/-- **Compatibility with `K`**. -/
theorem shiftMap_compactAction (Y : d.HarishChandraModule)
    (Y' : (d.shift μ).HarishChandraModule) (k : R.maximalCompact)
    (t : harishChandraSpace R (d.shift μ).frechetRepresentation ⊗[ℂ]
      (Fin (finrank ℂ E) → ℂ)) :
    shiftMap d μ hE hcov (tensorKRepresentation Y'.compactAction (hE.compactRep R) k t) =
      Y.compactAction k (shiftMap d μ hE hcov t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul F v =>
    apply Subtype.ext
    rw [tensorKRepresentation_tmul, coe_shiftMap_tmul, Y.isHarishChandraModule.1,
      coe_shiftMap_tmul]
    change shiftMul d μ hE hcov (hE.action (k : G) v) (Y'.compactAction k F).1 = _
    rw [Y'.isHarishChandraModule.1]
    exact (normalizedInductionRep_shiftMul d μ hE hcov _ v F.1).symm

/-- The derivative of `f_v F` along `X`, for Harish-Chandra vectors `F`. -/
theorem lieDerivativeFrechet_shiftMul (X : R.lieAlgebra) (v : Fin (finrank ℂ E) → ℂ)
    (F : harishChandraSpace R (d.shift μ).frechetRepresentation) :
    lieDerivativeFrechet R d.frechetRepresentation X (shiftMul d μ hE hcov v F.1) =
      shiftMul d μ hE hcov (lieDerivativeFrechet R hE.frechetRep X v) F.1 +
        shiftMul d μ hE hcov v (lieDerivativeFrechet R (d.shift μ).frechetRepresentation X F) :=
  (hasLieDerivativeFrechet_shiftMul d μ hE hcov X (((hE.mem_smoothVectorsFrechet R v) []).1 X)
    ((F.2.2 []).1 X)).lieDerivativeFrechet_eq

/-- **Compatibility with `𝔤_ℂ`**. -/
theorem shiftMap_lieAction (Y : d.HarishChandraModule)
    (Y' : (d.shift μ).HarishChandraModule) (Z : R.complexLieAlgebra)
    (t : harishChandraSpace R (d.shift μ).frechetRepresentation ⊗[ℂ]
      (Fin (finrank ℂ E) → ℂ)) :
    shiftMap d μ hE hcov (tensorLieAction Y'.lieAction (hE.lieRep R) Z t) =
      Y.lieAction Z (shiftMap d μ hE hcov t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul F v =>
    induction Z using TensorProduct.inductionOn with
    | add Z₁ Z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul c X =>
      apply Subtype.ext
      rw [tensorLieAction_tmul, map_add, Submodule.coe_add, coe_shiftMap_tmul, coe_shiftMap_tmul,
        coe_lieAction_tmul Y', coe_lieAction_tmul Y, coe_shiftMap_tmul,
        lieDerivativeFrechet_shiftMul]
      have hπE : hE.lieRep R (c ⊗ₜ[ℝ] X) v = c • lieDerivativeFrechet R hE.frechetRep X v := by
        rw [show c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) by rw [TensorProduct.smul_tmul', smul_eq_mul,
          mul_one], map_smul, LinearMap.smul_apply, hE.lieRep_one_tmul R]
        rfl
      have key : ∀ (a x : P.normalizedInductionSpace d.inducing (d.exponent + μ))
          (b : Fin (finrank ℂ E) → ℂ),
          shiftMul d μ hE hcov v (c • a) + shiftMul d μ hE hcov (c • b) x =
            c • (shiftMul d μ hE hcov b x + shiftMul d μ hE hcov v a) := by
        intro a x b
        rw [map_smul, map_smul, smul_apply, smul_add, add_comm]
      rw [hπE]
      exact key _ _ _

/-! ### Surjectivity -/

variable {μ hE hcov}
variable (w : E) (hw1 : (w : G → ℂ) 1 = 1)
  (hwM : ∀ m : R.maximalCompact, (m : G) ∈ P.zeroLeviSubgroup → hE.op m w = w)

/-- The functions `k ↦ ℓ(w(k⁻¹ ·))` on `K`, for linear forms `ℓ` on `E`. -/
def orbitCoeff (hwM : ∀ m : R.maximalCompact, (m : G) ∈ P.zeroLeviSubgroup → hE.op m w = w) :
    Module.Dual ℂ E →ₗ[ℂ] P.compactInvariant where
  toFun ℓ := ⟨⟨fun k => ℓ (hE.op k w),
      (LinearMap.continuous_of_finiteDimensional ℓ).comp
        ((hE.continuous_op_apply w).comp continuous_subtype_val)⟩, by
    intro k m hm
    change ℓ (hE.op ((k : G) * m) w) = ℓ (hE.op k w)
    rw [hE.op_mul, hwM m hm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orbitCoeff_apply (ℓ : Module.Dual ℂ E) (k : R.maximalCompact) :
    ((orbitCoeff w hwM ℓ : P.compactInvariant) : C(R.maximalCompact, ℂ)) k = ℓ (hE.op k w) :=
  rfl

/-- The translates of the functions `orbitCoeff` are of the same form. -/
theorem compactLeftTranslate_orbitCoeff (k₀ : R.maximalCompact) (ℓ : Module.Dual ℂ E) :
    ParabolicPair.compactLeftTranslate k₀ (orbitCoeff w hwM ℓ : C(R.maximalCompact, ℂ)) =
      (orbitCoeff w hwM (ℓ ∘ₗ hE.op (k₀⁻¹ : R.maximalCompact)) : C(R.maximalCompact, ℂ)) := by
  ext k
  rw [ParabolicPair.compactLeftTranslate_apply, orbitCoeff_apply, orbitCoeff_apply,
    LinearMap.comp_apply]
  change ℓ (hE.op ((k₀ : G)⁻¹ * k) w) = ℓ (hE.op (k₀ : G)⁻¹ (hE.op k w))
  rw [hE.op_mul]

/-- The partition of unity: `Σ_i f_i(k) ψ_i(k) = 1` on `K`, for `f_i` the basis of `E` and
`ψ_i = orbitCoeff` of the coordinate forms. -/
theorem sum_mul_orbitCoeff (hw1 : (w : G → ℂ) 1 = 1) :
    ∑ i, ParabolicPair.compactRestrict (hE.continuous (Module.finBasis ℂ E i).2) *
      (orbitCoeff w hwM ((Module.finBasis ℂ E).coord i) : C(R.maximalCompact, ℂ)) = 1 := by
  ext k
  have h1 : ((hE.op k w : E) : G → ℂ) k = 1 := by
    rw [hE.coe_op_apply, funLeftTranslate_apply, inv_mul_cancel, hw1]
  have h2 := congrArg (fun f : E => (f : G → ℂ) k) ((Module.finBasis ℂ E).sum_repr (hE.op k w))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h2
  rw [h1] at h2
  rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMap.mul_apply, orbitCoeff_apply, ParabolicPair.compactRestrict_apply,
    Basis.coord_apply, mul_comm]

/-- The multiplication by `ψ_i = orbitCoeff` maps `HC(σ, ν)` to `HC(σ, ν + μ)`. -/
theorem inductionMul_orbitCoeff_mem (ℓ : Module.Dual ℂ E)
    {F : P.normalizedInductionSpace d.inducing d.exponent}
    (hF : F ∈ harishChandraSpace R d.frechetRepresentation) :
    ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent (orbitCoeff w hwM ℓ) F ∈
      harishChandraSpace R (d.shift μ).frechetRepresentation := by
  have := d.finiteDimensional
  have hFK := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).1 hF.1
  have hK : ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent
      (orbitCoeff w hwM ℓ) F ∈ Langlands.Archimedean.kFiniteVectors
      (d.shift μ).frechetRepresentation.linearRepresentation R.maximalCompact := by
    refine (Langlands.Archimedean.mem_kFiniteVectors_iff
      (W := (d.shift μ).frechetRepresentation.Space) _ _ _).2 ?_
    have := LinearMap.finiteDimensional_range (orbitCoeff w hwM)
    have hFK' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing d.exponent (k : G) F)) := hFK
    have h := finiteDimensional_span_of_forall_eq_apply
      ((ContinuousLinearMap.coeLM ℂ) ∘ₗ
        ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent)
      (LinearMap.range (orbitCoeff w hwM))
      (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing d.exponent (k : G) F))
      (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep d.inducing (d.exponent + μ) (k : G)
          (ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent
            (orbitCoeff w hwM ℓ) F)) (by
        rintro _ ⟨k, rfl⟩
        refine ⟨orbitCoeff w hwM (ℓ ∘ₗ hE.op (k⁻¹ : R.maximalCompact)),
          LinearMap.mem_range_self _ _, P.normalizedInductionRep d.inducing d.exponent (k : G) F,
          Submodule.subset_span ⟨k, rfl⟩, ?_⟩
        change _ = P.normalizedInductionRep d.inducing (d.exponent + μ) (k : G)
          (ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent
            (orbitCoeff w hwM ℓ) F)
        rw [ParabolicPair.normalizedInductionRep_compact_inductionMul]
        have hh : orbitCoeff w hwM (ℓ ∘ₗ hE.op (k⁻¹ : R.maximalCompact)) =
            ⟨ParabolicPair.compactLeftTranslate k (orbitCoeff w hwM ℓ : C(R.maximalCompact, ℂ)),
              ParabolicPair.compactLeftTranslate_mem_compactInvariant k
                (orbitCoeff w hwM ℓ).2⟩ :=
          Subtype.ext (compactLeftTranslate_orbitCoeff w hwM k ℓ).symm
        rw [hh]
        rfl)
    exact h
  exact ⟨hK, kFiniteVectors_le_smoothVectorsFrechet R _
    (P.isAdmissibleLC_normalizedInductionRep d.inducing (d.exponent + μ)) hK⟩

include hwM in
/-- **The shift map is surjective.** -/
theorem shiftMap_surjective (hw1 : (w : G → ℂ) 1 = 1) :
    Function.Surjective (shiftMap d μ hE hcov) := by
  intro F
  let S : Fin (finrank ℂ E) → harishChandraSpace R (d.shift μ).frechetRepresentation := fun i =>
    ⟨ParabolicPair.inductionMul d.inducing (d.exponent + μ) d.exponent
      (orbitCoeff w hwM ((Module.finBasis ℂ E).coord i)) F.1,
      inductionMul_orbitCoeff_mem d w hwM _ F.2⟩
  refine ⟨∑ i, S i ⊗ₜ Pi.single i 1, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [map_sum, Submodule.coe_sum]
  have hsum := map_sum (P.normalizedInductionSpace d.inducing d.exponent).subtype
    (fun i => (shiftMap d μ hE hcov (S i ⊗ₜ Pi.single i 1) : d.frechetRepresentation.Space))
    Finset.univ
  refine hsum.trans ?_
  have hterm : ∀ i, (P.normalizedInductionSpace d.inducing d.exponent).subtype
      (shiftMap d μ hE hcov (S i ⊗ₜ Pi.single i 1) : d.frechetRepresentation.Space) =
      ParabolicPair.compactMul d.inducing
        (ParabolicPair.compactRestrict (hE.continuous (Module.finBasis ℂ E i).2) *
          (orbitCoeff w hwM ((Module.finBasis ℂ E).coord i) : C(R.maximalCompact, ℂ)))
        (Subtype.val F.1) := by
    intro i
    change (shiftMul d μ hE hcov (Pi.single i 1) (S i).1 :
      MeasureTheory.Lp d.inducing.Space 2 R.maximalCompactHaar) = _
    rw [coe_shiftMul_apply, ← ParabolicPair.compactMul_compactMul]
    congr 2
    simp only [finCoord, Basis.equivFun_symm_single]
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [← sum_apply, ← map_sum, sum_mul_orbitCoeff w hwM hw1,
    ParabolicPair.compactMul_one]

end MinimalPrincipalSeriesData

end Langlands.RealReductive

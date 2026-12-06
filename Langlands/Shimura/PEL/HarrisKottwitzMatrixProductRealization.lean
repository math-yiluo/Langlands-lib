import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductLie
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityPacket

/-! # The product realization as a signature-matrix realization -/

noncomputable section

open Langlands.Archimedean MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Shimura.KottwitzReal

universe u h

/-- Schur's lemma for an irreducible family of complex matrices: a matrix commuting with the
family is scalar. -/
theorem matrix_mem_range_scalar_of_commute {G : Type*} [Monoid G] {m : ℕ}
    (τ : G →* Matrix (Fin m) (Fin m) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : ∀ c, τ c * A = A * τ c) :
    A ∈ Set.range (Matrix.scalar (Fin m)) := by
  have hadj : Algebra.adjoin ℂ (Set.range fun c => τ c) = ⊤ :=
    (Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top
      (fun c => τ c)).mp (fun W hW => hτi W hW)
  have hle : Algebra.adjoin ℂ (Set.range fun c => τ c) ≤ Subalgebra.centralizer ℂ {A} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro B hB
    rw [Set.mem_singleton_iff.mp hB]
    exact (hA c).symm
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j _
  have hmem : Matrix.single i j (1 : ℂ) ∈ Subalgebra.centralizer ℂ {A} :=
    hle (hadj ▸ Algebra.mem_top)
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact (hmem A rfl).symm

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "e" => harrisMatrixUnitaryProductEquiv n d
local notation "commutes" => harrisMatrixCompactComplement_commute n d

variable (R : HarrisMatrixRealRepresentation.{0,h} n Unit ()) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
  (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ)

local notation "H" => PiLp 2 (fun _ : Fin m => R.Space)
local notation "S" => harrisMatrixProductAction n d R τ

/-- The product realization `τ ⊗ R` of the signature unitary group, with the Lie action
`1 ⊗ R(Y_d) + dτ(Y) ⊗ 1` on its compact-finite vectors. -/
def harrisMatrixProductRepresentation (hm : 0 < m) (hτ : Continuous τ)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hτd : ∀ (γ : ℝ → ↥(HarrisUnitaryGroup n I d)) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent γ X → ∀ i l,
        HasDerivAt (fun t => τ ((harrisMatrixUnitaryProductEquiv n d).symm (γ t)).2 i l)
          (dτ X i l) 0)
    (hτad : ∀ (k : harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2 * dτ X =
        dτ ((harrisUnitaryStabilizerPair n I d).ad k X) *
          τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2) :
    HarrisMatrixRealRepresentation.{u,h} n I d where
  Space := H
  action := S
  continuous_action := isContinuousRepresentation_harrisMatrixProduct n d R τ hτ
  irreducible := isTopologicallyIrreducible_harrisMatrixProduct n d R τ hm hτi
  admissible := isAdmissible_harrisMatrixProduct n d R τ
  lie := harrisMatrixProductLie n d R τ dτ
  isGKModule := (harrisMatrixProductLie_statement n d R τ dτ hτ hτd hτad).1
  differentiates := (harrisMatrixProductLie_statement n d R τ dτ hτ hτd hτad).2

/-- Square-integrable coefficients of `R` and a continuous unitary `τ` give square-integrable
coefficients of the product realization. -/
theorem isHarrisMatrixDiscreteSeries_harrisMatrixProduct [Finite I]
    (ω : Measure U) (μ : Measure U₁) (ν : Measure J)
    [ω.IsHaarMeasure] [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hR : IsHarrisMatrixDiscreteSeries n Unit () R.action μ) (hτ : Continuous τ)
    (hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    IsHarrisMatrixDiscreteSeries n I d (harrisMatrixProductAction n d R τ) ω := by
  let : CompactSpace J := compactSpace_harrisMatrixCompactComplement n d
  refine ⟨inner_harrisMatrixProductAction n d R τ hR.1 hτu, fun x y => ?_⟩
  have hx := (isFiniteVector_harrisMatrixProduct_iff n d R τ x).mp x.property
  have hy := (isFiniteVector_harrisMatrixProduct_iff n d R τ y).mp y.property
  let f : U → ℂ := fun g => ⟪(x : H), harrisMatrixProductAction n d R τ g (y : H)⟫_ℂ
  apply (harrisMatrix_memLp_product_iff n d ω μ ν f).mpr
  have hcoeff (p : U₁ × J) :
      f (inc p.1 * p.2) = ∑ i, ∑ l, τ p.2 i l * ⟪(x : H) i, R.action p.1 ((y : H) l)⟫_ℂ := by
    have hp : (e).symm (inc p.1 * (p.2 : U)) = p := (e).symm_apply_apply p
    let : InnerProductSpace ℂ H := PiLp.innerProductSpace (𝕜 := ℂ) (fun _ : Fin m => R.Space)
    change (∑ i, ⟪(x : H) i, harrisMatrixProductAction n d R τ (inc p.1 * p.2) (y : H) i⟫_ℂ) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harrisMatrixProductAction_apply, hp, inner_sum]
    exact Finset.sum_congr rfl fun l _ => inner_smul_right _ _ _
  simp only [hcoeff]
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun l _ => ?_
  have hμil : MemLp (fun a : U₁ => ⟪(x : H) i, R.action a ((y : H) l)⟫_ℂ) 2 μ :=
    hR.2 ⟨(x : H) i, hx i⟩ ⟨(y : H) l, hy l⟩
  have hc : Continuous (fun c : J => τ c i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp hτ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hνil : MemLp (fun p : U₁ × J => τ p.2 i l) ∞ (μ.prod ν) :=
    memLp_top_of_bound (hc.measurable.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hC p.2 (Set.mem_univ _))
  exact hνil.fun_mul (hμil.comp_fst ν)

/-- The central character of the product realization: a central element `ι(z₁) c` acts by the
central character of `R` at `z₁` times the scalar `τ(c)`. -/
theorem harrisMatrixProductAction_center (η : Subgroup.center U →* ℂˣ)
    (hR : ∀ (z : Subgroup.center U₁) (x : R.Space),
      R.action z.val x = ((η.comp (harrisMatrixDistinguishedCenterInclusion n d) z : ℂˣ) : ℂ) • x)
    (hτz : ∀ (c : J) (hc : (c : U) ∈ Subgroup.center U), τ c = ((η ⟨c, hc⟩ : ℂˣ) : ℂ) • 1)
    (z : Subgroup.center U) (x : H) :
    harrisMatrixProductAction n d R τ z.val x = ((η z : ℂˣ) : ℂ) • x := by
  obtain ⟨p, hp⟩ : ∃ p, (e).symm z.val = p := ⟨_, rfl⟩
  have hz : z.val = inc p.1 * (p.2 : U) := by
    rw [← hp]
    exact ((e).apply_symm_apply z.val).symm
  have hpr : harrisFactorProjection n d z.val = p.1 := by
    rw [← hp]
    rfl
  have hprinc (b : U₁) : harrisFactorProjection n d (inc b) = b := by
    change ((e).symm (inc b)).1 = b
    rw [harrisMatrixUnitaryProductEquiv_symm_inclusion]
  have h1 : p.1 ∈ Subgroup.center U₁ := by
    rw [Subgroup.mem_center_iff]
    intro b
    have hc := Subgroup.mem_center_iff.mp z.property (inc b)
    rw [← hpr]
    calc b * harrisFactorProjection n d z.val
        = harrisFactorProjection n d (inc b) * harrisFactorProjection n d z.val := by
          rw [hprinc]
      _ = harrisFactorProjection n d (inc b * z.val) := (map_mul _ _ _).symm
      _ = harrisFactorProjection n d (z.val * inc b) := by rw [hc]
      _ = harrisFactorProjection n d z.val * b := by
          rw [map_mul, hprinc]
  let z₁ : Subgroup.center U₁ := ⟨p.1, h1⟩
  have h2 : (p.2 : U) ∈ Subgroup.center U := by
    have heq : (p.2 : U) = (inc p.1)⁻¹ * z.val := by
      rw [hz, inv_mul_cancel_left]
    rw [heq]
    exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (harrisMatrixDistinguishedCenterInclusion n d z₁).property) z.property
  have hη : η z = η (harrisMatrixDistinguishedCenterInclusion n d z₁) * η ⟨_, h2⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext hz
  have hRz (v : R.Space) : R.action p.1 v =
      ((η (harrisMatrixDistinguishedCenterInclusion n d z₁) : ℂˣ) : ℂ) • v := hR z₁ v
  ext i
  rw [harrisMatrixProductAction_apply, hp, hτz _ h2]
  simp only [hRz, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    hη, Units.val_mul, smul_smul, PiLp.smul_apply]
  simp only [ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_comm]

/-- The copy `w ↦ (Pi.single j w)_j` of the distinguished space in the multiplicity space of the
product realization. -/
def harrisMatrixProductDiagonal : R.Space →L[ℂ] PiLp 2 (fun _ : Fin m => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => R.Space)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin m => R.Space) j))

theorem harrisMatrixProductDiagonal_apply (w : R.Space) (j l : Fin m) :
    harrisMatrixProductDiagonal n R (m := m) w j l = (Pi.single j w : Fin m → R.Space) l :=
  rfl

theorem harrisMatrixProductDiagonal_mem (w : R.Space) :
    harrisMatrixProductDiagonal n R w ∈ multiplicitySpace (harrisMatrixProductAction n d R τ) J τ := by
  intro c j
  ext l
  rw [harrisMatrixProductAction_complement]
  simp only [harrisMatrixProductDiagonal_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Every vector of the `τ`-multiplicity space of the product realization lies on the diagonal
copy of the distinguished space (Schur's lemma for `τ`). -/
theorem harrisMatrixProductMultiplicity_eq_diagonal
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (x : PiLp 2 (fun _ : Fin m => H))
    (hx : x ∈ multiplicitySpace (harrisMatrixProductAction n d R τ) J τ) (i : Fin m) :
    x = harrisMatrixProductDiagonal n R (x i i) := by
  have hcomm (y : R.Space) (c : J) :
      τ c * Matrix.of (fun l j => ⟪y, x j l⟫_ℂ) = Matrix.of (fun l j => ⟪y, x j l⟫_ℂ) * τ c := by
    ext l j
    have h := congrArg (fun v : H => ⟪y, v l⟫_ℂ) (hx c j)
    simp only [harrisMatrixProductAction_complement, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      inner_sum, inner_smul_right] at h
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [h]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hentry (y : R.Space) (a b : Fin m) : ⟪y, x b a⟫_ℂ = if a = b then ⟪y, x i i⟫_ℂ else 0 := by
    obtain ⟨r, hr⟩ := matrix_mem_range_scalar_of_commute τ hτi _ (hcomm y)
    have hab := congrFun (congrFun hr a) b
    have hii := congrFun (congrFun hr i) i
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_true] at hab hii
    rw [← hab, ← hii]
  ext j l
  rw [harrisMatrixProductDiagonal_apply]
  apply ext_inner_left ℂ
  intro y
  rw [hentry y l j, Pi.single_apply]
  split_ifs <;> simp

/-- The distinguished space is isomorphic to the `τ`-multiplicity space of the product. -/
def harrisMatrixProductMultiplicityEquiv (hm : 0 < m)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    R.Space ≃L[ℂ] multiplicitySpace (harrisMatrixProductAction n d R τ) J τ :=
  ContinuousLinearEquiv.equivOfInverse
    ((harrisMatrixProductDiagonal n R).codRestrict _ (harrisMatrixProductDiagonal_mem n d R τ))
    ((PiLp.proj 2 (fun _ : Fin m => R.Space) ⟨0, hm⟩).comp
      ((PiLp.proj 2 (fun _ : Fin m => H) ⟨0, hm⟩).comp (Submodule.subtypeL _)))
    (fun w => by
      change harrisMatrixProductDiagonal n R w ⟨0, hm⟩ ⟨0, hm⟩ = w
      simp [harrisMatrixProductDiagonal_apply])
    (fun x => Subtype.ext
      (harrisMatrixProductMultiplicity_eq_diagonal n d R τ hτi x.val x.property ⟨0, hm⟩).symm)

theorem harrisMatrixProductMultiplicityEquiv_action (hm : 0 < m)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (a : U₁) (w : R.Space) :
    harrisMatrixProductMultiplicityEquiv n d R τ hm hτi (R.action a w) =
      multiplicityAction (harrisMatrixProductAction n d R τ) J τ inc commutes a
        (harrisMatrixProductMultiplicityEquiv n d R τ hm hτi w) := by
  apply Subtype.ext
  ext j l
  rw [multiplicityAction_apply]
  change harrisMatrixProductDiagonal n R (R.action a w) j l =
    harrisMatrixProductAction n d R τ (inc a) (harrisMatrixProductDiagonal n R w j) l
  rw [harrisMatrixProductAction_inclusion, harrisMatrixProductDiagonal_apply,
    harrisMatrixProductDiagonal_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Bounded equivalences of distinguished realizations give bounded equivalences of the product
realizations with the same `τ`. -/
theorem harrisMatrixProductAction_equivalent (R' : HarrisMatrixRealRepresentation.{0,h} n Unit ())
    (f : R.Space ≃L[ℂ] R'.Space) (hf : ∀ a x, f (R.action a x) = R'.action a (f x)) :
    ∃ F : PiLp 2 (fun _ : Fin m => R.Space) ≃L[ℂ] PiLp 2 (fun _ : Fin m => R'.Space),
      ∀ g x, F (harrisMatrixProductAction n d R τ g x) = harrisMatrixProductAction n d R' τ g (F x) := by
  refine ⟨(PiLp.continuousLinearEquiv 2 ℂ _).trans
    ((ContinuousLinearEquiv.piCongrRight fun _ : Fin m => f).trans
      (PiLp.continuousLinearEquiv 2 ℂ _).symm), fun g x => ?_⟩
  ext i
  change f (harrisMatrixProductAction n d R τ g x i) = _
  rw [harrisMatrixProductAction_apply, harrisMatrixProductAction_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hf]
  rfl

/-- The `τ`-multiplicity space of the product realization is nonzero. -/
theorem harrisMatrixProductMultiplicity_nontrivial (hm : 0 < m)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Nontrivial (multiplicitySpace (harrisMatrixProductAction n d R τ) J τ) :=
  let _ : Nontrivial R.Space := R.irreducible.1
  (harrisMatrixProductMultiplicityEquiv n d R τ hm hτi).toEquiv.symm.nontrivial

/-- The `τ`-multiplicity realization of the product realization `τ ⊗ R` is equivalent to `R`. -/
theorem harrisMatrixProductMultiplicity_isEquivalent (hm : 0 < m) (hτ : Continuous τ)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hτd : ∀ (γ : ℝ → ↥(HarrisUnitaryGroup n I d)) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent γ X → ∀ i l,
        HasDerivAt (fun t => τ ((harrisMatrixUnitaryProductEquiv n d).symm (γ t)).2 i l)
          (dτ X i l) 0)
    (hτad : ∀ (k : harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2 * dτ X =
        dτ ((harrisUnitaryStabilizerPair n I d).ad k X) *
          τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2)
    (hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hPu : ∀ (g : HarrisUnitaryGroup n I d)
      (x y : (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).Space),
      ⟪(harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action g x,
        (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action g y⟫_ℂ =
        ⟪x, y⟫_ℂ)
    (hM : Nontrivial (multiplicitySpace
      (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action
      (harrisMatrixCompactComplement n d) τ)) :
    (harrisMatrixMultiplicityRepresentation n d
      (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad) τ hτ hPu hτu hτi
      hM).IsEquivalent R := by
  let E := harrisMatrixProductMultiplicityEquiv n d R τ hm hτi
  refine ⟨E.symm, fun a x => ?_⟩
  change E.symm (multiplicityAction (harrisMatrixProductAction n d R τ) J τ inc commutes a x) =
    R.action a (E.symm x)
  apply E.injective
  rw [E.apply_symm_apply, harrisMatrixProductMultiplicityEquiv_action]
  exact congrArg _ (E.apply_symm_apply x).symm

/-- The product realization `τ ⊗ R` of an irreducible unitary type `τ` of the compact complement
and a distinguished-factor realization `R`: it is square-integrable when `R` is, it has central
character `η` when `R` has the restricted central character and `τ` is the scalar `η` on central
elements, and its `τ`-multiplicity realization is equivalent to `R`. -/
def HarrisMatrixProductRealizationStatement [Finite I] : Prop :=
  ∀ (hm : 0 < m) (hτ : Continuous τ)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hτd : ∀ (γ : ℝ → ↥(HarrisUnitaryGroup n I d)) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent γ X → ∀ i l,
        HasDerivAt (fun t => τ ((harrisMatrixUnitaryProductEquiv n d).symm (γ t)).2 i l)
          (dτ X i l) 0)
    (hτad : ∀ (k : harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2 * dτ X =
        dτ ((harrisUnitaryStabilizerPair n I d).ad k X) *
          τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2)
    (hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ),
    (∀ (ω : Measure U) (μ : Measure U₁) (ν : Measure J),
      ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
      IsHarrisMatrixDiscreteSeries n Unit () R.action μ →
      IsHarrisMatrixDiscreteSeries n I d
        (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action ω) ∧
    (∀ η : Subgroup.center U →* ℂˣ,
      (∀ (z : Subgroup.center U₁) (x : R.Space),
        R.action z.val x = ((η.comp (harrisMatrixDistinguishedCenterInclusion n d) z : ℂˣ) : ℂ) • x) →
      (∀ (c : J) (hc : (c : U) ∈ Subgroup.center U), τ c = ((η ⟨c, hc⟩ : ℂˣ) : ℂ) • 1) →
      ∀ (z : Subgroup.center U)
        (x : (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).Space),
        (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action z.val x =
          ((η z : ℂˣ) : ℂ) • x) ∧
    ((∀ (a : U₁) (v w : R.Space), ⟪R.action a v, R.action a w⟫_ℂ = ⟪v, w⟫_ℂ) →
      ∃ (hPu : ∀ (g : HarrisUnitaryGroup n I d)
          (x y : (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).Space),
          ⟪(harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action g x,
            (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action g y⟫_ℂ =
            ⟪x, y⟫_ℂ)
        (hM : Nontrivial (multiplicitySpace
          (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad).action J τ)),
        (harrisMatrixMultiplicityRepresentation n d
          (harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad) τ hτ hPu hτu hτi
          hM).IsEquivalent R)

theorem harrisMatrixProductRealization_statement [Finite I] :
    HarrisMatrixProductRealizationStatement n d R τ dτ := by
  intro hm hτ hτi hτd hτad hτu
  refine ⟨fun ω μ ν _ _ _ hR => ?_, fun η hR hτz z x => ?_, fun hRu => ?_⟩
  · exact isHarrisMatrixDiscreteSeries_harrisMatrixProduct n d R τ ω μ ν hR hτ hτu
  · exact harrisMatrixProductAction_center n d R τ η hR hτz z x
  · exact ⟨inner_harrisMatrixProductAction n d R τ hRu hτu,
      harrisMatrixProductMultiplicity_nontrivial n d R τ hm hτi,
      harrisMatrixProductMultiplicity_isEquivalent n d R τ dτ hm hτ hτi hτd hτad hτu _ _⟩

end Langlands.Shimura.KottwitzReal

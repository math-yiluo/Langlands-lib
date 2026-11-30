import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.InfinityMonodromyLadic
import Langlands.Correspondence.Laumon.TensorCharacterLine
import Langlands.Correspondence.Laumon.SlopesProof
import Langlands.Correspondence.Laumon.SlopeSummandTwist
import Langlands.Correspondence.Laumon.FourierWeilComparisonProof

/-!
# Laumon's Corollaire (2.3.1.2) from the conductor formulas

`FourierLissityAtFinitePointsReductionStatement` is the implication from Laumon's lissity criterion
for shifted perverse sheaves on a curve (`CurvePerverseLissityStatement`), the conductor formulas
for the transform (`FourierLocalRankStatement`), Laumon's Proposition (2.1.2.7)
(`SwanOneTensorStatement`) and the three properties of the local monodromy at `∞` of the module
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties` to
`FourierLissityAtFinitePointsStatement`. The theorem
`fourierLissityAtFinitePoints_of_conductorFormulas` proves it.
-/

noncomputable section

universe u u₁ u₂ u₃ u₄ u₅

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open LocalNumerical

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Points

variable (k : Type u) [Field k]

/-- The rational point `a` of the line has a finite residue field when `k` is finite. -/
theorem fourierPoint_mem_finitePoints [Finite k] (a : k) :
    fourierPoint k a ∈ (fourierLine k).left.finitePoints :=
  Scheme.Hom.mem_finitePoints_of_comp_eq_id (affineLine k ↘ Spec (.of k)) (rationalPointHom k a)
    (AffineSpace.homOfVector_over _ _) _

/-- The point of `A` under a rational point of `A_{k₁}`, for a finite field `k₁`, has a finite
residue field. -/
theorem fourierBaseChangePoint_mem_finitePoints (k₁ : Type u) [Field k₁] [Finite k₁]
    [Algebra k k₁] (a₁ : k₁) :
    fourierBaseChangePoint k k₁ a₁ ∈ (fourierLine k).left.finitePoints :=
  Scheme.Hom.map_mem_finitePoints _ (fourierPoint_mem_finitePoints k₁ a₁)

/-- For finite fields `k ⊂ k₁`, the character `ψ ∘ Tr_{k₁/k}` is nontrivial when `ψ` is: the
trace is surjective. -/
theorem traceCharacter_ne_one [Finite k] (k₁ : Type u) [Field k₁] [Finite k₁] [Algebra k k₁]
    {E : Type*} [CommMonoid E] {ψ : AddChar k E} (hψ : ψ ≠ 1) : traceCharacter k ψ k₁ ≠ 1 := by
  intro h
  apply hψ
  ext x
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective k k₁ x
  simpa using DFunLike.congr_fun h y

/-- For a finite field `k` of characteristic different from `ℓ`, the prime `ℓ` is nonzero in the
residue field of `k((1/x))`. -/
theorem natCast_ne_zero_residue_laurentSeries [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] : ((ℓ : ℕ) : 𝓀[LaurentSeries k]) ≠ 0 := by
  have hk : (ℓ : k) ≠ 0 := fun h => (Fact.out : ringChar k ≠ ℓ)
    ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar k) Fact.out).mp
      ((CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h))
  intro h
  apply hk
  simpa only [map_natCast, map_zero] using congrArg (LocalField.Laurent.residueEquiv k) h

end Points

section Perverse

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The arithmetic Fourier transform of a complex with perverse Weil realization has perverse
Weil realization: the Weil realization intertwines it with the Fourier transform of Weil
complexes (`arithmeticFourierWeilComparison`), which preserves perversity for `ψ ≠ 1`
(`isCurvePerverse_fourierTransform_obj_iff`). -/
theorem isCurvePerverse_boundedConstructibleArithmeticFourier (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)) := by
  let _ : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
  obtain ⟨e, _⟩ := arithmeticFourierWeilComparison k ℓ ψ
  have h := (isCurvePerverse_fourierTransform_obj_iff ψ hψ
    ((weilRealization k ℓ (fourierLine k)).obj K)).2 hK
  exact ObjectProperty.prop_of_iso _ (e.app K).symm h

end Perverse

section SwanOne

variable {K : Type u₁} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type u₂} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type u₃} [Group H] [TopologicalSpace H] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The equality case of Laumon (2.1.2.7)(ii) for `V_1 ⊗ L`.** Let `L` be isomorphic to the line
of a character `χ` of Swan conductor `1`, and `W = V_1` the slope-one summand of `A`. The Swan
conductor of the image `W ⊗ L` of `W ⊗ L → A ⊗ L`, computed from the slope decomposition of
`A ⊗ L`, equals `dim W` if and only if `W = 0` or `(W ⊗ L)^{G^{1-ε}} = 0` for some
`ε ∈ [0, 1/dim W[`. This is `SwanOneTensorStatement`, transported from the twist of `A` by `χ`
to `A ⊗ L`. -/
theorem slopeOneTwisted_eq_iff (hST : SwanOneTensorStatement.{u₁, u₂, u₃, u₄})
    (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (f : H →* (Ω ≃ₐ[K] Ω)) (hf : Topology.IsEmbedding f)
    (hI : absoluteInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, u₃, u₄} (PadicAlgCl ℓ) H) (hAc : IsLadicContinuous ℓ A)
    (hAf : IsLadicDefinedOverFiniteExtension ℓ A)
    (L : FiniteRepresentation.{0, u₃, u₅} (PadicAlgCl ℓ) H) (hLc : IsLadicContinuous ℓ L)
    (hLf : IsLadicDefinedOverFiniteExtension ℓ L) (χ : H →* (PadicAlgCl ℓ)ˣ)
    (e : FiniteRepresentation.Equiv L (ladicCharacterLine χ))
    (hχ : ladicSwan f (ladicCharacterLine χ) = 1) :
    (∑ᶠ μ : ℝ, μ * (Module.finrank (PadicAlgCl ℓ) ↥(slopeSummand f
        (FiniteRepresentation.of (A.representation.tprod L.representation)) μ ⊓
        LinearMap.range (TensorProduct.map (slopeSummand f A 1).subtype
          (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L))) : ℝ)) =
        (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A 1) : ℝ) ↔
      slopeSummand f A 1 = ⊥ ∨ ∃ ε : ℝ, 0 ≤ ε ∧
        ε < 1 / (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A 1) : ℝ) ∧
        LinearMap.range (TensorProduct.map (slopeSummand f A 1).subtype
          (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L)) ⊓
          fixedVectors (FiniteRepresentation.of
            (A.representation.tprod L.representation)).representation
            ((localAbsoluteUpperRamificationGroup K Ω (1 - ε)).comap f) = ⊥ := by
  have hsum : (∑ᶠ μ : ℝ, μ * (Module.finrank (PadicAlgCl ℓ) ↥(slopeSummand f
        (FiniteRepresentation.of (A.representation.tprod L.representation)) μ ⊓
        LinearMap.range (TensorProduct.map (slopeSummand f A 1).subtype
          (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L))) : ℝ)) =
      ∑ᶠ μ : ℝ, μ * (Module.finrank (PadicAlgCl ℓ)
        ↥(slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ slopeSummand f A 1) : ℝ) :=
    finsum_congr fun μ => by rw [finrank_slopeSummand_inf_range_tprod f A L χ e]
  rw [hsum]
  simp_rw [range_tprod_inf_fixedVectors_eq_bot_iff A L χ e]
  by_cases hW : slopeSummand f A 1 = ⊥
  · refine iff_of_true ?_ (Or.inl hW)
    have h0 : Module.finrank (PadicAlgCl ℓ) (slopeSummand f A 1) = 0 :=
      Submodule.finrank_eq_zero.2 hW
    rw [h0, Nat.cast_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
    have h1 : Module.finrank (PadicAlgCl ℓ)
        ↥(slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ slopeSummand f A 1) = 0 := by
      have hb : slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ slopeSummand f A 1 = ⊥ :=
        eq_bot_iff.2 (inf_le_right.trans (eq_bot_iff.1 hW))
      rw [hb, finrank_bot]
    rw [h1, Nat.cast_zero, mul_zero]
  · rw [or_iff_right hW]
    have hχc : IsLadicContinuous ℓ (ladicCharacterLine χ) := IsLadicContinuous.of_equiv ℓ e hLc
    have hχf : IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine χ) :=
      IsLadicDefinedOverFiniteExtension.of_equiv ℓ e hLf
    exact (hST K Ω ℓ hℓ H f hf hI χ hχc hχf hχ A hAc hAf).2.2.2.2.2.2 hW

end SwanOne

section Degree

/-- An alternating sum over degrees that only has a term in degree `-1`. -/
theorem finsum_negOnePow_int (g : ℤ → ℤ) (h : ∀ n, n ≠ -1 → g n = 0) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * g n = -g (-1) := by
  rw [finsum_eq_single _ (-1) fun n hn => by rw [h n hn, mul_zero]]
  simp [Int.negOnePow_neg, Int.negOnePow_one]

/-- An alternating sum over degrees that only has a term in degree `-1`, with real values. -/
theorem finsum_negOnePow_real (g : ℤ → ℝ) (h : ∀ n, n ≠ -1 → g n = 0) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℝ) * g n = -g (-1) := by
  rw [finsum_eq_single _ (-1) fun n hn => by rw [h n hn, mul_zero]]
  simp [Int.negOnePow_neg, Int.negOnePow_one]

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fact (ringChar k ≠ ℓ)] in
/-- A slope summand of a zero-dimensional representation is zero-dimensional. -/
theorem finrank_slopeSummand_eq_zero {K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {n : ℤ} (h : Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K' n) = 0) (μ : ℝ) :
    Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K' n) μ) =
      0 :=
  Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h.le)

variable {k ℓ}

/-- For `K` with perverse Weil realization, the signed slope rank at `∞` is minus the slope
rank of the local monodromy in degree `-1`. -/
theorem infinitySlopeRank_eq_neg (hDeg : PerverseInfinityDegreeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) (I : Set ℝ) :
    infinitySlopeRank k ℓ K I = -∑ᶠ (μ : ℝ) (_ : μ ∈ I),
      (Module.finrank (PadicAlgCl ℓ)
        (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ) : ℤ) := by
  unfold infinitySlopeRank
  refine finsum_negOnePow_int _ fun n hn => ?_
  have h0 := finrank_slopeSummand_eq_zero k ℓ (hDeg k ℓ K hK n hn)
  exact finsum_eq_zero_of_forall_eq_zero fun μ => by simp [h0 μ]

/-- For `K` with perverse Weil realization, the signed slope Swan conductor at `∞` is minus that
of the local monodromy in degree `-1`. -/
theorem infinitySlopeSwan_eq_neg (hDeg : PerverseInfinityDegreeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) (I : Set ℝ) :
    infinitySlopeSwan k ℓ K I = -∑ᶠ (μ : ℝ) (_ : μ ∈ I), μ *
      (Module.finrank (PadicAlgCl ℓ)
        (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ) : ℝ) := by
  unfold infinitySlopeSwan
  refine finsum_negOnePow_real _ fun n hn => ?_
  have h0 := finrank_slopeSummand_eq_zero k ℓ (hDeg k ℓ K hK n hn)
  exact finsum_eq_zero_of_forall_eq_zero fun μ => by simp [h0 μ]

/-- For `K` with perverse Weil realization and a finite extension `k₁` of `k`, the signed slope
rank of `K` at `∞` on `{1}` is minus the dimension of the slope-one summand `V_1` of
`(𝓗⁻¹K_{k₁})_{η_∞}`, computed over `k₁((1/x))`. -/
theorem infinitySlopeRank_one_eq (hDeg : PerverseInfinityDegreeStatement.{u})
    (hBC : InfinitySlopeBaseChangeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] :
    ((infinitySlopeRank k ℓ K {1} : ℤ) : ℝ) = -(Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _)
        (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)) 1) : ℝ) := by
  rw [infinitySlopeRank_eq_neg hDeg K hK, finsum_mem_singleton, hBC k ℓ k₁ K (-1) 1]
  push_cast
  rfl

/-- For `K` with perverse Weil realization, the signed twisted Swan conductor
`slopeOneTwistedSwan` of `K_{k₁}` is minus the term of degree `-1`: in the other degrees the
slope-one summand vanishes, since its dimension is that of the slope-one summand over `k`. -/
theorem slopeOneTwistedSwan_eq_neg (hDeg : PerverseInfinityDegreeStatement.{u})
    (hBC : InfinitySlopeBaseChangeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (ψ₁ : AddChar k₁ (PadicAlgCl ℓ)) (a₁ : k₁) :
    slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) ψ₁ a₁ =
      -∑ᶠ μ : ℝ, μ * (Module.finrank (PadicAlgCl ℓ)
        ↥(slopeSummand (MonoidHom.id _)
          (infinityTwistedMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1) ψ₁ a₁) μ ⊓
          slopeOneTwistedSubspace k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1) ψ₁ a₁) : ℝ) := by
  unfold slopeOneTwistedSwan
  refine finsum_negOnePow_real _ fun n hn => ?_
  have hW : Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
      (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) 1) = 0 := by
    rw [hBC k ℓ k₁ K n 1]
    exact finrank_slopeSummand_eq_zero k ℓ (hDeg k ℓ K hK n hn) 1
  have hR : Module.finrank (PadicAlgCl ℓ)
      (slopeOneTwistedSubspace k₁ ℓ (fourierBaseChange k ℓ k₁ K) n ψ₁ a₁) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_tensorProduct, hW, zero_mul]
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  rw [Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_right).trans hR.le), Nat.cast_zero,
    mul_zero]

end Degree

section Criteria

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **Lissity at a point `a₁ ≠ 0`, local form.** For `K` with perverse Weil realization and
`a₁ ≠ 0` in a finite extension `k₁` of `k`, the signed twisted Swan conductor satisfies
`-slopeOneTwistedSwan = dim V_1` if and only if `V_1 = 0` or `(V_1 ⊗ Lψ∘Tr(a₁ x))^{G^{1-ε}} = 0`
for some `ε ∈ [0, 1/dim V_1[`, where `V_1` is the slope-one summand of `(𝓗⁻¹K_{k₁})_{η_∞}`. -/
theorem neg_slopeOneTwistedSwan_eq_iff (hST : SwanOneTensorStatement.{u, u, u, u + 1})
    (hDeg : PerverseInfinityDegreeStatement.{u}) (hBC : InfinitySlopeBaseChangeStatement.{u})
    (hKer : InfinityKernelLineStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
    (ha₁ : a₁ ≠ 0) :
    -slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁ =
        (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
          (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)) 1) : ℝ) ↔
      slopeSummand (MonoidHom.id _) (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)) 1 =
          ⊥ ∨
        ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
          (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)) 1) : ℝ) ∧
          slopeOneTwistedSubspace k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)
              (traceCharacter k ψ k₁) a₁ ⊓
            fixedVectors (infinityTwistedMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)
              (traceCharacter k ψ k₁) a₁).representation
              ((localAbsoluteUpperRamificationGroup (LaurentSeries k₁)
                (SeparableClosure (LaurentSeries k₁)) (1 - ε)).comap (MonoidHom.id _)) = ⊥ := by
  have hneg := slopeOneTwistedSwan_eq_neg hDeg hBC K hK k₁ (traceCharacter k ψ k₁) a₁
  rw [hneg, neg_neg]
  have hχ := hKer k₁ ℓ (traceCharacter k ψ k₁) (traceCharacter_ne_one k k₁ hψ)
  let χ := hχ.choose
  have hχs : ladicSwan (MonoidHom.id _) (ladicCharacterLine (χ a₁)) = 1 :=
    hχ.choose_spec.2.2 a₁ ha₁
  have e := (hχ.choose_spec.2.1 a₁).some
  have hA := infinityMonodromy_ladic k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)
  have hL := infinityMonodromy_ladic k₁ ℓ (fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁) 0
  have hemb : Topology.IsEmbedding
      (MonoidHom.id Gal(SeparableClosure (LaurentSeries k₁)/LaurentSeries k₁)) := by
    rw [MonoidHom.coe_id]
    exact Topology.IsEmbedding.id
  have hI : absoluteInertia (LaurentSeries k₁) (SeparableClosure (LaurentSeries k₁)) ≤
      (MonoidHom.id Gal(SeparableClosure (LaurentSeries k₁)/LaurentSeries k₁)).range :=
    fun x _ => MonoidHom.mem_range.2 ⟨x, rfl⟩
  have key := slopeOneTwisted_eq_iff hST (natCast_ne_zero_residue_laurentSeries k₁ ℓ)
    (MonoidHom.id _) hemb hI (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1)) hA.1 hA.2
    (infinityMonodromy k₁ ℓ (fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁) 0) hL.1 hL.2
    (χ a₁) e hχs
  exact key

/-- **Lissity at the origin, local form.** For `K` with perverse Weil realization, the signed
slope rank and slope Swan conductor of `K` at `∞` on `[0, 1[` agree if and only if the local
monodromy `V = (𝓗⁻¹K)_{η_∞}` has no slope `< 1`: their difference is
`-Σ_{μ ∈ [0,1[} (1 - μ) dim V_μ`,
a sum of nonpositive terms over the finitely many slopes of `V`. -/
theorem infinitySlopeRank_eq_infinitySlopeSwan_iff (hDeg : PerverseInfinityDegreeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    ((infinitySlopeRank k ℓ K (Set.Ico 0 1) : ℤ) : ℝ) = infinitySlopeSwan k ℓ K (Set.Ico 0 1) ↔
      ∀ μ : ℝ, μ < 1 → slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ = ⊥ := by
  classical
  have hA0 := infinityMonodromy_ladic k ℓ K (-1)
  have hfin : (slopeSupport (MonoidHom.id _) (infinityMonodromy k ℓ K (-1))).Finite :=
    ((slopesExact (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ℓ
      (natCast_ne_zero_residue_laurentSeries k ℓ) _ (MonoidHom.id _) Topology.IsEmbedding.id
      (fun x _ => ⟨x, rfl⟩)).1 _ hA0.1 hA0.2).1
  let d : ℝ → ℕ := fun μ => Module.finrank (PadicAlgCl ℓ)
    (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ)
  let t : Finset ℝ := hfin.toFinset.filter (· ∈ Set.Ico (0 : ℝ) 1)
  have hsub : ∀ μ ∈ Set.Ico (0 : ℝ) 1, d μ ≠ 0 → μ ∈ t := fun μ hμ hd =>
    Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 fun hb => hd (by simp [d, hb]), hμ⟩
  have ht : (↑t : Set ℝ) ⊆ Set.Ico (0 : ℝ) 1 := fun μ hμ => (Finset.mem_filter.1 hμ).2
  rw [infinitySlopeRank_eq_neg hDeg K hK, infinitySlopeSwan_eq_neg hDeg K hK,
    finsum_mem_eq_sum_of_subset _
      (fun μ ⟨hμ, hs⟩ => hsub μ hμ (by exact_mod_cast Function.mem_support.1 hs)) ht,
    finsum_mem_eq_sum_of_subset _
      (fun μ ⟨hμ, hs⟩ => hsub μ hμ fun h => hs (by simp [d, h])) ht]
  push_cast
  rw [neg_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hnn : ∀ μ ∈ t, 0 ≤ (d μ : ℝ) - μ * (d μ : ℝ) := fun μ hμ => by
    have h1 : μ < 1 := (ht hμ).2
    have h2 : (0 : ℝ) ≤ d μ := Nat.cast_nonneg _
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h μ hμ
    by_contra hb
    rcases lt_or_ge μ 0 with hneg | hnn'
    · exact hb (slopeSummand_of_neg (MonoidHom.id _) _ hneg)
    · have hd : d μ ≠ 0 := fun h0 => hb (Submodule.finrank_eq_zero.1 h0)
      have h1 := h μ (hsub μ ⟨hnn', hμ⟩ hd)
      have h2 : (1 - μ) * (d μ : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact hd (by exact_mod_cast h3)
  · intro h μ hμ
    have h0 : d μ = 0 := by simp [d, h μ (ht hμ).2]
    rw [h0, Nat.cast_zero, mul_zero, sub_zero]

end Criteria

/-- **Laumon's Corollaire (2.3.1.2) from the conductor formulas.** The lissity criterion
`FourierLissityAtFinitePointsStatement` follows from Laumon's lissity criterion for shifted
perverse sheaves on a curve (`CurvePerverseLissityStatement`), the conductor formulas of
Proposition (2.3.1.1) (`FourierLocalRankStatement`), Proposition (2.1.2.7)
(`SwanOneTensorStatement`) and three properties of the local monodromy at `∞`: only degree `-1`
contributes for perverse complexes (`PerverseInfinityDegreeStatement`), slope dimensions do not
change under a finite extension of `k` (`InfinitySlopeBaseChangeStatement`), and the kernels
`Lψ(ax)` are lines of Swan conductor `1` for `a ≠ 0` (`InfinityKernelLineStatement`). -/
def FourierLissityAtFinitePointsReductionStatement : Prop :=
  CurvePerverseLissityStatement.{u} → FourierLocalRankStatement.{u} →
    SwanOneTensorStatement.{u, u, u, u + 1} → PerverseInfinityDegreeStatement.{u} →
    InfinitySlopeBaseChangeStatement.{u} → InfinityKernelLineStatement.{u} →
    FourierLissityAtFinitePointsStatement.{u}

/-- Proof of `FourierLissityAtFinitePointsReductionStatement`. -/
theorem fourierLissityAtFinitePoints_of_conductorFormulas :
    FourierLissityAtFinitePointsReductionStatement.{u} := by
  intro hCPL hFLR hST hDeg hBC hKer k _ _ ℓ _ _ ψ hψ K hK
  dsimp only
  have hSmooth' : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom := hSmooth'
  have hK' := isCurvePerverse_boundedConstructibleArithmeticFourier k ℓ ψ hψ K hK
  have hlisse : ∀ z : (fourierLine k).left.finitePoints,
      IsLisseAtPoint ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
          z.1 ↔
        stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
          genericRank ℓ (fourierLine k).left
            ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) := fun z =>
    (hCPL k ℓ (fourierLine k) _ hK' z).2.2.2.2.trans (hCPL k ℓ (fourierLine k) _ hK' z).2.2.2.1
  have hF := hFLR k ℓ ψ hψ K hK
  dsimp only at hF
  obtain ⟨-, -, hii, hiii, -, -, -⟩ := hF
  refine ⟨fun k₁ _ _ _ _ a₁ ha₁ => ?_, ?_⟩
  · let z : (fourierLine k).left.finitePoints :=
      ⟨_, fourierBaseChangePoint_mem_finitePoints k k₁ a₁⟩
    rw [hlisse z, ← Int.cast_inj (α := ℝ), hii k₁ a₁ z ha₁ rfl,
      infinitySlopeRank_one_eq hDeg hBC K hK k₁]
    refine Iff.trans ?_ (neg_slopeOneTwistedSwan_eq_iff hST hDeg hBC hKer ψ hψ K hK k₁ a₁ ha₁)
    constructor <;> intro h <;> linarith
  · let z : (fourierLine k).left.finitePoints := ⟨_, fourierPoint_mem_finitePoints k 0⟩
    rw [hlisse z, ← Int.cast_inj (α := ℝ), hiii z rfl]
    refine Iff.trans ?_ (infinitySlopeRank_eq_infinitySlopeSwan_iff hDeg K hK)
    constructor <;> intro h <;> linarith

end Langlands.Henniart.Laumon

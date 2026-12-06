import Langlands.Representation.Archimedean.CompactHilbertAdmissibility
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryHarishChandraProof
import Langlands.Shimura.Unitary.HarrisUnitaryMultiplicityRepresentation
import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction

/-! # Compact-finite realization of a Hilbert constituent -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)} (L : HarrisUnitaryQuotientL2 n I d Δ)
  (σ : HarrisUnitaryGroup n I d →* (H →L[ℂ] H))

private local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup (harrisUnitarySmoothQuotient n I d Δ)
private local instance : CompactSpace (harrisUnitaryCompact n I d) :=
  compactSpace_harrisUnitaryCompact n I d
local instance : SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  Langlands.LinearLieGroup.secondCountableTopology_subgroup _
local instance : SecondCountableTopology (harrisUnitaryCompact n I d) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : MeasurableSpace (harrisUnitaryCompact n I d) :=
  borel (harrisUnitaryCompact n I d)
private local instance : BorelSpace (harrisUnitaryCompact n I d) := ⟨rfl⟩

/-- A square-integrable realization of an archimedean Hilbert representation, together
with the identification of its compact-finite vectors with the quotient constituent. -/
structure HarrisUnitaryCompactFiniteRealization where
  summand : HarrisUnitaryMatsushimaSummand n I d Δ L (harrisUnitarySmoothLieAction Δ)
  isometry : H →ₗᵢ[ℂ] Lp ℂ 2 L.measure
  intertwines : ∀ g v, isometry (σ g v) = L.rightAction g (isometry v)
  range_eq : isometry.toLinearMap.range = summand.hilbert
  finiteEquiv : summand.space ≃ₗ[ℂ] (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toSubmodule
  finiteEquiv_apply : ∀ f, isometry (finiteEquiv f).val = L.smoothEmbedding f.val

variable [CompleteSpace H]

private theorem exists_isometricIntertwiner
    (hu : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ)
    (T : boundedIntertwiners σ L.rightAction) (hT : T.val ≠ 0) :
    ∃ U : H →ₗᵢ[ℂ] Lp ℂ 2 L.measure, ∀ g x, U (σ g x) = L.rightAction g (U x) := by
  let : Nontrivial H := hirr.1
  have hTadj := adjoint_mem_boundedIntertwiners σ L.rightAction hu L.inner_preserving T
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute σ hu hirr (T.val.adjoint.comp T.val)
    (fun g => ContinuousLinearMap.ext fun z => by
      change T.val.adjoint (T.val (σ g z)) = σ g (T.val.adjoint (T.val z))
      rw [T.property]
      exact hTadj g _)
  have hcNorm : ‖c‖ = ‖T.val‖ ^ 2 := by
    simpa only [hc, norm_smul, ContinuousLinearMap.norm_id, mul_one, pow_two]
      using T.val.norm_adjoint_comp_self
  have hnorm (z : H) : ‖T.val z‖ = ‖T.val‖ * ‖z‖ := by
    have hinnerT : ⟪T.val z, T.val z⟫_ℂ = c * ⟪z, z⟫_ℂ := by
      rw [← T.val.adjoint_inner_right]
      change ⟪z, (T.val.adjoint.comp T.val) z⟫_ℂ = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    apply (sq_eq_sq₀ (norm_nonneg (T.val z)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_norm, hcNorm, mul_pow] using congrArg norm hinnerT
  let s : ℂ := (‖T.val‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖T.val‖⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)))
  refine ⟨{ toLinearMap := s • T.val.toLinearMap
            norm_map' := fun z => by
              change ‖s • T.val z‖ = ‖z‖
              rw [norm_smul, hs, hnorm, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT),
                one_mul] }, fun g z => ?_⟩
  change s • T.val (σ g z) = L.rightAction g (s • T.val z)
  rw [T.property, map_smul]

omit [CompleteSpace H] in
private theorem isIrreducible_isometricRange
    (U : H →ₗᵢ[ℂ] Lp ℂ 2 L.measure) (hU : ∀ g x, U (σ g x) = L.rightAction g (U x))
    (hirr : IsTopologicallyIrreducible σ) (Q : Submodule ℂ (Lp ℂ 2 L.measure))
    (hle : Q ≤ U.toLinearMap.range) (hclosed : IsClosed (Q : Set (Lp ℂ 2 L.measure)))
    (hinv : ∀ g, ∀ x ∈ Q, L.rightAction g x ∈ Q) :
    Q = ⊥ ∨ Q = U.toLinearMap.range := by
  let R := Q.comap U.toLinearMap
  have hR : R.map U.toLinearMap = Q := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      obtain ⟨x, hx⟩ := hle hy
      refine ⟨x, ?_, hx⟩
      change U.toLinearMap x ∈ Q
      simpa only [hx] using hy
  rcases hirr.2 R (hclosed.preimage U.continuous) (fun g x hx => by
    change U (σ g x) ∈ Q
    rw [hU]
    exact hinv g _ hx) with hb | ht
  · left
    rw [← hR, hb, Submodule.map_bot]
  · right
    rw [← hR, ht, Submodule.map_top]

omit [Fintype I] [CompleteSpace H] in
private theorem isFiniteVector_stabilizer_iff (x : H) :
    FiniteVectors.IsFiniteVector
        (linearRepresentation (G := harrisUnitaryCompact n I d)
          (σ.comp (harrisUnitaryCompact n I d).subtype)) x ↔
      x ∈ (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toSubmodule := by
  change Module.Finite ℂ (Submodule.span ℂ
      (Set.range fun k : harrisUnitaryCompact n I d => σ k.val x)) ↔
    Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => σ k.val x))
  let e := harrisUnitaryCompactComparison n I d
  have he : (fun k : harrisUnitaryCompact n I d => σ k.val x) =
      (fun k : harrisUnitaryK n I d => σ k.val x) ∘ e := by
    funext k
    rfl
  rw [he, e.surjective.range_comp]

set_option maxHeartbeats 600000 in
/-- A nonzero bounded intertwiner into the compact quotient gives an isometric realization
and identifies all compact-finite vectors with the smooth quotient constituent. -/
theorem exists_harrisUnitaryCompactFiniteRealization (hn : 1 < n) [DiscreteTopology Δ]
    [CompactSpace (LeftQuotient Δ)] (hu : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hσ : IsContinuousRepresentation σ) (hirr : IsTopologicallyIrreducible σ)
    (T : H →L[ℂ] Lp ℂ 2 L.measure) (hT : T ≠ 0)
    (hTe : ∀ g x, T (σ g x) = L.rightAction g (T x)) :
    Nonempty (HarrisUnitaryCompactFiniteRealization L σ) := by
  obtain ⟨U, hU⟩ := exists_isometricIntertwiner L σ hu hirr ⟨T, hTe⟩ hT
  let P := U.toLinearMap.range
  have hclosed : IsClosed (P : Set (Lp ℂ 2 L.measure)) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have hinv (g : HarrisUnitaryGroup n I d) : ∀ x ∈ P, L.rightAction g x ∈ P := by
    rintro _ ⟨v, rfl⟩
    exact ⟨σ g v, hU g v⟩
  have hP0 : P ≠ ⊥ := by
    let : Nontrivial H := hirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    intro hb
    have hm : U x ∈ P := ⟨x, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    exact hx (U.injective (hm.trans U.map_zero.symm))
  let π := harrisUnitarySmoothLieAction Δ
  have hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π :=
    isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction
  have hPir := isIrreducible_isometricRange L σ U hU hirr
  obtain ⟨hSi, hSa⟩ := harrisUnitaryHarishChandra n I d hn Δ inferInstance inferInstance
    π hπ L P hclosed hinv hP0 hPir
  let S := HarrisUnitaryMatsushimaSummand.ofHilbert (Nat.zero_lt_of_lt hn) hπ L P hclosed hinv hP0
    hPir hSi hSa
  let inc : S.space →ₗ[ℂ] Lp ℂ 2 L.measure := L.smoothEmbedding.comp S.space.subtype
  have hinc (f : S.space) : inc f ∈ P := (mem_harrisUnitaryConstituent.mp f.property).1
  let j : S.space →ₗ[ℂ] H := U.equivRange.symm.toLinearEquiv.toLinearMap.comp (inc.codRestrict P hinc)
  have hj (f : S.space) : U (j f) = inc f :=
    congrArg Subtype.val (U.equivRange.apply_symm_apply ⟨inc f, hinc f⟩)
  have hinj : Function.Injective j := by
    intro f h he
    apply Subtype.ext
    apply L.smoothEmbedding_injective
    exact (hj f).symm.trans ((congrArg U he).trans (hj h))
  have hjK (k : harrisUnitaryCompact n I d) (f : S.space) :
      j (S.compactAction k f) = σ k.val (j f) := by
    apply U.injective
    rw [hj, hU, hj]
    exact (congrArg L.smoothEmbedding (S.compactAction_apply k f)).trans
      (L.smoothEmbedding_equivariant k f.val)
  have hd : DenseRange j := by
    intro x
    rw [U.isometry.isEmbedding.closure_eq_preimage_closure_image]
    have he : U '' Set.range j = (S.space.map L.smoothEmbedding : Set (Lp ℂ 2 L.measure)) := by
      ext y
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        exact ⟨f, f.property, (hj f).symm⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨j ⟨f, hf⟩, ⟨_, rfl⟩, hj ⟨f, hf⟩⟩
    rw [he, ← Submodule.topologicalClosure_coe]
    exact harrisUnitaryConstituentDense n I d hn Δ inferInstance inferInstance L P hclosed hinv
      ⟨x, rfl⟩
  let σK := σ.comp (harrisUnitaryCompact n I d).subtype
  have huK (k : harrisUnitaryCompact n I d) (x : H) : ‖σK k x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg (σK k x)) (norm_nonneg x),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (hu k.val x x)
  have hcK : IsContinuousRepresentation σK :=
    hσ.comp (continuous_subtype_val.prodMap continuous_id)
  obtain ⟨_, hrec⟩ := compactHilbertAdmissibility S.compactAction σK j hjK hinj hd
    S.isGKModule.1 S.admissible hcK huK
  let V := (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toSubmodule
  have hjV (f : S.space) : j f ∈ V :=
    (isFiniteVector_stabilizer_iff σ _).mp ((hrec _).mp ⟨f, rfl⟩)
  let jV := j.codRestrict V hjV
  refine ⟨⟨S, U, hU, rfl, LinearEquiv.ofBijective jV ⟨?_, ?_⟩, hj⟩⟩
  · intro f h he
    exact hinj (congrArg Subtype.val he)
  · intro v
    obtain ⟨f, hf⟩ := (hrec (v : H)).mpr ((isFiniteVector_stabilizer_iff σ _).mpr v.property)
    exact ⟨f, Subtype.ext hf⟩

end Langlands.Shimura

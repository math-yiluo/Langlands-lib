import Langlands.Representation.RealReductive.UnitaryCompactCentralizer
import Langlands.Representation.RealReductive.UnitaryCartan.RegularSlices
import Langlands.Representation.RealReductive.UnitaryCartan.RegularMeasures
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-!
# Uniqueness of orbit measures at regular points

For a regular point `δ` of `G = productUnitaryGroup ι n p`, the trace form
`B(X, Y) = ∑_i Re tr(X_i Y_i)` is nondegenerate on the Lie algebra of the centralizer of `δ`.
Hence a Haar measure on the centralizer with a given positive trace density is unique, and so
is the compatible measure on the coset space: the orbital integral at `δ` does not depend on the
chosen orbit measures.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.Shimura Langlands.TraceFormula
  Langlands.QuotientIntegration

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

omit [Fintype ι] in
/-- The factors of a regular point are semisimple. -/
theorem isSemisimple_toLin'_of_isRegularPoint {δ : G} (hδ : IsRegularPoint ι n p δ) (i : ι) :
    Module.End.IsSemisimple (unitaryMatrices ι n p δ i).toLin' := by
  obtain ⟨l, P, -, -, hP⟩ := exists_frame hδ
  have h1 : (((unitFactor P i)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      unitaryMatrices ι n p δ i * (unitFactor P i : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (l i) := by
    have h := congrFun hP i
    simp only [Pi.mul_apply] at h
    rw [unitFactor_inv_val, unitFactor_val, mul_assoc, h, ← mul_assoc]
    have h2 : ((P⁻¹ : Aˣ) : A) i * (P : A) i = 1 := by
      rw [← Pi.mul_apply, Units.inv_mul]
      rfl
    rw [h2, one_mul]
    rfl
  have h3 := Langlands.BaseChange.isSemisimple_toLin'_diagonal (l i)
  rw [← h1] at h3
  exact (Langlands.BaseChange.isSemisimple_toLin'_conj_iff (unitFactor P i) _).1 h3

/-- **Nondegeneracy of the trace form on a regular centralizer.** -/
theorem centralizerLie_trace_nondegenerate_of_isRegularPoint {δ : G}
    (hδ : IsRegularPoint ι n p δ) :
    ((productMatrixTraceForm (I := ι) (n := n)).restrict
      (centralizerLie ι n p (unitaryMatrices ι n p δ))).Nondegenerate := by
  have hsk : centralizerLie ι n p (unitaryMatrices ι n p δ) =
      skewCommutant (productUnitaryInvolution ι n p) (unitaryMatrices ι n p δ) := by
    ext X
    rw [centralizerLie, Submodule.mem_inf, LinearMap.mem_ker, Subalgebra.mem_toSubmodule,
      Subalgebra.mem_centralizer_iff]
    change (X + productUnitaryInvolution ι n p X = 0 ∧
        ∀ g ∈ ({unitaryMatrices ι n p δ} : Set A), g * X = X * g) ↔
      productUnitaryInvolution ι n p X = -X ∧ X * unitaryMatrices ι n p δ =
        unitaryMatrices ι n p δ * X
    rw [add_comm, add_eq_zero_iff_eq_neg]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact and_congr_right fun _ => eq_comm
  rw [hsk]
  refine productMatrixTraceForm_nondegenerate_skewCommutant p δ.val (1 : ℝˣ)
    (isSemisimple_toLin'_of_isRegularPoint hδ) ?_
  simpa only [Units.val_one, map_one, productUnitaryInvolution]
    using (AlgebraInvolution.mem_unitary_iff _ _).mp δ.property

/-- **Uniqueness of the centralizer measure.** At a regular point, two orbit measures of the
same positive trace density have the same Haar measure on the centralizer. -/
theorem OrbitMeasures.centralizer_eq_of_isRegularPoint {μG : Measure G} {δ : G}
    (hδ : IsRegularPoint ι n p δ) {c : ℝ} (hc : 0 < c) (M M' : OrbitMeasures ι n p μG δ c) :
    M.centralizer = M'.centralizer := by
  have := M.haar
  have := M'.haar
  have : SecondCountableTopology (pointCentralizer ι n p δ) := by
    let : SecondCountableTopology A :=
      inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
    let : SecondCountableTopology Aᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
    let : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
    let : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology _
    exact TopologicalSpace.Subtype.secondCountableTopology _
  exact eq_of_unitaryHasTraceDensity M.centralizer M'.centralizer hc
    (centralizerLie_trace_nondegenerate_of_isRegularPoint hδ) M.density M'.density

/-- **Uniqueness of the quotient measure.** At a regular point, two orbit measures of the same
positive trace density have the same measure on the coset space. -/
theorem OrbitMeasures.quotient_eq_of_isRegularPoint {μG : Measure G} {δ : G}
    (hδ : IsRegularPoint ι n p δ) {c : ℝ} (hc : 0 < c) (M M' : OrbitMeasures ι n p μG δ c) :
    M.quotient = M'.quotient := by
  have key : ∀ (μ₁ μ₂ : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μ₂]
      [IsMulRightInvariant μ₁] [IsMulRightInvariant μ₂]
      (ν₁ ν₂ : Measure (LeftQuotient (pointCentralizer ι n p δ))), μ₁ = μ₂ →
      IsCompatible (pointCentralizer ι n p δ) μG μ₁ ν₁ →
      IsCompatible (pointCentralizer ι n p δ) μG μ₂ ν₂ → ν₁ = ν₂ := by
    intro μ₁ μ₂ _ _ _ ν₁ ν₂ h h₁ h₂
    subst h
    exact h₁.unique (isClosed_pointCentralizer ι n p δ) h₂
  have := M'.haar
  have := M.rightInvariant
  have := M'.rightInvariant
  exact key _ _ _ _ (M.centralizer_eq_of_isRegularPoint hδ hc M') M.compatible M'.compatible

/-- At a regular point, the orbital integral does not depend on the orbit measures of a given
positive trace density. -/
theorem OrbitMeasures.orbitalIntegral_eq_of_isRegularPoint {μG : Measure G} {δ : G}
    (hδ : IsRegularPoint ι n p δ) {c : ℝ} (hc : 0 < c) (M M' : OrbitMeasures ι n p μG δ c)
    (f : G → ℂ) :
    orbitalIntegral δ M.quotient f = orbitalIntegral δ M'.quotient f := by
  rw [M.quotient_eq_of_isRegularPoint hδ hc M']

/-- **Independence of the stable orbital integral.** At a regular point `u`, any two complete
sets of representatives of the conjugacy classes in the stable class of `u`, with orbit measures
of the same positive trace density, give the same stable orbital integral. -/
theorem StableClassMeasures.stableOrbitalIntegral_eq_of_isRegularPoint {μG : Measure G}
    [IsMulLeftInvariant μG] {u : G} (hu : IsRegularPoint ι n p u) {c : ℝ} (hc : 0 < c)
    (S S' : StableClassMeasures ι n p μG u c) (f : G → ℂ) :
    S.stableOrbitalIntegral f = S'.stableOrbitalIntegral f := by
  choose π hπ using fun k => S'.exhaustive (S.representatives k) (S.stablyConjugate k)
  have hinj : Function.Injective π := by
    intro k k' h
    by_contra hne
    refine S.distinct hne ?_
    have h1 := hπ k
    have h2 := hπ k'
    rw [h] at h1
    exact (h1.symm.trans h2)
  have hsurj : Function.Surjective π := by
    intro j
    obtain ⟨k, hk⟩ := S.exhaustive (S'.representatives j) (S'.stablyConjugate j)
    refine ⟨k, ?_⟩
    by_contra hne
    exact S'.distinct hne ((hπ k).trans hk)
  have hterm : ∀ k, orbitalIntegral (S.representatives k) (S.orbit k).quotient f =
      orbitalIntegral (S'.representatives (π k)) (S'.orbit (π k)).quotient f := by
    intro k
    obtain ⟨M', hM'⟩ := (S.orbit k).exists_conj (hπ k).symm
    rw [← hM']
    exact M'.orbitalIntegral_eq_of_isRegularPoint
      ((S'.stablyConjugate (π k)).isRegularPoint hu) hc (S'.orbit (π k)) f
  unfold StableClassMeasures.stableOrbitalIntegral
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  exact Function.Bijective.sum_comp ⟨hinj, hsurj⟩
    (fun j => orbitalIntegral (S'.representatives j) (S'.orbit j).quotient f)

end

end Langlands.RealReductive

import Langlands.Representation.RealReductive.UnitaryCartan.WeylJacobianConjugation
import Langlands.Representation.RealReductive.UnitaryCartan.OrbitMeasureUniqueness
import Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration
import Langlands.BaseChange.WeylDiscriminantTopology

/-!
# Proof of the stable Weyl integration formula near a regular point

For `G = productUnitaryGroup ι n p` and a regular point `γ₀`, this file proves
`UnitaryStableWeylIntegrationStatement` (theorem `unitaryStableWeylIntegration`): for `φ`
supported near the characteristic polynomials of `γ₀`,
`∫_G f · (φ ∘ χ) dμG = ∫_U φ(χ(u)) |det(1 - Ad(u⁻¹))|_{𝔤/𝔤_{γ₀}} SO_u(f) dμ₀(u)`.

Let `δ_j = y_j γ₀ y_j⁻¹` represent the conjugacy classes in the stable class of `γ₀`, with
centralizers `H_j`, and let `ψ_j : H_{γ₀} ≃ H_j` be conjugation by `y_j`. On each slice
`H_j \ G × ψ_j(U)` the map `(H_j x, w) ↦ x⁻¹ w x` is injective, the images of different slices
are disjoint, and together they cover the points whose characteristic polynomials lie in the
neighbourhood `N` of `exists_regularSlice`. The local Weyl formula
(`IsExpLieAlgebra.exists_conjOrbitMap_pushforward`) gives the integral over each image; the
transport `ψ_j` carries the Haar measure of density `c` on `H_{γ₀}` to the one on `H_j`
(`map_conjCentralizerEquiv_eq`) and preserves the Weyl Jacobian (`abs_weylDenominator_conj`);
summing over `j` gives the stable orbital integral (`stableOrbitalIntegral_eq_sum_conjOrbitMap`).
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.Shimura Langlands.LinearLieGroup
  Langlands.TraceFormula Langlands.QuotientIntegration
open scoped _root_.Topology ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

section Algebra

omit [Fintype ι] in
/-- Conjugation by a unit preserves commutation. -/
theorem commute_units_conj (P : Aˣ) {a b : A} (h : Commute a b) :
    Commute ((P : A) * a * ((P⁻¹ : Aˣ) : A)) ((P : A) * b * ((P⁻¹ : Aˣ) : A)) := by
  unfold Commute SemiconjBy at *
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc a b, h, mul_assoc]

omit [Fintype ι] in
/-- If the commutator `[u, X]` of a regular point `u` with `X` commutes with `u`, then `X`
commutes with `u`. -/
theorem commute_of_commute_commutator {u : G} (hu : IsRegularPoint ι n p u) {X : A}
    (h : Commute (unitaryMatrices ι n p u * X - X * unitaryMatrices ι n p u)
      (unitaryMatrices ι n p u)) :
    Commute X (unitaryMatrices ι n p u) := by
  obtain ⟨l, P, hl, -, hP⟩ := exists_frame hu
  set U := unitaryMatrices ι n p u
  set D : A := diagonalMatrices l
  have hU : U = (P : A) * D * ((P⁻¹ : Aˣ) : A) := by
    rw [← hP, mul_assoc, Units.mul_inv, mul_one]
  set Y : A := ((P⁻¹ : Aˣ) : A) * X * (P : A)
  have hX : X = (P : A) * Y * ((P⁻¹ : Aˣ) : A) := by
    simp only [Y, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  have hC : U * X - X * U = (P : A) * (D * Y - Y * D) * ((P⁻¹ : Aˣ) : A) := by
    rw [hU, hX]
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]
  have hcomm : Commute (D * Y - Y * D) D := by
    have h1 := commute_units_conj P⁻¹ h
    rw [hC, hU] at h1
    simpa only [inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using h1
  have hoff : ∀ i a b, a ≠ b → Y i a b = 0 := by
    intro i a b hab
    have h2 : Commute ((D * Y - Y * D) i) (Matrix.diagonal (l i)) := by
      have := congrFun hcomm.eq i
      exact this
    have h3 := congrFun (congrFun (eq_diagonal_of_commute_diagonal (hl i) h2) a) b
    simp only [Matrix.diagonal_apply_ne _ hab] at h3
    have h4 : (D * Y - Y * D) i a b = (l i a - l i b) * Y i a b := by
      simp only [D, Pi.sub_apply, Pi.mul_apply, diagonalMatrices, Matrix.sub_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [h4] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ((hl i).ne hab))
  have hYD : Commute Y D := by
    unfold Commute SemiconjBy
    funext i
    ext a b
    simp only [D, Pi.mul_apply, diagonalMatrices, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : a = b
    · subst hab
      ring
    · rw [hoff i a b hab, zero_mul, mul_zero]
  rw [hX, hU]
  exact commute_units_conj P hYD

end Algebra

section Jacobian

/-- **The Weyl Jacobian does not vanish at regular points.** For regular points `γ` and `u` with
`u` in the centralizer of `γ`, the determinant of `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_γ` is nonzero. -/
theorem weylDenominator_ne_zero_of_isRegularPoint {γ u : G} (hγ : IsRegularPoint ι n p γ)
    (hu : IsRegularPoint ι n p u) (hmem : u ∈ pointCentralizer ι n p γ) :
    (isExpLieAlgebra_unitaryLie ι n p).weylDenominator
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)) u ≠ 0 := by
  unfold IsExpLieAlgebra.weylDenominator
  rw [transverseDet_eq _ _ (le_comap_transverse hmem)]
  intro h0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
  apply h0
  rw [LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H X =>
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  rw [mem_unitaryCentralizerLie_iff] at hx ⊢
  have huγ := mem_pointCentralizer_iff_commute.1 hmem
  have hval : (((LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap :
      unitaryLie ι n p →ₗ[ℝ] unitaryLie ι n p) X : unitaryLie ι n p) : A) =
        (X : A) - (((u : Aˣ)⁻¹ : Aˣ) : A) * X * unitaryMatrices ι n p u := by
    rfl
  rw [hval] at hx
  -- `X - u⁻¹ X u` commutes with `γ`, hence with `u`
  have h1 : Commute ((X : A) - (((u : Aˣ)⁻¹ : Aˣ) : A) * X * unitaryMatrices ι n p u)
      (unitaryMatrices ι n p u) := commute_of_isRegularPoint hγ hx huγ
  have h2 : Commute (unitaryMatrices ι n p u * X - X * unitaryMatrices ι n p u)
      (unitaryMatrices ι n p u) := by
    have h3 : unitaryMatrices ι n p u * X - X * unitaryMatrices ι n p u =
        unitaryMatrices ι n p u *
          ((X : A) - (((u : Aˣ)⁻¹ : Aˣ) : A) * X * unitaryMatrices ι n p u) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      change _ = ((u : Aˣ) : A) * X - ((u : Aˣ) : A) * (((u : Aˣ)⁻¹ : Aˣ) : A) * X * _
      rw [Units.mul_inv, one_mul]
      rfl
    rw [h3]
    exact (Commute.refl _).mul_left h1
  have h4 := commute_of_commute_commutator hu h2
  exact commute_of_isRegularPoint hu h4 huγ.symm

/-- The centralizer of a regular point is a commutative closed subgroup with Lie algebra
`unitaryCentralizerLie`. -/
theorem isAbelianLieSubgroup_pointCentralizer {γ : G} (hγ : IsRegularPoint ι n p γ) :
    (isExpLieAlgebra_unitaryLie ι n p).IsAbelianLieSubgroup (pointCentralizer ι n p γ)
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)) where
  expG_mem _ hY := expG_mem_pointCentralizer hY
  exists_nhds _ hε := exists_nhds_pointCentralizer γ hε
  mul_comm := pointCentralizer_mul_comm hγ
  commute := unitaryCentralizerLie_commute hγ
  adjoint_eq := adjoint_eq_of_mem_pointCentralizer hγ

end Jacobian

section Orbits

omit [Fintype ι] in
/-- Membership in `centralizerLie`: a skew-adjoint element commuting with `δ`. -/
theorem mem_centralizerLie_iff' {δ X : A} :
    X ∈ centralizerLie ι n p δ ↔ X ∈ unitaryLie ι n p ∧ Commute X δ := by
  rw [centralizerLie, Submodule.mem_inf]
  refine and_congr Iff.rfl ?_
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact eq_comm

omit [Fintype ι] in
/-- A point lies in its own centralizer. -/
theorem self_mem_pointCentralizer (δ : G) : δ ∈ pointCentralizer ι n p δ :=
  mem_pointCentralizer_iff_commute.2 (Commute.refl _)

/-- **Orbital integrals through a common centralizer.** Let `δ` be regular and let its
centralizer coincide with that of `γ`, carrying a Haar measure of trace density `c` and a
compatible quotient measure `ν`. Then the orbital integral of `f` at `δ` for any orbit measures of
density `c` is `∫ f(x⁻¹ δ x) dν(x)`, with `δ` viewed as the element `w` of the centralizer of `γ`.
-/
theorem orbitalIntegral_eq_integral_conjOrbitMap {μG : Measure G} {δ : G}
    (hδ : IsRegularPoint ι n p δ) {c : ℝ} (hc : 0 < c) (M : OrbitMeasures ι n p μG δ c)
    {γ : G} (hK : pointCentralizer ι n p δ = pointCentralizer ι n p γ)
    (hKc : ∀ a ∈ pointCentralizer ι n p γ, ∀ b ∈ pointCentralizer ι n p γ, a * b = b * a)
    (μK : Measure (pointCentralizer ι n p γ)) [IsHaarMeasure μK] [IsMulRightInvariant μK]
    (hμK : HasTraceDensity ι n μK (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) c)
    (νK : Measure (LeftQuotient (pointCentralizer ι n p γ)))
    (hνK : IsCompatible (pointCentralizer ι n p γ) μG μK νK) (w : pointCentralizer ι n p γ)
    (hw : (w : G) = δ) (f : G → ℂ) :
    orbitalIntegral δ M.quotient f =
      ∫ q, f (conjOrbitMap (pointCentralizer ι n p γ) hKc (q, w)) ∂νK := by
  have key : ∀ (K : Subgroup G) (hK : pointCentralizer ι n p δ = K)
      (hKc : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a)
      [m1 : MeasurableSpace K] [BorelSpace K] [m2 : MeasurableSpace (LeftQuotient K)]
      [BorelSpace (LeftQuotient K)] (μK : Measure K) [IsHaarMeasure μK] [IsMulRightInvariant μK],
      HasTraceDensity ι n μK (fun h => unitaryMatrices ι n p h.1)
        (centralizerLie ι n p (unitaryMatrices ι n p δ)) c →
      ∀ νK : Measure (LeftQuotient K), IsCompatible K μG μK νK →
      orbitalIntegral δ M.quotient f =
        ∫ q, f (conjOrbitMap K hKc (q, ⟨δ, hK ▸ self_mem_pointCentralizer δ⟩)) ∂νK := by
    intro K hK hKc m1 b1 m2 b2 μK _ _ hμK νK hνK
    subst hK
    obtain rfl : m1 = borel _ := b1.measurable_eq
    obtain rfl : m2 = borel _ := b2.measurable_eq
    let M' : OrbitMeasures ι n p μG δ c :=
      { centralizer := μK, density := hμK, quotient := νK, compatible := hνK }
    rw [M.quotient_eq_of_isRegularPoint hδ hc M']
    unfold orbitalIntegral twistedOrbitalIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn
    rfl
  subst hw
  exact key _ hK hKc μK hμK νK hνK

/-- **Transport of the centralizer Haar measure.** For regular `γ` and `δ = a γ a⁻¹`, conjugation
by `a` carries the Haar measure of trace density `c` on the centralizer of `γ` to the one on the
centralizer of `δ`. -/
theorem map_conjCentralizerEquiv_eq {γ δ : G} (hγ : IsRegularPoint ι n p γ)
    (hδr : IsRegularPoint ι n p δ) (a : Aˣ) (hδ : (δ : Aˣ) = a * γ * a⁻¹) {c : ℝ} (hc : 0 < c)
    (μ : Measure (pointCentralizer ι n p γ)) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι n μ (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p γ)) c)
    (μ' : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μ']
    (hμ' : HasTraceDensity ι n μ' (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) c) :
    μ.map (conjCentralizerEquiv hγ hδr a hδ) = μ' := by
  have : SecondCountableTopology (pointCentralizer ι n p δ) := by
    let : SecondCountableTopology A :=
      inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
    let : SecondCountableTopology Aᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
    let : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
    let : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology _
    exact TopologicalSpace.Subtype.secondCountableTopology _
  have : IsHaarMeasure (μ.map (conjCentralizerEquiv hγ hδr a hδ)) :=
    (conjCentralizerEquiv hγ hδr a hδ).isHaarMeasure_map μ
  have hδG : a * (γ : Aˣ) * a⁻¹ ∈ G := hδ ▸ δ.2
  refine eq_of_unitaryHasTraceDensity _ _ hc
    (centralizerLie_trace_nondegenerate_of_isRegularPoint hδr) ?_ hμ'
  refine HasTraceDensity.map_of_algEquiv hμ (conjCentralizerEquiv hγ hδr a hδ).toHomeomorph
    (Langlands.Shimura.KottwitzReal.unitsConjAlgEquiv a⁻¹) ?_ ?_ ?_
  · ext Y
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply,
      Langlands.Shimura.KottwitzReal.unitsConjAlgEquiv_apply, inv_inv]
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [mem_centralizerLie_iff'] at hX ⊢
      refine ⟨conj_mem_unitaryLie_of_commute hγ hδG hX.1 hX.2, ?_⟩
      have h1 := commute_units_conj a hX.2
      rwa [show (a : A) * unitaryMatrices ι n p γ * ((a⁻¹ : Aˣ) : A) =
        unitaryMatrices ι n p δ by
          simp only [unitaryMatrices, hδ, Units.val_mul]] at h1
    · intro hY
      rw [mem_centralizerLie_iff'] at hY
      have hγ' : (γ : Aˣ) = a⁻¹ * δ * a⁻¹⁻¹ := by rw [hδ]; group
      have hγG : a⁻¹ * (δ : Aˣ) * a⁻¹⁻¹ ∈ G := hγ' ▸ γ.2
      refine ⟨((a⁻¹ : Aˣ) : A) * Y * ((a⁻¹⁻¹ : Aˣ) : A), ?_, ?_⟩
      · rw [mem_centralizerLie_iff']
        refine ⟨conj_mem_unitaryLie_of_commute hδr hγG hY.1 hY.2, ?_⟩
        have h1 := commute_units_conj a⁻¹ hY.2
        rwa [show ((a⁻¹ : Aˣ) : A) * unitaryMatrices ι n p δ * ((a⁻¹⁻¹ : Aˣ) : A) =
          unitaryMatrices ι n p γ by
            simp only [unitaryMatrices, hγ', Units.val_mul]] at h1
      · simp only [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
        rw [mul_assoc, Units.mul_inv, mul_one]
  · intro x
    simp only [Langlands.Shimura.KottwitzReal.unitsConjAlgEquiv_apply, inv_inv, unitaryMatrices]
    change (((conjCentralizerEquiv hγ hδr a hδ x : G) : Aˣ) : A) = _
    rw [conjCentralizerEquiv_apply, Units.val_mul, Units.val_mul]
  · intro X Y
    simpa only [Langlands.Shimura.KottwitzReal.unitsConjAlgEquiv_apply, inv_inv] using
      productMatrixTraceForm_units_conj a X Y

/-- **Stable orbital integrals along a stable family of centralizers.** Let `γ` be regular, with
representatives `δ_j = y_j γ y_j⁻¹` of the conjugacy classes in its stable class and orbit measures
`(μ_j, ν_j)` of density `c`. For a regular `u` in the centralizer of `γ`, the stable orbital
integral of `f` at `u` (for any stable class measures of density `c`) is
`∑_j ∫ f(x⁻¹ (y_j u y_j⁻¹) x) dν_j(x)`. -/
theorem stableOrbitalIntegral_eq_sum_conjOrbitMap {μG : Measure G} [IsMulLeftInvariant μG]
    {γ : G} (hγ : IsRegularPoint ι n p γ) {c : ℝ} (hc : 0 < c)
    (S₀ : StableClassMeasures ι n p μG γ c) (y : Fin S₀.size → Aˣ)
    (hy : ∀ j, ((S₀.representatives j : G) : Aˣ) = y j * γ * (y j)⁻¹)
    (u : pointCentralizer ι n p γ) (hu : IsRegularPoint ι n p u)
    (S : StableClassMeasures ι n p μG u c) (f : G → ℂ) :
    S.stableOrbitalIntegral f = ∑ j, ∫ q, f (conjOrbitMap
      (pointCentralizer ι n p (S₀.representatives j))
      (pointCentralizer_mul_comm ((S₀.stablyConjugate j).isRegularPoint hγ))
      (q, conjCentralizerEquiv hγ ((S₀.stablyConjugate j).isRegularPoint hγ) (y j) (hy j) u))
      ∂(S₀.orbit j).quotient := by
  have hreg : ∀ j, IsRegularPoint ι n p (S₀.representatives j) := fun j =>
    (S₀.stablyConjugate j).isRegularPoint hγ
  have hψ : ∀ j, ((conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u : G) : Aˣ) =
      y j * ((u : G) : Aˣ) * (y j)⁻¹ := fun j => conjCentralizerEquiv_apply _ _ _ _ _
  have hstab : ∀ j, IsStablyConjugate ι n p u (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u) :=
    fun j => isConj_iff.2 ⟨y j, (hψ j).symm⟩
  have huγ : Commute (unitaryMatrices ι n p u) (unitaryMatrices ι n p γ) :=
    mem_pointCentralizer_iff_commute.1 u.2
  have hne : ∀ j, Nonempty (OrbitMeasures ι n p μG
      (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u) c) := by
    intro j
    obtain ⟨k, hk⟩ := S.exhaustive _ (hstab j)
    obtain ⟨M', -⟩ := (S.orbit k).exists_conj hk
    exact ⟨M'⟩
  let S' : StableClassMeasures ι n p μG u c :=
    { size := S₀.size
      representatives := fun j => conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u
      stablyConjugate := hstab
      distinct := by
        intro j k hjk h
        exact S₀.distinct hjk
          (isConj_conj_of_isConj hu huγ.symm (hψ j) (hψ k) (hy j) (hy k) h)
      exhaustive := by
        intro δ' hδ'
        obtain ⟨b, hb⟩ := isConj_iff.1 hδ'
        have hbG : b * (γ : Aˣ) * b⁻¹ ∈ G :=
          conj_mem_of_commute hu (hb.symm ▸ δ'.2) huγ.symm
        obtain ⟨j, hj⟩ := S₀.exhaustive ⟨_, hbG⟩ (isConj_iff.2 ⟨b, rfl⟩)
        exact ⟨j, isConj_conj_of_isConj hγ huγ (hy j) rfl (hψ j) hb.symm hj⟩
      orbit := fun j => (hne j).some }
  rw [S.stableOrbitalIntegral_eq_of_isRegularPoint hu hc S']
  unfold StableClassMeasures.stableOrbitalIntegral
  refine Finset.sum_congr rfl fun j _ => ?_
  have hK := pointCentralizer_eq_of_mem (hreg j) ((hstab j).isRegularPoint hu)
    (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u).2
  have hL := centralizerLie_eq_of_mem (hreg j) ((hstab j).isRegularPoint hu)
    (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u).2
  have := (S₀.orbit j).haar
  have := (S₀.orbit j).rightInvariant
  have hd : HasTraceDensity ι n (S₀.orbit j).centralizer (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p
        (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u))) c := by
    rw [hL]
    exact (S₀.orbit j).density
  exact orbitalIntegral_eq_integral_conjOrbitMap ((hstab j).isRegularPoint hu) hc (S'.orbit j) hK
    _ (S₀.orbit j).centralizer hd (S₀.orbit j).quotient (S₀.orbit j).compatible
    (conjCentralizerEquiv hγ (hreg j) (y j) (hy j) u) rfl f

end Orbits


section Slices

omit [Fintype ι] in
/-- Conjugate points of `G` are stably conjugate. -/
theorem isStablyConjugate_of_isConj {g g' : G} (h : IsConj g g') :
    IsStablyConjugate ι n p g g' :=
  (productUnitaryGroup ι n p).subtype.map_isConj h

omit [Fintype ι] in
/-- `w` is conjugate to `x⁻¹ w x`. -/
theorem isConj_conj_mul (w x : G) : IsConj w (x⁻¹ * w * x) :=
  isConj_iff.2 ⟨x⁻¹, by group⟩

omit [Fintype ι] in
/-- A point `u` of the centralizer of `γ` is stably conjugate to its image `a u a⁻¹` under
`conjCentralizerEquiv`. -/
theorem isStablyConjugate_conjCentralizerEquiv {γ δ : G} (hγ : IsRegularPoint ι n p γ)
    (hδ : IsRegularPoint ι n p δ) (a : Aˣ) (hδa : (δ : Aˣ) = a * γ * a⁻¹)
    (u : pointCentralizer ι n p γ) :
    IsStablyConjugate ι n p u (conjCentralizerEquiv hγ hδ a hδa u) :=
  isConj_iff.2 ⟨a, (conjCentralizerEquiv_apply hγ hδ a hδa u).symm⟩

/-- **Injectivity of the conjugation map on a slice.** Let `γ` be regular, `δ = a γ a⁻¹` regular,
and `U` a set of regular points of the centralizer of `γ` on which the characteristic
polynomials are injective. Then `(H x, w) ↦ x⁻¹ w x` is injective on `H \ G × (a U a⁻¹)`, where
`H` is the centralizer of `δ`. -/
theorem injOn_conjOrbitMap_slice {γ δ : G} (hγ : IsRegularPoint ι n p γ)
    (hδ : IsRegularPoint ι n p δ) (a : Aˣ) (hδa : (δ : Aˣ) = a * γ * a⁻¹)
    {U : Set (pointCentralizer ι n p γ)} (hUreg : ∀ u ∈ U, IsRegularPoint ι n p u)
    (hUinj : ∀ u ∈ U, ∀ u' ∈ U, (∀ i, (unitaryMatrices ι n p u i).charpoly =
      (unitaryMatrices ι n p u' i).charpoly) → u = u') :
    Set.InjOn (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ))
      (Set.univ ×ˢ (conjCentralizerEquiv hγ hδ a hδa '' U)) := by
  rintro ⟨q, w⟩ ⟨-, u, hu, rfl⟩ ⟨q', w'⟩ ⟨-, u', hu', rfl⟩ h
  obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective q
  obtain ⟨x', rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective q'
  simp only [conjOrbitMap_mk] at h
  have hc : IsConj (conjCentralizerEquiv hγ hδ a hδa u : G)
      (conjCentralizerEquiv hγ hδ a hδa u' : G) := by
    have h1 := isConj_conj_mul (conjCentralizerEquiv hγ hδ a hδa u : G) x
    have h2 := isConj_conj_mul (conjCentralizerEquiv hγ hδ a hδa u' : G) x'
    rw [h] at h1
    exact h1.trans h2.symm
  have huu : u = u' := hUinj u hu u' hu' fun i =>
    ((isStablyConjugate_conjCentralizerEquiv hγ hδ a hδa u).charpoly_eq p i).trans
      (((isStablyConjugate_of_isConj hc).charpoly_eq p i).trans
        ((isStablyConjugate_conjCentralizerEquiv hγ hδ a hδa u').charpoly_eq p i).symm)
  subst huu
  have hwreg : IsRegularPoint ι n p (conjCentralizerEquiv hγ hδ a hδa u) :=
    (isStablyConjugate_conjCentralizerEquiv hγ hδ a hδa u).isRegularPoint (hUreg u hu)
  have hK := pointCentralizer_eq_of_mem hδ hwreg (conjCentralizerEquiv hγ hδ a hδa u).2
  refine Prod.ext ?_ rfl
  change leftQuotientMap _ x = leftQuotientMap _ x'
  rw [leftQuotientMap_eq_iff, ← hK, mem_pointCentralizer_iff_commute]
  set w : G := (conjCentralizerEquiv hγ hδ a hδa u).1
  have e : x' * x⁻¹ * w = w * (x' * x⁻¹) := by
    calc x' * x⁻¹ * w = x' * (x⁻¹ * w * x) * x⁻¹ := by group
      _ = x' * (x'⁻¹ * w * x') * x⁻¹ := by rw [h]
      _ = w * (x' * x⁻¹) := by group
  exact congrArg (fun g : G => ((g : Aˣ) : A)) e

/-- **Disjointness of the slices of non-conjugate representatives.** -/
theorem disjoint_conjOrbitMap_slice {γ δ δ' : G} (hγ : IsRegularPoint ι n p γ)
    (hδ : IsRegularPoint ι n p δ) (hδ' : IsRegularPoint ι n p δ') (a a' : Aˣ)
    (hδa : (δ : Aˣ) = a * γ * a⁻¹) (hδa' : (δ' : Aˣ) = a' * γ * a'⁻¹)
    {U : Set (pointCentralizer ι n p γ)} (hUreg : ∀ u ∈ U, IsRegularPoint ι n p u)
    (hUinj : ∀ u ∈ U, ∀ u' ∈ U, (∀ i, (unitaryMatrices ι n p u i).charpoly =
      (unitaryMatrices ι n p u' i).charpoly) → u = u') (hne : ¬ IsConj δ δ') :
    Disjoint
      (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) ''
        (Set.univ ×ˢ (conjCentralizerEquiv hγ hδ a hδa '' U)))
      (conjOrbitMap (pointCentralizer ι n p δ') (pointCentralizer_mul_comm hδ') ''
        (Set.univ ×ˢ (conjCentralizerEquiv hγ hδ' a' hδa' '' U))) := by
  rw [Set.disjoint_left]
  rintro g ⟨⟨q, w⟩, ⟨-, u, hu, rfl⟩, rfl⟩ ⟨⟨q', w'⟩, ⟨-, u', hu', rfl⟩, h⟩
  obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective q
  obtain ⟨x', rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective q'
  simp only [conjOrbitMap_mk] at h
  have hc : IsConj (conjCentralizerEquiv hγ hδ a hδa u : G)
      (conjCentralizerEquiv hγ hδ' a' hδa' u' : G) := by
    have h1 := isConj_conj_mul (conjCentralizerEquiv hγ hδ a hδa u : G) x
    have h2 := isConj_conj_mul (conjCentralizerEquiv hγ hδ' a' hδa' u' : G) x'
    rw [h] at h2
    exact h1.trans h2.symm
  have hcp : ∀ i, (unitaryMatrices ι n p u i).charpoly = (unitaryMatrices ι n p u' i).charpoly :=
    fun i => ((isStablyConjugate_conjCentralizerEquiv hγ hδ a hδa u).charpoly_eq p i).trans
      (((isStablyConjugate_of_isConj hc).charpoly_eq p i).trans
        ((isStablyConjugate_conjCentralizerEquiv hγ hδ' a' hδa' u').charpoly_eq p i).symm)
  have huu : u = u' := hUinj u hu u' hu' hcp
  subst huu
  exact hne (isConj_conj_of_isConj (hUreg u hu) (mem_pointCentralizer_iff_commute.1 u.2).symm
    (conjCentralizerEquiv_apply hγ hδ a hδa u) (conjCentralizerEquiv_apply hγ hδ' a' hδa' u)
    hδa hδa' hc)

/-- **Covering by the slices.** If `g` is stably conjugate to a point `v` of `U`, then `g` lies in
the image of the slice of one of the representatives of the stable class of `γ`. -/
theorem exists_mem_conjOrbitMap_slice {μG : Measure G} {γ : G} (hγ : IsRegularPoint ι n p γ)
    {c : ℝ} (S₀ : StableClassMeasures ι n p μG γ c) (y : Fin S₀.size → Aˣ)
    (hy : ∀ j, ((S₀.representatives j : G) : Aˣ) = y j * γ * (y j)⁻¹)
    {U : Set (pointCentralizer ι n p γ)} (hUreg : ∀ u ∈ U, IsRegularPoint ι n p u)
    {g : G} {v : pointCentralizer ι n p γ} (hv : v ∈ U) (hvg : IsStablyConjugate ι n p v g) :
    ∃ j, g ∈ conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
      (pointCentralizer_mul_comm ((S₀.stablyConjugate j).isRegularPoint hγ)) ''
        (Set.univ ×ˢ (conjCentralizerEquiv hγ ((S₀.stablyConjugate j).isRegularPoint hγ) (y j)
          (hy j) '' U)) := by
  obtain ⟨b, hb⟩ := isConj_iff.1 hvg
  have hvγ : Commute (unitaryMatrices ι n p v) (unitaryMatrices ι n p γ) :=
    mem_pointCentralizer_iff_commute.1 v.2
  have hbG : b * (γ : Aˣ) * b⁻¹ ∈ G := conj_mem_of_commute (hUreg v hv) (hb.symm ▸ g.2) hvγ.symm
  obtain ⟨j, hj⟩ := S₀.exhaustive ⟨_, hbG⟩ (isConj_iff.2 ⟨b, rfl⟩)
  have hc : IsConj (conjCentralizerEquiv hγ ((S₀.stablyConjugate j).isRegularPoint hγ) (y j)
      (hy j) v : G) g :=
    isConj_conj_of_isConj hγ hvγ (hy j) rfl (conjCentralizerEquiv_apply _ _ _ _ _) hb.symm hj
  obtain ⟨z, hz⟩ := isConj_iff.1 hc
  refine ⟨j, (leftQuotientMap _ z⁻¹, conjCentralizerEquiv hγ
    ((S₀.stablyConjugate j).isRegularPoint hγ) (y j) (hy j) v), ⟨trivial, v, hv, rfl⟩, ?_⟩
  rw [conjOrbitMap_mk, inv_inv]
  exact hz

end Slices

section Measurability

/-- In a second-countable space whose open sets are measurable, the image of an open set under a
map that is a measurable embedding near each of its points is measurable. -/
theorem measurableSet_image_of_locally {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) {S : Set X} (hS : IsOpen S)
    (hlocal : ∀ x ∈ S, ∃ s : Set X, x ∈ s ∧ IsOpen s ∧ MeasurableEmbedding (fun z : s => f z)) :
    MeasurableSet (f '' S) := by
  choose! s hxs hso hemb using hlocal
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : S => s x ∩ S)
    fun x => (hso x x.2).inter hS
  have hcov : S = ⋃ x ∈ T, (s x ∩ S) := by
    rw [hT]
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hz => ⟨⟨z, hz⟩, hxs z hz, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
  rw [hcov, Set.image_iUnion₂]
  refine MeasurableSet.biUnion hTc fun x _ => ?_
  have hm : MeasurableSet ((Subtype.val : s x → X) ⁻¹' S) :=
    measurable_subtype_coe hS.measurableSet
  convert (hemb x x.2).measurableSet_image.2 hm using 1
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨⟨z, hz1⟩, hz2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z.2, hz⟩, rfl⟩

end Measurability

section Pushforward

/-- **The Weyl pushforward on a slice.** Let `δ` be regular with centralizer `H`, Haar measure
`μH` and compatible quotient measure `ν`, and let `V ⊆ H` be an open set of regular points on
which `(H x, w) ↦ x⁻¹ w x` is injective on `H \ G × V`. This map carries
`ν × |det(1 - Ad(w⁻¹))|_{𝔤/𝔤_δ} μH` restricted to `H \ G × V` to `μG` restricted to the image. -/
theorem map_restrict_conjOrbitMap_slice (μG : Measure G) [IsHaarMeasure μG] {δ : G}
    (hδ : IsRegularPoint ι n p δ)
    (μH : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (pointCentralizer ι n p δ)))
    (hν : IsCompatible (pointCentralizer ι n p δ) μG μH ν)
    {V : Set (pointCentralizer ι n p δ)} (hV : IsOpen V)
    (hVreg : ∀ v ∈ V, IsRegularPoint ι n p v)
    (hinj : Set.InjOn (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ))
      (Set.univ ×ˢ V)) :
    ((ν.prod (μH.withDensity fun u => ENNReal.ofReal
        |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
          (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) u|)).restrict
        (Set.univ ×ˢ V)).map
      (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ)) =
    μG.restrict (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) ''
      (Set.univ ×ˢ V)) := by
  have hH := isAbelianLieSubgroup_pointCentralizer hδ
  have : IsMulRightInvariant μG := isMulRightInvariant_of_isHaarMeasure ι n p μG
  have : SecondCountableTopology (LeftQuotient (pointCentralizer ι n p δ)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : SecondCountableTopology (pointCentralizer ι n p δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SFinite μH := inferInstance
  have hΦm : Measurable (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ)) :=
    (continuous_conjOrbitMap _ _).measurable
  have hS : IsOpen (Set.univ ×ˢ V : Set (LeftQuotient (pointCentralizer ι n p δ) ×
      pointCentralizer ι n p δ)) := isOpen_univ.prod hV
  obtain ⟨q, hq1, hq2⟩ :=
    exists_projection_onto (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ))
  have hqq : ∀ z, q (q z) = q z := fun z => hq2 _ (hq1 z)
  refine (Langlands.Analysis.map_restrict_eq_smul_of_locally
    (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ)) hΦm _ μG hS ?_
    (d := 1) one_pos ?_).trans ?_
  · rintro ⟨x, u₀⟩ ⟨-, hu₀⟩
    obtain ⟨g₀, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective x
    exact (isExpLieAlgebra_unitaryLie ι n p).exists_conjOrbitMap_pushforward μG μH ν
      (isClosed_pointCentralizer ι n p δ) hν (Module.finBasis ℝ (unitaryLie ι n p)) hqq hq1 hq2
      hH g₀ u₀ (weylDenominator_ne_zero_of_isRegularPoint hδ (hVreg u₀ hu₀) u₀.2)
  · rintro y ⟨z, hz, rfl⟩
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨z, hz, rfl⟩⟩⟩
    exact hinj a.2.1 b.2.1 (a.2.2.trans b.2.2.symm)
  · rw [Nat.cast_one, one_smul]

/-- **Measurability of the image of a slice.** For `δ` regular and `V` an open set of regular
points of its centralizer `H`, the image of `H \ G × V` under `(H x, w) ↦ x⁻¹ w x` is
measurable. -/
theorem measurableSet_image_conjOrbitMap_slice (μG : Measure G) [IsHaarMeasure μG] {δ : G}
    (hδ : IsRegularPoint ι n p δ)
    (μH : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (pointCentralizer ι n p δ)))
    (hν : IsCompatible (pointCentralizer ι n p δ) μG μH ν)
    {V : Set (pointCentralizer ι n p δ)} (hV : IsOpen V)
    (hVreg : ∀ v ∈ V, IsRegularPoint ι n p v) :
    MeasurableSet (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) ''
      (Set.univ ×ˢ V)) := by
  have hH := isAbelianLieSubgroup_pointCentralizer hδ
  have : IsMulRightInvariant μG := isMulRightInvariant_of_isHaarMeasure ι n p μG
  have : SecondCountableTopology (LeftQuotient (pointCentralizer ι n p δ)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : SecondCountableTopology (pointCentralizer ι n p δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨q, hq1, hq2⟩ :=
    exists_projection_onto (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ))
  have hqq : ∀ z, q (q z) = q z := fun z => hq2 _ (hq1 z)
  refine measurableSet_image_of_locally _ (isOpen_univ.prod hV) ?_
  rintro ⟨x, u₀⟩ ⟨-, hu₀⟩
  obtain ⟨g₀, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective x
  obtain ⟨s, hs, hso, hemb, -⟩ :=
    (isExpLieAlgebra_unitaryLie ι n p).exists_conjOrbitMap_pushforward μG μH ν
      (isClosed_pointCentralizer ι n p δ) hν (Module.finBasis ℝ (unitaryLie ι n p)) hqq hq1 hq2
      hH g₀ u₀ (weylDenominator_ne_zero_of_isRegularPoint hδ (hVreg u₀ hu₀) u₀.2)
  exact ⟨s, hs, hso, hemb⟩

/-- **The Weyl integration formula on a slice.** In the setting of
`map_restrict_conjOrbitMap_slice`, for `F` integrable on `G`, the function
`w ↦ |det(1 - Ad(w⁻¹))|_{𝔤/𝔤_δ} ∫ F(x⁻¹ w x) dν(x)` is integrable on `V` and its integral is the
integral of `F` over the image of `H \ G × V`. -/
theorem integral_image_conjOrbitMap_slice (μG : Measure G) [IsHaarMeasure μG] {δ : G}
    (hδ : IsRegularPoint ι n p δ)
    (μH : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (pointCentralizer ι n p δ)))
    (hν : IsCompatible (pointCentralizer ι n p δ) μG μH ν)
    {V : Set (pointCentralizer ι n p δ)} (hV : IsOpen V)
    (hVreg : ∀ v ∈ V, IsRegularPoint ι n p v)
    (hinj : Set.InjOn (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ))
      (Set.univ ×ˢ V)) {F : G → ℂ} (hF : Integrable F μG) :
    IntegrableOn (fun w : pointCentralizer ι n p δ =>
        ((|(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) w| : ℝ) : ℂ) *
        ∫ q, F (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) (q, w)) ∂ν)
      V μH ∧
    ∫ g in conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) ''
        (Set.univ ×ˢ V), F g ∂μG =
      ∫ w in V, ((|(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) w| : ℝ) : ℂ) *
        ∫ q, F (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) (q, w)) ∂ν
      ∂μH := by
  have hmap := map_restrict_conjOrbitMap_slice μG hδ μH ν hν hV hVreg hinj
  have hH := isAbelianLieSubgroup_pointCentralizer hδ
  have hDc : Continuous fun u : pointCentralizer ι n p δ =>
      |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) u| :=
    ((isExpLieAlgebra_unitaryLie ι n p).continuous_weylDenominator hH).abs
  set Φ := conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) with hΦ
  set D : pointCentralizer ι n p δ → ℝ := fun u =>
    |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) u| with hD
  have hDm : Measurable fun u => (D u).toNNReal := hDc.measurable.real_toNNReal
  have : SecondCountableTopology (LeftQuotient (pointCentralizer ι n p δ)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : SecondCountableTopology (pointCentralizer ι n p δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace (LeftQuotient (pointCentralizer ι n p δ)) := by
    refine isSigmaCompact_univ_iff.1 ?_
    rw [← (leftQuotient_isOpenQuotientMap _).surjective.range_eq, ← Set.image_univ]
    exact isSigmaCompact_univ.image (leftQuotient_isOpenQuotientMap _).continuous
  have : ν.Regular := hν.regular
  have : SigmaFinite ν := inferInstance
  have hVm : MeasurableSet V := hV.measurableSet
  have hprod : (ν.prod (μH.withDensity fun u => ENNReal.ofReal (D u))).restrict (Set.univ ×ˢ V) =
      ν.prod ((μH.restrict V).withDensity fun u => ((D u).toNNReal : ℝ≥0∞)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, restrict_withDensity hVm]
    rfl
  rw [hprod] at hmap
  have hF' : Integrable F (μG.restrict (Φ '' (Set.univ ×ˢ V))) := hF.restrict
  rw [← hmap] at hF'
  have hΦm : AEMeasurable Φ
      (ν.prod ((μH.restrict V).withDensity fun u => ((D u).toNNReal : ℝ≥0∞))) :=
    (continuous_conjOrbitMap _ _).aemeasurable
  have hFΦ := (integrable_map_measure hF'.aestronglyMeasurable hΦm).1 hF'
  have hint := hFΦ.integral_prod_right
  rw [integrable_withDensity_iff_integrable_smul hDm] at hint
  have hpt : ∀ w, (D w).toNNReal • ∫ q, (F ∘ Φ) (q, w) ∂ν =
      ((D w : ℝ) : ℂ) * ∫ q, F (Φ (q, w)) ∂ν := by
    intro w
    rw [NNReal.smul_def, Real.coe_toNNReal _ (abs_nonneg _), Complex.real_smul]
    rfl
  refine ⟨hint.congr (ae_of_all _ hpt), ?_⟩
  rw [← hmap, integral_map hΦm hF'.aestronglyMeasurable,
    integral_prod_symm (fun z => F (Φ z)) hFΦ, integral_withDensity_eq_integral_smul hDm]
  exact integral_congr_ae (ae_of_all _ hpt)

end Pushforward

section Assembly

/-- For `u` in the centralizer of `γ`, `unitaryWeylJacobian γ u` is the absolute value of the
transverse determinant `weylDenominator`. -/
theorem unitaryWeylJacobian_eq_abs_weylDenominator {γ u : G}
    (hu : u ∈ pointCentralizer ι n p γ) :
    unitaryWeylJacobian ι n p γ u = |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)) u| := by
  unfold unitaryWeylJacobian IsExpLieAlgebra.weylDenominator
  rw [transverseDet_eq _ _ (le_comap_transverse hu)]
  split_ifs with hT
  · rfl
  · exact absurd (le_comap_transverse hu) hT

omit [Fintype ι] in
/-- Stably conjugate points have the same characteristic polynomial coefficients. -/
theorem charpolyCoeffs_eq_of_isStablyConjugate {g g' : G} (h : IsStablyConjugate ι n p g g') :
    charpolyCoeffs ι n p g = charpolyCoeffs ι n p g' := by
  funext i k
  simp only [charpolyCoeffs, h.charpoly_eq p i]

omit [Fintype ι] in
/-- The characteristic polynomial coefficients depend continuously on the point. -/
theorem continuous_charpolyCoeffs : Continuous (charpolyCoeffs ι n p) := by
  have hm : Continuous fun g : G => unitaryMatrices ι n p g :=
    Units.continuous_val.comp continuous_subtype_val
  refine continuous_pi fun i => continuous_pi fun k => ?_
  exact (Langlands.BaseChange.continuous_matrix_charpoly_coeff (k : ℕ)).comp
    ((continuous_apply i).comp hm)

/-- Test functions are continuous. -/
theorem IsTestFunction.continuous {f : G → ℂ} (hf : IsTestFunction ι n p f) : Continuous f := by
  obtain ⟨F, hF, hfF⟩ := hf.2
  have hm : Continuous fun g : G => unitaryMatrices ι n p g :=
    Units.continuous_val.comp continuous_subtype_val
  rw [show f = fun g => F fun i a b => unitaryMatrices ι n p g i a b from funext hfF]
  refine hF.continuous.comp (continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => ?_)
  exact ((continuous_apply i).comp hm).matrix_elem a b

/-- A point of the image of `(q, w)` under the conjugation map is conjugate to `w`. -/
theorem isConj_conjOrbitMap {δ : G} (hδ : IsRegularPoint ι n p δ)
    (q : LeftQuotient (pointCentralizer ι n p δ)) (w : pointCentralizer ι n p δ) :
    IsConj (w : G)
      (conjOrbitMap (pointCentralizer ι n p δ) (pointCentralizer_mul_comm hδ) (q, w)) := by
  obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective q
  rw [conjOrbitMap_mk]
  exact isConj_conj_mul _ x

open Classical in
/-- **The stable Weyl integration formula near a regular point, with the slice properties.**
The neighbourhoods `N` and `U` of `UnitaryStableWeylIntegrationStatement` can be chosen so that,
in addition, points of `U` with the same characteristic polynomials are equal, every element
of `G` whose characteristic polynomials lie in `N` is stably conjugate to a point of `U`, and the
integrand on the right-hand side is integrable on `U`. -/
theorem unitaryStableWeylIntegration_slice (μG : Measure G) [IsHaarMeasure μG] {c : ℝ}
    (hc : 0 < c) {γ₀ : G} (hγ₀ : IsRegularPoint ι n p γ₀) (M₀ : OrbitMeasures ι n p μG γ₀ c) :
    ∃ N ∈ 𝓝 (charpolyCoeffs ι n p γ₀), ∃ U : Set (pointCentralizer ι n p γ₀),
      IsOpen U ∧ (∃ u ∈ U, (u : G) = γ₀) ∧ (∀ u ∈ U, IsRegularPoint ι n p u) ∧
      (∀ u ∈ U, ∀ u' ∈ U, (∀ i, (unitaryMatrices ι n p u i).charpoly =
        (unitaryMatrices ι n p u' i).charpoly) → u = u') ∧
      (∀ g : G, charpolyCoeffs ι n p g ∈ N → ∃ v ∈ U, IsStablyConjugate ι n p v g) ∧
      ∀ φ : (ι → Fin n → ℂ) → ℂ, Continuous φ → (∀ z ∉ N, φ z = 0) →
      ∀ f, IsTestFunction ι n p f →
      ∀ S : ∀ u : pointCentralizer ι n p γ₀, u ∈ U → StableClassMeasures ι n p μG u c,
        IntegrableOn (fun u => if hu : u ∈ U then φ (charpolyCoeffs ι n p u) *
            (unitaryWeylJacobian ι n p γ₀ u : ℂ) * (S u hu).stableOrbitalIntegral f else 0)
            U M₀.centralizer ∧
        ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG =
          ∫ u in U, (if hu : u ∈ U then φ (charpolyCoeffs ι n p u) *
            (unitaryWeylJacobian ι n p γ₀ u : ℂ) * (S u hu).stableOrbitalIntegral f else 0)
            ∂M₀.centralizer := by
  obtain ⟨U, hUo, ⟨u₀, hu₀U, hu₀⟩, hUreg, hUinj, N, hN, hNcov⟩ := exists_regularSlice hγ₀
  refine ⟨N, hN, U, hUo, ⟨u₀, hu₀U, hu₀⟩, hUreg, hUinj, hNcov, ?_⟩
  intro φ hφ hφN f hf S
  have := M₀.haar
  let S₀ : StableClassMeasures ι n p μG γ₀ c := hu₀ ▸ S u₀ hu₀U
  have hconj : ∀ j, ∃ a : Aˣ, ((S₀.representatives j : G) : Aˣ) = a * γ₀ * a⁻¹ := fun j => by
    obtain ⟨a, ha⟩ := isConj_iff.1 (S₀.stablyConjugate j)
    exact ⟨a, ha.symm⟩
  choose y hy using hconj
  have hreg : ∀ j, IsRegularPoint ι n p (S₀.representatives j) := fun j =>
    (S₀.stablyConjugate j).isRegularPoint hγ₀
  let T : Fin S₀.size → Set G := fun j =>
    conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
      (pointCentralizer_mul_comm (hreg j)) ''
        (Set.univ ×ˢ (conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) '' U))
  -- the integrand
  have hFc : Continuous fun g => f g * φ (charpolyCoeffs ι n p g) :=
    hf.continuous.mul (hφ.comp continuous_charpolyCoeffs)
  have hFi : Integrable (fun g => f g * φ (charpolyCoeffs ι n p g)) μG :=
    hFc.integrable_of_hasCompactSupport hf.1.mul_right
  -- it vanishes off the union of the slices
  have hsupp : ∀ g, g ∉ ⋃ j, T j → f g * φ (charpolyCoeffs ι n p g) = 0 := by
    intro g hg
    by_contra hne
    have hχN : charpolyCoeffs ι n p g ∈ N := by
      by_contra h
      exact hne (by rw [hφN _ h, mul_zero])
    obtain ⟨v, hv, hvg⟩ := hNcov g hχN
    obtain ⟨j, hj⟩ := exists_mem_conjOrbitMap_slice hγ₀ S₀ y hy hUreg hv hvg
    exact hg (Set.mem_iUnion.2 ⟨j, hj⟩)
  -- the slices
  have hVo : ∀ j, IsOpen (conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) '' U) := fun j =>
    (conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j)).toHomeomorph.isOpenMap U hUo
  have hVreg : ∀ j, ∀ v ∈ conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) '' U,
      IsRegularPoint ι n p v := by
    rintro j _ ⟨u, hu, rfl⟩
    exact (isStablyConjugate_conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u).isRegularPoint
      (hUreg u hu)
  have hTm : ∀ j, MeasurableSet (T j) := fun j => by
    have := (S₀.orbit j).haar
    have := (S₀.orbit j).rightInvariant
    exact measurableSet_image_conjOrbitMap_slice μG (hreg j) (S₀.orbit j).centralizer
      (S₀.orbit j).quotient (S₀.orbit j).compatible (hVo j) (hVreg j)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun j k hjk =>
    disjoint_conjOrbitMap_slice hγ₀ (hreg j) (hreg k) (y j) (y k) (hy j) (hy k) hUreg hUinj
      (S₀.distinct hjk)
  -- the integral over one slice, transported to `U`
  have hslice : ∀ j, IntegrableOn (fun u : pointCentralizer ι n p γ₀ =>
        φ (charpolyCoeffs ι n p u) * (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient)
        U M₀.centralizer ∧
      ∫ g in T j, f g * φ (charpolyCoeffs ι n p g) ∂μG =
        ∫ u in U, φ (charpolyCoeffs ι n p u) * (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient
          ∂M₀.centralizer := by
    intro j
    have := (S₀.orbit j).haar
    have := (S₀.orbit j).rightInvariant
    obtain ⟨hI, hE⟩ := integral_image_conjOrbitMap_slice μG (hreg j) (S₀.orbit j).centralizer
      (S₀.orbit j).quotient (S₀.orbit j).compatible (hVo j) (hVreg j)
      (injOn_conjOrbitMap_slice hγ₀ (hreg j) (y j) (hy j) hUreg hUinj) hFi
    have hmapμ := map_conjCentralizerEquiv_eq hγ₀ (hreg j) (y j) (hy j) hc M₀.centralizer
      M₀.density (S₀.orbit j).centralizer (S₀.orbit j).density
    let e := (conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j)).toHomeomorph.toMeasurableEquiv
    have he : ⇑e = ⇑(conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j)) := rfl
    have hpre : e ⁻¹' (e '' U) = U := Set.preimage_image_eq _ e.injective
    rw [← hmapμ, ← he] at hI hE
    rw [setIntegral_map_equiv e, hpre] at hE
    rw [integrableOn_map_equiv e, hpre] at hI
    have hpt : Set.EqOn (fun u => ((|(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p (S₀.representatives j))) (e u)| : ℝ) :
          ℂ) * ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j)) (q, e u)) *
            φ (charpolyCoeffs ι n p (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
              (pointCentralizer_mul_comm (hreg j)) (q, e u))) ∂(S₀.orbit j).quotient)
        (fun u => φ (charpolyCoeffs ι n p u) * (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient) U := by
      intro u _
      have hD := abs_weylDenominator_conj u.2 (e u).2 (y j) (hy j)
        (conjCentralizerEquiv_apply hγ₀ (hreg j) (y j) (hy j) u)
      have hχ : ∀ q, charpolyCoeffs ι n p (conjOrbitMap
          (pointCentralizer ι n p (S₀.representatives j)) (pointCentralizer_mul_comm (hreg j))
            (q, e u)) = charpolyCoeffs ι n p u := fun q =>
        ((charpolyCoeffs_eq_of_isStablyConjugate (isStablyConjugate_conjCentralizerEquiv hγ₀
          (hreg j) (y j) (hy j) u)).trans (charpolyCoeffs_eq_of_isStablyConjugate
            (isStablyConjugate_of_isConj (isConj_conjOrbitMap (hreg j) q (e u))))).symm
      simp only [hχ]
      rw [hD, unitaryWeylJacobian_eq_abs_weylDenominator u.2, integral_mul_const, he]
      ring
    exact ⟨hI.congr_fun hpt hUo.measurableSet, hE.trans (setIntegral_congr_fun hUo.measurableSet hpt)⟩
  -- the right-hand side integrand is the sum of the slice integrands on `U`
  have hsum : Set.EqOn (fun u : pointCentralizer ι n p γ₀ => ∑ j, φ (charpolyCoeffs ι n p u) *
        (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient)
      (fun u : pointCentralizer ι n p γ₀ => if hu : u ∈ U then φ (charpolyCoeffs ι n p u) *
        (unitaryWeylJacobian ι n p γ₀ u : ℂ) * (S u hu).stableOrbitalIntegral f else 0) U := by
    intro u hu
    simp only [hu, ↓reduceDIte]
    rw [stableOrbitalIntegral_eq_sum_conjOrbitMap hγ₀ hc S₀ y hy u (hUreg u hu) (S u hu) f,
      Finset.mul_sum]
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun j _ => (hslice j).1) hsum
    hUo.measurableSet, ?_⟩
  -- assembly
  calc ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG
      = ∫ g in ⋃ j, T j, f g * φ (charpolyCoeffs ι n p g) ∂μG :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ = ∑ j, ∫ g in T j, f g * φ (charpolyCoeffs ι n p g) ∂μG :=
        integral_iUnion_fintype hTm hTd fun j => hFi.integrableOn
    _ = ∑ j, ∫ u in U, φ (charpolyCoeffs ι n p u) * (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient
          ∂M₀.centralizer :=
        Finset.sum_congr rfl fun j _ => (hslice j).2
    _ = ∫ u in U, ∑ j, φ (charpolyCoeffs ι n p u) * (unitaryWeylJacobian ι n p γ₀ u : ℂ) *
          ∫ q, f (conjOrbitMap (pointCentralizer ι n p (S₀.representatives j))
            (pointCentralizer_mul_comm (hreg j))
            (q, conjCentralizerEquiv hγ₀ (hreg j) (y j) (hy j) u)) ∂(S₀.orbit j).quotient
          ∂M₀.centralizer :=
        (integral_finsetSum _ fun j _ => (hslice j).1).symm
    _ = _ := setIntegral_congr_fun hUo.measurableSet hsum

/-- **The stable Weyl integration formula near a regular point** (`UnitaryStableWeylIntegrationStatement`). -/
theorem unitaryStableWeylIntegration : UnitaryStableWeylIntegrationStatement ι n p := by
  intro μG _ c hc γ₀ hγ₀ M₀
  obtain ⟨N, hN, U, hUo, h₀, hUreg, -, -, hint⟩ := unitaryStableWeylIntegration_slice μG hc hγ₀ M₀
  exact ⟨N, hN, U, hUo, h₀, hUreg, fun φ hφ hφN f hf S => (hint φ hφ hφN f hf S).2⟩

end Assembly

end

end Langlands.RealReductive

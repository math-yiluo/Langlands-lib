import Langlands.Representation.RealReductive.ShiftedTorusFourier
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.RhoCoverCompactCharacters
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup

/-! # Shifted Fourier detection on a compact Cartan -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Elementwise ContDiff

namespace Langlands.RealReductive

open private continuous_characters_separate_of_faithful_unitary from
  Langlands.Representation.RealReductive.RhoCoverCompactCharacters

namespace RealReductiveGroup

open private cartanSubgroup_mem_maximalCompact from Langlands.Representation.RealReductive.ConnectedCompactCartan

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The compact Cartan is commutative by surjectivity of its exponential. -/
theorem compactCartan_mul_comm (ht : R.IsCompactCartan 𝔱) (x y : R.compactCartanSubgroup 𝔱) :
    x * y = y * x := by
  obtain ⟨X,hX⟩ := compactCartanExponential R 𝔱 ht x
  obtain ⟨Y,hY⟩ := compactCartanExponential R 𝔱 ht y
  apply Subtype.ext
  change (x : G) * (y : G) = (y : G) * (x : G)
  have h := R.commute_of_mem_cartan ht.1 X.2 Y.2
  rw [← hX, ← hY, ← R.exp_add_of_commute h, ← R.exp_add_of_commute h.symm, add_comm]

/-- Separation by the weights of the faithful matrix representation. -/
private theorem separate_one (ht : R.IsCompactCartan 𝔱)
    (t : R.compactCartanSubgroup 𝔱) (hnt : t ≠ 1) :
    ∃ η : PontryaginDual (R.compactCartanSubgroup 𝔱), η t ≠ 1 := by
  let T := R.compactCartanSubgroup 𝔱
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := compactCartan_mul_comm ht }
  let ι := Fin (Module.finrank ℝ 𝔸)
  let E := EuclideanSpace ℂ ι
  let i : T →* G := T.subtype
  let A : T →* Matrix ι ι ℝ := (Units.coeHom _).comp (R.matrixRealization.comp i)
  let B : T →* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix.toMonoidHom.comp A
  let equiv : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ E := Matrix.toLpLinAlgEquiv 2
  let ρ := equiv.toMonoidHom.comp B
  refine continuous_characters_separate_of_faithful_unitary ρ ?_ ?_ ?_ t hnt
  · intro x y hxy
    apply Subtype.ext
    apply R.isClosedEmbedding_matrixRealization.injective
    apply Units.ext
    have h := equiv.injective hxy
    exact Matrix.ext fun a b => Complex.ofReal_injective (congrFun (congrFun h a) b)
  · intro x
    have hA : Continuous A := Units.continuous_val.comp
      (R.isClosedEmbedding_matrixRealization.continuous.comp
        continuous_subtype_val)
    have hB : Continuous B := by
      change Continuous (fun t => (A t).map Complex.ofReal)
      refine continuous_pi fun a => ?_
      have hrow : Continuous (fun t : T => A t a) := (continuous_apply a).comp hA
      refine continuous_pi fun b => ?_
      have hentry : Continuous (fun t : T => A t a b) := (continuous_apply b).comp hrow
      exact Complex.continuous_ofReal.comp hentry
    exact ((equiv.toLinearEquiv.toLinearMap.flip x).continuous_of_finiteDimensional).comp hB
  · intro s x y
    have hs : i s ∈ R.maximalCompact :=
      cartanSubgroup_mem_maximalCompact R ht (R.compactCartanToCartan ht s)
    have hA : star (A s) * A s = 1 := by
      rw [← R.unitarySubgroup_matrixRealization] at hs
      exact Matrix.mem_unitaryGroup_iff'.mp
        ((Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup _ _).mp hs)
    have hstar : star (B s) = Complex.ofRealHom.mapMatrix (star (A s)) := by
      ext a b
      simp [B, Matrix.star_apply]
    have hB : star (B s) * B s = 1 := by
      rw [hstar]
      change Complex.ofRealHom.mapMatrix (star (A s)) * Complex.ofRealHom.mapMatrix (A s) = 1
      rw [← map_mul, hA, map_one]
    have he : (ρ s).adjoint * ρ s = 1 := by
      change (B s).toEuclideanLin.adjoint * equiv (B s) = 1
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change equiv (star (B s)) * equiv (B s) = 1
      rw [← map_mul, hB, map_one]
    calc
      ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, ((ρ s).adjoint * ρ s) y⟫_ℂ :=
        (LinearMap.adjoint_inner_right (ρ s) x (ρ s y)).symm
      _ = ⟪x, y⟫_ℂ := by rw [he, Module.End.one_apply]

/-- A nonzero root derivative product detects a regular frequency in the shifted lattice. -/
theorem exists_regular_shifted_fourier [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (τ : Measure (R.compactCartanSubgroup 𝔱)) [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {L : List (𝔱 →ₗ[ℝ] ℂ)} (hL : ∀ α, α ∈ L ↔ α ∈ Δ)
    {φ : R.compactCartanSubgroup 𝔱 → ℂ} (hφ : Continuous φ)
    {F : 𝔱 → ℂ} (hF : ContDiff ℝ ∞ F)
    (heq : ∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X →
      F X = Complex.exp (-(rho Δ X)) * φ t)
    (hne : ShiftedTorusFourier.mixed (R.corootVector 𝔱) L F 0 ≠ 0) :
    ∃ (lam : 𝔱 →ₗ[ℝ] ℂ) (χ : R.compactCartanSubgroup 𝔱 →* ℂˣ),
      R.IsRegularParameter 𝔱 lam ∧ Continuous χ ∧ R.IsCharacterDifferential 𝔱 χ (lam - rho Δ) ∧
      (∫ t, φ t * (χ t : ℂ) ∂τ) ≠ 0 := by
  let := R.compactSpace_compactCartanSubgroup ht
  let e (X : 𝔱) : R.compactCartanSubgroup 𝔱 :=
    ⟨R.exp X, (compactCartanCharacterData R 𝔱 ht).1 X⟩
  have hsep : ∀ x y : R.compactCartanSubgroup 𝔱, x ≠ y →
      ∃ χ : PontryaginDual (R.compactCartanSubgroup 𝔱), χ x ≠ χ y := by
    intro x y hxy
    obtain ⟨χ,hχ⟩ := separate_one ht (x * y⁻¹) (mt mul_inv_eq_one.mp hxy)
    exact ⟨χ, fun h => hχ (by rw [map_mul, map_inv, h, mul_inv_cancel])⟩
  have he : Continuous e := (R.continuous_exp.comp continuous_subtype_val).subtype_mk _
  have h0 : e 0 = 1 := Subtype.ext R.exp_zero
  have ha (X Y : 𝔱) : e (X + Y) = e X * e Y :=
    Subtype.ext (R.exp_add_of_commute (R.commute_of_mem_cartan ht.1 X.2 Y.2))
  obtain ⟨χ, m, hχ, hm, hn, hi⟩ := ShiftedTorusFourier.exists_regular_coefficient
    (R.corootVector 𝔱) τ hsep e he h0 ha (rho Δ) L hφ hF (fun X => heq X (e X) rfl) hne
  have hd : R.IsCharacterDifferential 𝔱 χ (m + rho Δ - rho Δ) := by
    rw [add_sub_cancel_right]
    intro X t ht'
    rw [show t = e X from Subtype.ext ht']
    exact hm X
  refine ⟨m + rho Δ, χ, ?_, hχ, hd, hi⟩
  have hp (α) (hα : α ∈ Δ) : R.rootPairing 𝔱 (m + rho Δ) α ≠ 0 := by
    intro hz
    exact hn α ((hL α).mpr hα) (Complex.ext
      (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ ⟨χ, hχ, hd⟩ _) hz)
  intro α hα
  obtain ⟨X, hX, rfl⟩ := hΔ
  have hP := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hX
  rcases (hP.1 α).mp hα with h | h
  · exact hp α (R.coe_compactCartanPositiveFinset ht X ▸
      (show α ∈ (R.compactCartanPositiveFinset ht X : Set (𝔱 →ₗ[ℝ] ℂ)) from h))
  · have hh := hp (-α) (R.coe_compactCartanPositiveFinset ht X ▸
      (show -α ∈ (R.compactCartanPositiveFinset ht X : Set (𝔱 →ₗ[ℝ] ℂ)) from h))
    rwa [R.rootPairing_neg ht.2, neg_ne_zero] at hh

end RealReductiveGroup
end Langlands.RealReductive

import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.GodementJacquet.Zeta
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Smooth coefficients of an irreducible unitary representation at a direct factor -/

noncomputable section

open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.GodementJacquet

open UnitaryOccurrence TraceFormula.IsotypicTrace

universe uA uG uH uV

/-- Suppose a group acts irreducibly by unitary operators, every group element is a product of an
 element of a local factor and an element centralizing it, and an irreducible admissible smooth
 representation of the factor occurs in the unitary space. Its fixed spaces detect the nonzero
 compact-open fixed spaces of the unitary action. Its smooth coefficients span every local
 coefficient of the unitary action formed from two compact-open fixed vectors. -/
def UnitaryOccurrenceCoefficientsStatement : Prop :=
  ∀ (A : Type uA) [Group A] (G : Type uG) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Type uH) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (π : A →* (H →L[ℂ] H)) (ι : G →* A)
    (ρ : Representation ℂ G V) (j : V →ₗ[ℂ] H),
    (∀ a x y, ⟪π a x, π a y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ a, ∃ g c, a = ι g * c ∧ ∀ g', ι g' * c = c * ι g') →
    (∀ Q : Submodule ℂ H, IsClosed (Q : Set H) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
    IsAdmissible ρ → ρ.IsIrreducible →
    (∀ g v, j (ρ g v) = π (ι g) (j v)) → j ≠ 0 →
    (∀ (K : OpenSubgroup G), IsCompact (K : Set G) →
      fixedSpace (π.comp ι) K.toSubgroup ≠ ⊥ →
      fixedVectors ρ K.toSubgroup ≠ ⊥) ∧
    ∀ (J K : OpenSubgroup G), IsCompact (J : Set G) → IsCompact (K : Set G) →
      ∀ y ∈ fixedSpace (π.comp ι) J.toSubgroup, ∀ z ∈ fixedSpace (π.comp ι) K.toSubgroup,
        (fun g => ⟪y, π (ι g) z⟫_ℂ) ∈ biSmoothMatrixCoefficients ρ

section

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
  (J K : OpenSubgroup G) (hJ : IsCompact (J : Set G))

/-- The coefficient map on the tensor product of the dual of the `J`-fixed space and the
`K`-fixed space. The left functional is extended by the compact projection. -/
private def fixedCoefficientMap :
    (Module.Dual ℂ (fixedVectors ρ J.toSubgroup) ⊗[ℂ] fixedVectors ρ K.toSubgroup) →ₗ[ℂ] (G → ℂ) :=
  TensorProduct.lift
    { toFun := fun ℓ =>
        { toFun := fun v g => ℓ (Compact.CharZero.fixedProjection ρ hρ J hJ (ρ g v))
          map_add' := fun v w => funext fun g => by simp
          map_smul' := fun c v => funext fun g => by simp }
      map_add' := fun ℓ m => LinearMap.ext fun v => funext fun g => by simp
      map_smul' := fun c ℓ => LinearMap.ext fun v => funext fun g => by simp }

private theorem fixedCoefficientMap_range_le :
    (fixedCoefficientMap ρ hρ J K hJ).range ≤ biSmoothMatrixCoefficients ρ := by
  rintro _ ⟨x, rfl⟩
  refine TensorProduct.inductionOn x ?_ ?_
  · intro ℓ v
    exact Submodule.subset_span ⟨⟨Compact.CharZero.fixedExtension ρ hρ J hJ ℓ,
      Compact.CharZero.fixedExtension_isSmoothVector ρ hρ J hJ ℓ⟩, ⟨v, hρ v⟩, rfl⟩
  · intro x z hx hz
    rw [map_add]
    exact (biSmoothMatrixCoefficients ρ).add_mem hx hz

end

/-- The two assertions follow from the dense sum of local occurrences, compact projection,
and the closedness of the finite-dimensional space of coefficients at two fixed levels. -/
theorem unitaryOccurrenceCoefficients : UnitaryOccurrenceCoefficientsStatement := by
  intro A _ G _ _ _ H _ _ _ V _ _ π ι ρ j hinner hsplit hirr hρ hρirr hj hj₀
  obtain ⟨hρsmooth, hρfinite⟩ := hρ
  let σ := π.comp ι
  have hunit : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g => hinner (ι g)
  obtain ⟨𝒜, I, hI, -, htotal⟩ :=
    exists_occurrence_decomposition π ι ρ hinner hsplit hirr hρirr j hj hj₀
  have havg (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (P : 𝒜) (v : V) :
      I P (Compact.CharZero.fixedProjection ρ hρsmooth K hK v) =
        (proj σ K.toSubgroup (I P v) : H) :=
    map_averageMap hunit ρ hρsmooth K hK (I P) (hI P).1 v
  constructor
  · intro K hK hne hzero
    have hker (P : 𝒜) : (I P).range ≤ LinearMap.ker (proj σ K.toSubgroup).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change (proj σ K.toSubgroup (I P v) : H) = 0
      rw [← havg K hK P v]
      have hvanish (u : V) (hu : u ∈ fixedVectors ρ K.toSubgroup) : u = 0 := by
        simpa only [hzero, Submodule.mem_bot] using hu
      have hv := hvanish _ (Compact.CharZero.fixedProjection ρ hρsmooth K hK v).property
      rw [hv, map_zero]
    have hle : (⨆ P : 𝒜, (I P).range.topologicalClosure).topologicalClosure ≤
        LinearMap.ker (proj σ K.toSubgroup).toLinearMap := by
      apply Submodule.topologicalClosure_minimal _ _ (proj σ K.toSubgroup).isClosed_ker
      refine iSup_le fun P => Submodule.topologicalClosure_minimal _ (hker P) (proj σ K.toSubgroup).isClosed_ker
    rw [htotal] at hle
    apply hne
    refine le_antisymm (fun x hx => ?_) bot_le
    have h0 := LinearMap.mem_ker.mp (hle (show x ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top))
    have h0' := congrArg Subtype.val h0
    change (proj σ K.toSubgroup x : H) = 0 at h0'
    rw [coe_proj_of_mem hx] at h0'
    rwa [Submodule.mem_bot]
  · intro J K hJ hK y hy z hz
    let D := fixedCoefficientMap ρ hρsmooth J K hJ
    let S := D.range
    let : Module.Finite ℂ (fixedVectors ρ J.toSubgroup) := hρfinite J
    let : Module.Finite ℂ (fixedVectors ρ K.toSubgroup) := hρfinite K
    have : Module.Finite ℂ S := Module.Finite.range D
    let C : H →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun g =>
      (innerₛₗ ℂ y).comp ((σ g).toLinearMap.comp
        ((fixedSpace σ K.toSubgroup).subtype.comp (proj σ K.toSubgroup).toLinearMap))
    have hC : Continuous C := continuous_pi fun g =>
      (continuous_const.inner ((σ g).continuous.comp
        (continuous_subtype_val.comp (proj σ K.toSubgroup).continuous)))
    have hCclosed : IsClosed (S.comap C : Set H) := S.closed_of_finiteDimensional.preimage hC
    have hIle (P : 𝒜) : (I P).range ≤ S.comap C := by
      rintro _ ⟨v, rfl⟩
      let ℓ : Module.Dual ℂ (fixedVectors ρ J.toSubgroup) :=
        (innerₛₗ ℂ y).comp ((I P).comp (fixedVectors ρ J.toSubgroup).subtype)
      let w := Compact.CharZero.fixedProjection ρ hρsmooth K hK v
      refine ⟨ℓ ⊗ₜ[ℂ] w, funext fun g => ?_⟩
      change ⟪y, I P (Compact.CharZero.fixedProjection ρ hρsmooth J hJ (ρ g w))⟫_ℂ =
        ⟪y, σ g (proj σ K.toSubgroup (I P v) : H)⟫_ℂ
      have hIρ : I P (ρ g w) = σ g (I P w) := (hI P).1 g w
      rw [← havg K hK P v, ← hIρ, havg J hJ P]
      change ⟪y, (fixedSpace σ J.toSubgroup).starProjection (I P (ρ g w))⟫_ℂ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).mpr hy]
    have hzS : C z ∈ S := by
      have hle : (⨆ P : 𝒜, (I P).range.topologicalClosure).topologicalClosure ≤ S.comap C :=
        Submodule.topologicalClosure_minimal _
          (iSup_le fun P => Submodule.topologicalClosure_minimal _ (hIle P) hCclosed) hCclosed
      exact hle (htotal.symm ▸ (show z ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top))
    have heq : C z = fun g => ⟪y, π (ι g) z⟫_ℂ := by
      funext g
      change ⟪y, σ g (proj σ K.toSubgroup z : H)⟫_ℂ = ⟪y, σ g z⟫_ℂ
      rw [coe_proj_of_mem hz]
    exact heq ▸ fixedCoefficientMap_range_le ρ hρsmooth J K hJ hzS

end Langlands.GodementJacquet

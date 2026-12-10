import Langlands.BaseChange.TwistedCharacter.TwistedSliceNeighborhood
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.TraceFormula.TwistedOrbital

/-! # Twisted centralizers at points of a semisimple slice

Let `δ ∈ GL_n(E)` with semisimple twisted adjoint `α(X) = δ σ(X) δ⁻¹` and fixed algebra `S`.
Near the identity of `S`, the twisted centralizer of `u δ` (`u ∈ Sˣ`) is the image of the
centralizer of `u - 1` in `Sˣ`. -/

noncomputable section

open Langlands.HarmonicAnalysis.UnitConjugation Langlands.TraceFormula

namespace Langlands.BaseChange

section Algebra

variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] {n : ℕ} (σ : E ≃ₐ[K] E)

local notation "G" => GeneralLinear n E
local notation "M" => Matrix (Fin n) (Fin n) E
local notation "α[" d "]" => twistedAdjointAlgEquiv σ d
local notation "S[" d "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv σ d)

/-- A unit lies in the fixed algebra exactly when its twisted adjoint is itself. -/
theorem mem_adjointFixedAlgebra_iff {R : Type*} [Ring R] [Algebra K R] (α : R ≃ₐ[K] R) (r : R) :
    r ∈ adjointFixedAlgebra α ↔ α r = r :=
  Iff.rfl

/-- The twisted centralizer of `u δ` is the image of the centralizer of `u - 1` in the fixed
algebra, provided every intertwiner of `u` with itself through `α` is fixed by `α`. -/
theorem twistedCentralizer_slice_eq_map (δ : G) (u : (S[δ])ˣ)
    (h : ∀ r : M, r * (u : S[δ]).val = (u : S[δ]).val * α[δ] r → α[δ] r = r) :
    twistedCentralizer (entrywiseAut σ n) (Units.map (S[δ]).val.toMonoidHom u * δ) =
      (conjugationCentralizer ((u : S[δ]) - 1)).map (Units.map (S[δ]).val.toMonoidHom) := by
  have hα : ∀ X : M, α[δ] X = δ.val * (X.map σ) * (δ⁻¹ : G).val := fun X => rfl
  ext g
  rw [mem_twistedCentralizer, Subgroup.mem_map]
  constructor
  · intro hg
    -- `g u δ = u δ σ(g)`, i.e. `g u = u α(g)`.
    have hg' : g * (Units.map (S[δ]).val.toMonoidHom u * δ) =
        Units.map (S[δ]).val.toMonoidHom u * δ * entrywiseAut σ n g := by
      conv_lhs => rw [← hg]
      group
    have h1 : g.val * (u : S[δ]).val = (u : S[δ]).val * α[δ] g.val := by
      have hv := congrArg Units.val hg'
      rw [hα]
      simp only [Units.val_mul] at hv
      change g.val * ((u : S[δ]).val * δ.val) = (u : S[δ]).val * δ.val * (g.val.map σ) at hv
      calc g.val * (u : S[δ]).val
          = g.val * ((u : S[δ]).val * δ.val) * (δ⁻¹ : G).val := by
            rw [mul_assoc g.val, mul_assoc, Units.mul_inv, mul_one]
        _ = (u : S[δ]).val * (δ.val * g.val.map σ * (δ⁻¹ : G).val) := by
            rw [hv]; simp only [mul_assoc]
    have hfix := h g.val h1
    have hmem : g.val ∈ S[δ] := (mem_adjointFixedAlgebra_iff (α[δ]) g.val).mpr hfix
    have hmem' : g.val ∈ S[δ] ↔ g * δ = δ * entrywiseAut σ n g :=
      mem_adjointFixedAlgebra_matrix_units σ δ g
    have hgδ := hmem'.mp hmem
    have hinv : (g⁻¹ : G).val ∈ S[δ] := by
      rw [mem_adjointFixedAlgebra_matrix_units, map_inv]
      calc g⁻¹ * δ = g⁻¹ * (δ * entrywiseAut σ n g) * (entrywiseAut σ n g)⁻¹ := by group
        _ = g⁻¹ * (g * δ) * (entrywiseAut σ n g)⁻¹ := by rw [hgδ]
        _ = δ * (entrywiseAut σ n g)⁻¹ := by group
    let s : (S[δ])ˣ :=
      { val := ⟨g.val, hmem⟩
        inv := ⟨(g⁻¹ : G).val, hinv⟩
        val_inv := Subtype.ext (by simp)
        inv_val := Subtype.ext (by simp) }
    refine ⟨s, ?_, Units.ext rfl⟩
    rw [mem_conjugationCentralizer_iff]
    apply Subtype.ext
    change g.val * ((u : S[δ]).val - 1) = ((u : S[δ]).val - 1) * g.val
    rw [mul_sub, sub_mul, mul_one, one_mul, h1, hfix]
  · rintro ⟨s, hs, rfl⟩
    rw [mem_conjugationCentralizer_iff] at hs
    have hcomm : (s : S[δ]) * (u : S[δ]) = (u : S[δ]) * (s : S[δ]) := by
      have h2 := hs
      rw [mul_sub, sub_mul, mul_one, one_mul, sub_left_inj] at h2
      exact h2
    have hsδ := (mem_adjointFixedAlgebra_matrix_units σ δ
      (Units.map (S[δ]).val.toMonoidHom s)).mp (s : S[δ]).property
    have hc : Units.map (S[δ]).val.toMonoidHom s * Units.map (S[δ]).val.toMonoidHom u =
        Units.map (S[δ]).val.toMonoidHom u * Units.map (S[δ]).val.toMonoidHom s := by
      rw [← map_mul, ← map_mul]
      congr 1
      exact Units.ext hcomm
    set a := Units.map (S[δ]).val.toMonoidHom s
    set b := Units.map (S[δ]).val.toMonoidHom u
    calc a⁻¹ * (b * δ) * entrywiseAut σ n a = a⁻¹ * (b * (δ * entrywiseAut σ n a)) := by
          simp only [mul_assoc]
      _ = a⁻¹ * ((a * b) * δ) := by rw [← hsδ, hc, mul_assoc]
      _ = b * δ := by group

end Algebra

section Topology

variable {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [TopologicalSpace E] [IsModuleTopology K E]
  {n : ℕ} (σ : E ≃ₐ[K] E)

local notation "G" => GeneralLinear n E
local notation "M" => Matrix (Fin n) (Fin n) E
local notation "α[" d "]" => twistedAdjointAlgEquiv σ d
local notation "S[" d "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv σ d)

/-- **Slice centralizers.** For semisimple twisted adjoint, there is an open neighborhood `V`
of `0` in the fixed algebra such that, for every fixed unit `u` with `u - 1 ∈ V`, the twisted
centralizer of `u δ` is the image of the centralizer of `u - 1` in the fixed algebra. -/
theorem exists_twistedSliceCentralizer (δ : G)
    (hδ : Module.End.IsSemisimple (α[δ]).toLinearMap) :
    ∃ V : Set (S[δ]), IsOpen V ∧ (0 : S[δ]) ∈ V ∧ ∀ u : (S[δ])ˣ, (u : S[δ]) - 1 ∈ V →
      twistedCentralizer (entrywiseAut σ n) (Units.map (S[δ]).val.toMonoidHom u * δ) =
        (conjugationCentralizer ((u : S[δ]) - 1)).map (Units.map (S[δ]).val.toMonoidHom) := by
  let : IsModuleTopology K M := inferInstanceAs (IsModuleTopology K (Fin n → Fin n → E))
  let : NormedRing M := finiteAlgebraNormedRing K M
  let : NormedAlgebra K M := finiteAlgebraNormedAlgebra K M
  let : CompleteSpace M := FiniteDimensional.complete K M
  obtain ⟨V, hOpen, hZero, -, -, hTransport⟩ := exists_twistedSliceNeighborhood (α[δ]) hδ
  refine ⟨V, hOpen, hZero, fun u hu => twistedCentralizer_slice_eq_map σ δ u ?_⟩
  intro r hr
  have h := hTransport _ hu _ hu r
  have e : (1 : M) + ((u : S[δ]) - 1).val = (u : S[δ]).val := by simp
  rw [e] at h
  exact h hr

/-- **Slice commutants.** For semisimple twisted adjoint, there is an open neighborhood `V` of
`0` in the fixed algebra such that, for every fixed unit `u` with `u - 1 ∈ V`, every matrix `r`
with `r (u δ) = (u δ) σ(r)` lies in the fixed algebra and commutes with `u`. -/
theorem exists_twistedSliceCommutant (δ : G)
    (hδ : Module.End.IsSemisimple (α[δ]).toLinearMap) :
    ∃ V : Set (S[δ]), IsOpen V ∧ (0 : S[δ]) ∈ V ∧ ∀ u : (S[δ])ˣ, (u : S[δ]) - 1 ∈ V →
      ∀ r : M, r * ((u : S[δ]).val * δ.val) = (u : S[δ]).val * δ.val * r.map σ →
        r ∈ S[δ] ∧ r * (u : S[δ]).val = (u : S[δ]).val * r := by
  let : IsModuleTopology K M := inferInstanceAs (IsModuleTopology K (Fin n → Fin n → E))
  let : NormedRing M := finiteAlgebraNormedRing K M
  let : NormedAlgebra K M := finiteAlgebraNormedAlgebra K M
  let : CompleteSpace M := FiniteDimensional.complete K M
  obtain ⟨V, hOpen, hZero, -, -, hTransport⟩ := exists_twistedSliceNeighborhood (α[δ]) hδ
  refine ⟨V, hOpen, hZero, fun u hu r hr => ?_⟩
  have hα : ∀ X : M, α[δ] X = δ.val * (X.map σ) * (δ⁻¹ : G).val := fun X => rfl
  have h1 : r * (u : S[δ]).val = (u : S[δ]).val * α[δ] r := by
    rw [hα]
    calc r * (u : S[δ]).val
        = r * ((u : S[δ]).val * δ.val) * (δ⁻¹ : G).val := by
          rw [mul_assoc r, mul_assoc, Units.mul_inv, mul_one]
      _ = (u : S[δ]).val * (δ.val * r.map σ * (δ⁻¹ : G).val) := by
          rw [hr]; simp only [mul_assoc]
  have h := hTransport _ hu _ hu r
  have e : (1 : M) + ((u : S[δ]) - 1).val = (u : S[δ]).val := by simp
  rw [e] at h
  have hfix := h h1
  exact ⟨hfix, by rw [h1, hfix]⟩

end Topology

end Langlands.BaseChange

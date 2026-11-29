import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Finite-tuple density for irreducible unitary actions -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piAssemble piInclude)

variable {G E ι : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] [DecidableEq ι]

local notation "H" => PiLp 2 (fun _ : ι => E)

private def diagonal (T : E →L[ℂ] E) : H →L[ℂ] H :=
  piAssemble fun i : ι => T.comp (PiLp.proj 2 (fun _ : ι => E) i)

omit [CompleteSpace E] [DecidableEq ι] in
@[simp] private theorem diagonal_apply (T : E →L[ℂ] E) (x : H) (i : ι) :
    diagonal T x i = T (x i) := rfl

private def diagonalHom : (E →L[ℂ] E) →* (H →L[ℂ] H) where
  toFun := diagonal
  map_one' := by
    ext x i
    rfl
  map_mul' S T := by
    ext x i
    rfl

omit [CompleteSpace E] [DecidableEq ι] in
private theorem inner_diagonalHom (T : E →L[ℂ] E) (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ)
    (x y : H) : ⟪diagonalHom T x, diagonalHom T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  change ⟪diagonal T x, diagonal T y⟫_ℂ = _
  simp only [PiLp.inner_apply, diagonal_apply, hT]

omit [CompleteSpace E] in
private theorem diagonal_include (T : E →L[ℂ] E) (i : ι) (x : E) :
    diagonal T (piInclude (Fib := fun _ : ι => E) i x) = piInclude i (T x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [piInclude]
  · simp [piInclude, h]

private theorem mem_span_orbit_topologicalClosure
    (ρ : G →* (E →L[ℂ] E)) (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible ρ) (x : H) (T : E →L[ℂ] E) :
    diagonal T x ∈ (Submodule.span ℂ (Set.range fun g => diagonal (ρ g) x)).topologicalClosure := by
  let σ := (diagonalHom : (E →L[ℂ] E) →* (H →L[ℂ] H)).comp ρ
  let D := Submodule.span ℂ (Set.range fun g => σ g x)
  let W := D.topologicalClosure
  have hW : IsClosed (W : Set H) := D.isClosed_topologicalClosure
  have hD (g : G) : D ≤ D.comap (σ g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change σ g (σ h x) ∈ D
    exact Submodule.subset_span ⟨g * h, by
      change σ (g * h) x = _
      rw [map_mul, mul_apply_eq_comp]⟩
  have hstable (g : G) : W ≤ W.comap (σ g).toLinearMap :=
    D.topologicalClosure_minimal (fun z hz => D.le_topologicalClosure (hD g hz))
      (hW.preimage (σ g).continuous)
  have hinner (g : G) (a b : H) : ⟪σ g a, σ g b⟫_ℂ = ⟪a, b⟫_ℂ :=
    inner_diagonalHom (ρ g) (hunit g) a b
  let : CompleteSpace W := hW.completeSpace_coe
  let P := W.starProjection
  have hP (g : G) (z : H) : P (σ g z) = σ g (P z) :=
    starProjection_commutes_of_invariant σ W hW (fun g _ hz => hstable g hz) hinner g z
  let C (i j : ι) : E →L[ℂ] E :=
    (PiLp.proj 2 (fun _ : ι => E) i).comp (P.comp (piInclude (Fib := fun _ : ι => E) j))
  have hc (i j : ι) (g : G) : Commute (C i j) (ρ g) := by
    apply ContinuousLinearMap.ext
    intro z
    change (P (piInclude j (ρ g z))) i = ρ g ((P (piInclude j z)) i)
    rw [← diagonal_include]
    exact congrArg (fun y : H => y i) (hP g (piInclude j z))
  choose c hscalar using fun i j => exists_eq_scalar_of_unitary_commute ρ hunit hirr (C i j) (hc i j)
  have hEval (z : H) (i : ι) : P z i = ∑ j, c i j • z j := by
    have hsum : z = ∑ j, piInclude j (z j) := by
      ext j
      simp [piInclude, Finset.sum_apply]
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      change C i j (z j) = _
      rw [hscalar, smul_apply, ContinuousLinearMap.id_apply]
  have hcomm (z : H) : P (diagonal T z) = diagonal T (P z) := by
    ext i
    simp only [hEval, diagonal_apply, map_sum, map_smul]
  have hxD : x ∈ D := Submodule.subset_span ⟨1, by simp⟩
  have hxW : x ∈ W := D.le_topologicalClosure hxD
  have hxP := W.starProjection_eq_self_iff.mpr hxW
  change diagonal T x ∈ W
  apply W.starProjection_eq_self_iff.mp
  change P (diagonal T x) = diagonal T x
  rw [hcomm]
  exact congrArg (diagonal T) hxP

/-- The span of an irreducible unitary action approximates a bounded operator
simultaneously at every vector in a finite tuple. -/
theorem exists_mem_span_apply_approximation (ρ : G →* (E →L[ℂ] E))
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible ρ) (x : ι → E) (T : E →L[ℂ] E)
    {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ Submodule.span ℂ (Set.range ρ),
      ∀ i, ‖S (x i) - T (x i)‖ < ε := by
  let A := Submodule.span ℂ (Set.range ρ)
  let v : H := WithLp.toLp 2 x
  let L : (E →L[ℂ] E) →ₗ[ℂ] H :=
    { toFun := fun S => diagonal S v
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  have he : A.map L = Submodule.span ℂ (Set.range fun g => diagonal (ρ g) v) := by
    dsimp [A]
    rw [Submodule.map_span, ← Set.range_comp']
    rfl
  have hmem : L T ∈ closure (A.map L : Set H) := by
    rw [← Submodule.topologicalClosure_coe, he]
    exact mem_span_orbit_topologicalClosure ρ hunit hirr v T
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨S, hS, rfl⟩ := hw
  refine ⟨S, hS, fun i => ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  exact (PiLp.norm_apply_le (L S - L T) i).trans_lt hdist

end Langlands.Archimedean

import Langlands.Endoscopy.CoTempered.DiagramRegularity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Coefficient regularity through admissible intermediate inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram

universe g r

/-- Pull scalar tests back from an ambient space along a fixed inclusion. -/
private theorem analytic_of_inclusion {E D : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup D] [Module ℂ D] (i : E →ₗ[ℂ] D) (hi : Function.Injective i)
    (x : ℂ → E) (y : ℂ → D) (h : ∀ s, i (x s) = y s)
    (hy : ∀ l : Module.Dual ℂ D, AnalyticAt ℂ (fun s => l (y s)) 0)
    (l : Module.Dual ℂ E) : AnalyticAt ℂ (fun s => l (x s)) 0 := by
  have he : (fun s => l (x s)) = fun s => (l.comp i.leftInverse) (y s) := by
    funext s
    rw [← h, LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
  rw [he]
  exact hy _

/-- A varying functional can be evaluated on a varying vector when the latter stays
in a single finite-dimensional subspace and each family passes the constant tests. -/
private theorem analytic_eval {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) [Module.Finite ℂ W] (x : ℂ → E) (hx : ∀ s, x s ∈ W)
    (y : ℂ → Module.Dual ℂ E)
    (h₁ : ∀ l : Module.Dual ℂ E, AnalyticAt ℂ (fun s => l (x s)) 0)
    (h₂ : ∀ v, AnalyticAt ℂ (fun s => y s v) 0) :
    AnalyticAt ℂ (fun s => y s (x s)) 0 := by
  let z : ℂ → W := fun s => ⟨x s, hx s⟩
  let b := Module.finBasis ℂ W
  have hz := analytic_of_inclusion W.subtype W.subtype_injective z x (fun _ => rfl) h₁
  have he : (fun s => y s (x s)) = fun s => ∑ j, b.coord j (z s) * y s (b j) := by
    funext s
    have he' := congrArg ((y s).comp W.subtype) (b.sum_repr (z s))
    rw [map_sum] at he'
    simp only [map_smul, smul_eq_mul] at he'
    exact he'.symm
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun j _ => (hz (b.coord j)).mul (h₂ (b j))

namespace Charts

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : ℂ → Inducing.{g,r} G}
  {U : ∀ s, (A 0).Sec ≃ₗ[ℂ] (A s).Sec} {V : ∀ s, (B 0).Sec ≃ₗ[ℂ] (B s).Sec}
  {W : ∀ s, (C 0).Sec ≃ₗ[ℂ] (C s).Sec}
  {T : ∀ s, (A s).act.IntertwiningMap (B s).act}
  {S : ∀ s, (B s).act.IntertwiningMap (C s).act}

/-- Pass from the long map to the map into its image. -/
private theorem Holomorphic.of_inclusion
    (h : Holomorphic A C U W (fun s => (S s).comp (T s)))
    (hi : Function.Injective (S 0))
    (he : ∀ s v, (W s).symm (S s v) = S 0 ((V s).symm v)) :
    Holomorphic A B U V T := by
  intro f
  exact analytic_of_inclusion (S 0).toLinearMap hi _ _ (fun s => (he s (T s (U s f))).symm) (h f)

/-- Equivariance of the first two charts keeps the output of the first map in
one finite-dimensional space of fixed vectors in the intermediate chart. -/
theorem Holomorphic.comp {K : OpenSubgroup G}
    (hS : Holomorphic B C V W S) (hT : Holomorphic A B U V T)
    (hU : Equivariant K A U) (hV : Equivariant K B V) (hB : IsAdmissible (B 0).act) :
    Holomorphic A C U W (fun s => (S s).comp (T s)) := by
  intro f l
  have hA : IsSmooth (A 0).act := Induction.smoothInduced_smooth _ _
  obtain ⟨J, hJ⟩ := hA f
  let D := fixedVectors (B 0).act (K ⊓ J).toSubgroup
  let _ : Module.Finite ℂ D := hB.2 (K ⊓ J)
  let x := fun s => (V s).symm (T s (U s f))
  have hx (s) : x s ∈ D := by
    intro k
    let g : K := ⟨k.val, k.property.1⟩
    have hf : (A 0).act g.val f = f := hJ ⟨k.val, k.property.2⟩
    have hs : V s (x s) = T s (U s f) := (V s).apply_symm_apply _
    change (B 0).act g.val (x s) = x s
    apply (V s).injective
    rw [hV s g, hs, ← (T s).isIntertwining, ← hU s g, hf]
  let y : ℂ → Module.Dual ℂ (B 0).Sec := fun s =>
    l.comp ((W s).symm.toLinearMap.comp ((S s).toLinearMap.comp (V s).toLinearMap))
  have h := analytic_eval D x hx y (hT f) (fun v => hS v l)
  change AnalyticAt ℂ (fun s => l ((W s).symm (S s (V s ((V s).symm (T s (U s f))))))) 0 at h
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h

end Charts

/-- Coefficient regularity for the two paths to the translated maximal induction
and for the included maximal operator, as used in AGIKMS Theorem 6.5.1. -/
theorem diagramRegularity : DiagramRegularityStatement.{g,r} := by
  intro G _ _ _ F H U hAdm hArrows
  obtain ⟨hOne, hI, hTwo', hOne'⟩ := hAdm
  obtain ⟨hReorder, hLong, hSorted, hReorder', hLong', hMax⟩ := hArrows
  have hQ : Charts.Holomorphic (fun s => (F s).left.P₁) (fun s => (F s).I)
      U.one H.source (fun s => (F s).left.quotient) := by
    refine Charts.Holomorphic.of_inclusion (S := fun s => (F s).left.includeImage)
      hLong (F 0).left.injective ?_
    intro s v
    apply (U.zero s).injective
    rw [LinearEquiv.apply_symm_apply, ← U.left, LinearEquiv.apply_symm_apply]
  have hQ' : Charts.Holomorphic (fun s => (F s).right.P₁) (fun s => (F s).wI)
      U.one' (fun s => (H.target s).symm) (fun s => (F s).right.quotient) := by
    exact Charts.Holomorphic.of_inclusion (S := fun s => (F s).right.includeImage)
      hLong' (F 0).right.injective U.right
  refine ⟨hMax.comp (hQ.comp hReorder U.sortedK U.oneK hOne) U.sortedK U.sourceK hI,
    hQ'.comp (hReorder'.comp hSorted U.sortedK U.twoK' hTwo') U.sortedK U.oneK' hOne', ?_⟩
  intro f l
  simp_rw [U.right]
  exact hMax f (l.comp (F 0).right.includeImage.toLinearMap)

end Langlands.Endoscopy.CoTempered.MainDiagram

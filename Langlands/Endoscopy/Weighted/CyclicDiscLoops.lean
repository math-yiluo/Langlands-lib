import Langlands.Endoscopy.Weighted.CyclicDiscCoefficients
import Langlands.Endoscopy.Weighted.DiscSeriesProduct
import Langlands.Endoscopy.Weighted.CyclicLang
import Langlands.GroupTheory.LangFixedOrbit

/-! # Frobenius and integral Lang on the cyclic product of loops -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupTheory
open scoped TensorProduct Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CyclicDisc
open CyclicTwists
variable (k K Ω : Type u) [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
  [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {n : ℕ} (h : Module.finrank k K = n + 1)

/-- Geometric coefficients of the family disc as an algebra over its residue field. -/
abbrev tensor := CommAlgCat.of K (K ⊗[k] Ω)

/-- Geometric Frobenius on the second factor of the tensor. -/
abbrev tensorFrob : tensor k K Ω ⟶ tensor k K Ω := CommAlgCat.ofHom (scalar k K Ω)

/-- Geometric Frobenius relative to the residue field. -/
abbrev residueFrob : CommAlgCat.of K Ω ⟶ CommAlgCat.of K Ω :=
  (CommAlgCat.isoMk (FiniteField.geometricFrobenius K Ω)).hom

/-- The coefficient map at a single geometric branch. -/
abbrev projection (i : Fin (n+1)) : tensor k K Ω ⟶ CommAlgCat.of K Ω :=
  CommAlgCat.ofHom (branch k K Ω h i)

/-- The return map in a cycle is the residue Frobenius for any group functor. -/
theorem rotate_projection (F : CommAlgCat.{u} K ⥤ GrpCat.{u}) (x : F.obj (tensor k K Ω)) :
    (fun i => F.map (projection k K Ω h i) (F.map (tensorFrob k K Ω) x)) =
      rotate n (F.map (residueFrob K Ω)).hom (fun i => F.map (projection k K Ω h i) x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have he : tensorFrob k K Ω ≫ projection k K Ω h 0 =
        projection k K Ω h (Fin.last n) ≫ residueFrob K Ω :=
      CommAlgCat.hom_ext (branch_zero k K Ω h)
    have hm := congrArg F.map he
    rw [F.map_comp,F.map_comp] at hm
    exact ConcreteCategory.congr_hom hm x
  | succ i =>
    have he : tensorFrob k K Ω ≫ projection k K Ω h i.succ =
        projection k K Ω h i.castSucc := CommAlgCat.hom_ext (branch_succ k K Ω h i)
    have hm := congrArg F.map he
    rw [F.map_comp] at hm
    rw [rotate_succ]
    exact ConcreteCategory.congr_hom hm x

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
  [IsAffine G.X.left]

/-- The splitting of positive loops in cyclic order. -/
abbrev positiveCycle : (positive G).obj (tensor k K Ω) ≃*
    (Fin (n+1) → (positive G).obj (CommAlgCat.of K Ω)) :=
  positiveEquiv (K := CommRingCat.of K) (A := tensor k K Ω) (B := CommAlgCat.of K Ω)
    (split k K Ω h) G

/-- The splitting of punctured loops in cyclic order. -/
abbrev loopCycle : (loop G).obj (tensor k K Ω) ≃*
    (Fin (n+1) → (loop G).obj (CommAlgCat.of K Ω)) :=
  loopEquiv (K := CommRingCat.of K) (A := tensor k K Ω) (B := CommAlgCat.of K Ω)
    (split k K Ω h) G

omit [Algebra.IsAlgebraic K Ω] in
theorem loopCycle_apply (a : (loop G).obj (tensor k K Ω)) (i : Fin (n+1)) :
    loopCycle k K Ω h G a i = (loop G).map (projection k K Ω h i) a := rfl

omit [Algebra.IsAlgebraic K Ω] in
theorem loopCycle_integral (a : (loop G).obj (tensor k K Ω)) :
    a ∈ integral G (tensor k K Ω) ↔ ∀ i, loopCycle k K Ω h G a i ∈ integral G (CommAlgCat.of K Ω) :=
  integral_iff (K := CommRingCat.of K) (A := tensor k K Ω) (B := CommAlgCat.of K Ω)
    (split k K Ω h) G a

theorem loopCycle_frob (a : (loop G).obj (tensor k K Ω)) :
    loopCycle k K Ω h G ((loop G).map (tensorFrob k K Ω) a) =
      rotate n ((loop G).map (residueFrob K Ω)).hom (loopCycle k K Ω h G a) :=
  rotate_projection k K Ω h (loop G) a

theorem positiveCycle_frob (a : (positive G).obj (tensor k K Ω)) :
    positiveCycle k K Ω h G ((positive G).map (tensorFrob k K Ω) a) =
      rotate n ((positive G).map (residueFrob K Ω)).hom (positiveCycle k K Ω h G a) :=
  rotate_projection k K Ω h (positive G) a

include h in
theorem positive_lang (hl : LangSurjective ((positive G).map (residueFrob K Ω)))
    (a : (positive G).obj (tensor k K Ω)) :
    ∃ b, a * (positive G).map (tensorFrob k K Ω) b = b := by
  let F := ((positive G).map (residueFrob K Ω)).hom
  have hs (x : (positive G).obj (CommAlgCat.of K Ω)) (_ : x ∈ (⊤ : Subgroup _)) :
      ∃ b ∈ (⊤ : Subgroup _), x * F b = b := by
    obtain ⟨b,hb⟩ := hl x
    refine ⟨b⁻¹,Subgroup.mem_top _,?_⟩
    change b⁻¹ * F b = x at hb
    rw [← hb,map_inv,mul_inv_cancel_right]
  obtain ⟨b,_,hb⟩ := lang_rotate n F ⊤ (fun _ _ => Subgroup.mem_top _) hs
    (positiveCycle k K Ω h G a) (fun _ => Subgroup.mem_top _)
  refine ⟨(positiveCycle k K Ω h G).symm b,?_⟩
  apply (positiveCycle k K Ω h G).injective
  rw [map_mul,positiveCycle_frob,MulEquiv.apply_symm_apply]
  exact hb

include h in
theorem integral_lang (hl : LangSurjective ((positive G).map (residueFrob K Ω)))
    (a : (loop G).obj (tensor k K Ω)) (ha : a ∈ integral G (tensor k K Ω)) :
    ∃ b ∈ integral G (tensor k K Ω), a * (loop G).map (tensorFrob k K Ω) b = b := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,hy⟩ := positive_lang k K Ω h G hl x
  refine ⟨(inclusion G).app _ y,⟨y,rfl⟩,?_⟩
  have he := ConcreteCategory.congr_hom ((inclusion G).naturality (tensorFrob k K Ω)) y
  change (inclusion G).app _ ((positive G).map _ y) = (loop G).map _ ((inclusion G).app _ y) at he
  rw [← he]
  exact (map_mul ((inclusion G).app (tensor k K Ω)).hom _ _).symm.trans
    (congrArg ((inclusion G).app (tensor k K Ω)).hom hy)

end Langlands.Endoscopy.Weighted.CyclicDisc

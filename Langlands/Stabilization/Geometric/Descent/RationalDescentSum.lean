import Langlands.Stabilization.Geometric.Descent.DiagonalLifts
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.Descent.Weights

/-! # The weighted sum over the rational semisimple fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u t

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- The semisimple quotient class of a rational term of an orbital expansion. -/
def RationalOrbit.fibre (p : RationalOrbit ζ S) {e : D.Γ} (he : D.orbital p.orbitalClass = e) :
    RationalFibre q (D.semisimple e) := by
  let y := rationalPoints.map (q.map p.i) p.s
  have hy : (Q.component (q.index p.i)).Semisimple y := p.jordan.1.map (q.map p.i)
  refine ⟨⟨q.index p.i, RationalSS.ofPoint y hy⟩, ?_⟩
  rw [← he, p.semisimple_orbital D, ← projectClass_eq q _ _ p.mem_semisimpleClass]
  exact congrArg (fun a : Q.Points S =>
    (⟨a.1, ConjClasses.mk a.2⟩ : LocalComponentClasses Q S)) (q.quotientAt_eq S p.i p.s).symm

variable (c : ζ.SS S) (K : ∀ j, Levels (Q.component j).G)
    (rep : ∀ d : RationalFibre q c, (Q.component d.val.1).points)

/-- The ellipticity and outside-level indicator on an element of the rational fibre. -/
def fibreWeight (d : RationalFibre q c) : ℂ :=
  invariantWeight (Q.component d.val.1).reductive S (K d.val.1) (rep d)

/-- Sum with the common outer weights in (1.4) and (2.8). The argument `b` is the
inner term including the rational component denominator. -/
def rationalDescentSum (b : RationalFibre q c → ℂ) : ℂ :=
  ∑ᶠ d, fibreWeight q c K rep d * b d

theorem rationalDescentSum_congr {a b : RationalFibre q c → ℂ}
    (hab : ∀ d, fibreWeight q c K rep d ≠ 0 → a d = b d) :
    rationalDescentSum q c K rep a = rationalDescentSum q c K rep b := by
  apply finsum_congr
  intro d
  by_cases h : fibreWeight q c K rep d = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hab d h]

theorem rationalDescentSum_of_expansion {I : Type t} [Fintype I]
    (π : I → RationalFibre q c) (a : I → ℂ) (b : RationalFibre q c → ℂ)
    (h : ∀ d, (∑ i with π i = d, a i) = fibreWeight q c K rep d * b d) :
    (Function.support fun d => fibreWeight q c K rep d * b d).Finite ∧
    (∑ i, a i) = rationalDescentSum q c K rep b := by
  let L := Finset.univ.image π
  have hs : (Function.support fun d => fibreWeight q c K rep d * b d) ⊆ (L : Set _) := by
    intro d hd
    by_contra hn
    apply hd
    change fibreWeight q c K rep d * b d = 0
    rw [← h d]
    exact Finset.sum_eq_zero fun i hi => (hn (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)).elim
  refine ⟨L.finite_toSet.subset hs, ?_⟩
  rw [rationalDescentSum, finsum_eq_sum_of_support_subset _ hs]
  have hm : ∀ i ∈ (Finset.univ : Finset I), π i ∈ L := fun i hi => Finset.mem_image_of_mem π hi
  exact (Finset.sum_fiberwise_of_maps_to hm a).symm.trans (Finset.sum_congr rfl fun d _ => h d)

end Langlands.Stabilization.Geometric.Descent

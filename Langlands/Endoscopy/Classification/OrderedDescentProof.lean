import Langlands.Endoscopy.Classification.OrderedDescent
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit

/-! # Orbital descent for ordered constant terms from measured extensions -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis MeasureTheory SimultaneousTransfer PrincipalCuts
open scoped Classical
universe u v w i g r o a

namespace LocalGroup
attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation
variable {G L : LocalGroup.{g}}

private theorem weighted_mk (A : Orbit G 1) (f : SchwartzBruhat G.X) (x : G.X) :
    weightedOrbit (TwistedSpace.ofAut (1 : MulAut G.X)) A.point le_rfl 1 f
      (Quotient.mk _ x) =
        f ((TwistedSpace.ofAut (1 : MulAut G.X)).conj x A.point) := by
  have h : (TwistedSpace.ofAut (1 : MulAut G.X)).centralizer A.point ≤
      (1 : G.X →* ℂˣ).ker := by
    intro y _
    rfl
  rw [weightedOrbit, dite_eq_left h]
  exact one_mul _

private theorem compatible_value (f : SchwartzBruhat G.X) :
    CompatibleValues (G := G) (fun A => A.value f) := by
  intro A B T e he hc
  let := A.second
  dsimp [T] at hc
  simp only [Orbit.value, SimultaneousTransfer.orbital]
  rw [mul_left_comm, ← he.integral_comp']
  congr 2
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨y, hy⟩ := Quotient.exists_rep (e (Quotient.mk _ x))
    dsimp only
    rw [← hy, weighted_mk, weighted_mk, hc x y hy.symm]

/-- Evaluate a measured row by pulling the test back to its orbit coordinates. -/
theorem Measured.eval_eq {ι : G.X → L.X} {R : L.ConjugacyRow} (A : Measured G ι R)
    (f : SchwartzBruhat L.X) (h : SchwartzBruhat G.X) (hh : ∀ x, h x = f (ι x)) :
    A.eval (fun p => p.value h) = L.orbital R f := by
  unfold eval sum LocalGroup.orbital Tempered.OrbitRow.value
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let := (R.term j).space
  let := (A.orbit j).second
  obtain ⟨e, he, hc⟩ := A.quotient j
  have hn : ((A.orbit j).discriminant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.orbit j).positive.ne'
  simp only [Function.comp_apply, Orbit.value, ← mul_assoc, div_mul_cancel₀ _ hn,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  unfold SimultaneousTransfer.orbital
  rw [← he.integral_comp']
  change _ = ∫ q, ActionOrbital.orbitFunction L.identity.toSubgroup (R.term j).x f q ∂(R.term j).ν
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro q
  obtain ⟨x, hx⟩ := Quotient.exists_rep (e q)
  have ht : ActionOrbital.orbitFunction L.identity.toSubgroup (R.term j).x f q =
      f (ActionOrbital.orbitFunction L.identity.toSubgroup (R.term j).x id q) := by
    induction q using Quotient.inductionOn with
    | h y => rfl
  dsimp only
  rw [ht, hc q x hx.symm, ← hx, weighted_mk, hh]

variable {H : OpenSubgroup L.X} {C : Cut L H}

private theorem compatible_restriction (H : OpenSubgroup L.X) (f : SchwartzBruhat L.X) :
    CompatibleValues (G := L.acted H) (fun p => p.value (Cut.test L H f)) :=
  compatible_value (G := L.acted H) (Cut.test L H f)

/-- Restriction to the acting group computes the original row in ambient coordinates. -/
theorem Ambient.eval_eq {R : L.ConjugacyRow} (A : Ambient H R) (f : SchwartzBruhat L.X) :
    A.eval (fun p => p.value (Cut.test L H f)) = L.orbital R f :=
  Measured.eval_eq A f (Cut.test L H f) (fun _ => rfl)

private theorem orbit_constant {x : Orbit C.leviGroup 1} {y : Orbit (L.acted H) 1}
    (h : C.descent.Extends x y) (f : SchwartzBruhat L.X) :
    x.value (C.constant f) = y.value (Cut.test L H f) := by
  obtain @⟨sc, p, μ, d, hdpos, hf⟩ := y
  obtain ⟨hp, ⟨e, he, hμ⟩, a, ha, hd⟩ := h
  change p = _ at hp
  subst p
  let := C.lcM
  let := C.haarM
  let := x.second
  let := sc
  have hker : C.descent.chart.U ≤ (1 : (L.acted H).X →* ℂˣ).ker := by
    intro z _
    rfl
  exact parabolicOrbit (TwistedSpace.ofAut (1 : MulAut (L.acted H).X))
    (TwistedSpace.ofAut (1 : MulAut C.leviGroup.X)) C.descent.chart
    (L.acted H).haar C.leviGroup.haar C.descent.measures x.point _ _ x.measure μ
    e he hμ le_rfl le_rfl a d x.discriminant ha hd 1 continuous_const hker
    (Cut.test L H f) (hf (Cut.test L H f))

/-- Evaluation on the extended orbits computes the Levi row of the constant term. -/
theorem Extension.eval_eq {R : C.leviGroup.ConjugacyRow} {A : OnLevi C R} (E : Extension A)
    (f : SchwartzBruhat L.X) :
    E.eval (fun p => p.value (Cut.test L H f)) = C.leviGroup.orbital R (C.constant f) := by
  rw [← Measured.eval_eq A (C.constant f) (C.constant f) (fun _ => rfl)]
  unfold Extension.eval Measured.eval Measured.sum
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (_ * ·) (orbit_constant (E.extendsOrbit j) f).symm

end LocalGroup

namespace PacketTable.Transfers
open LocalGroup

/-- The measured coefficient identities imply both ordered descent identities. -/
theorem orderedDescent : OrderedDescentStatement.{u,v,w,i,g,r,o,a} := by
  refine ⟨fun f => compatible_value f, ?_⟩
  intro W _ _ K B D x s Y hm p z γ
  obtain ⟨S, P, N, he⟩ := hm
  obtain ⟨A, Bp, Bn, E, F, G, c, hs, ht⟩ := he p z γ
  refine ⟨c, ?_, ?_⟩
  · intro f _
    rw [← E.eval_eq, hs _ (compatible_restriction (L := B.group x) (B.acting x s) f)]
    simp only [Ambient.eval_eq]
  · intro t
    simp only [OrderedOrbits.target, OrderedCuts.constants, OrderedCuts.pair,
      Distribution.tensor_apply_tensor]
    rw [← F.eval_eq, ← G.eval_eq, ht _ _
      (compatible_restriction (L := B.group (D.choice x s).pos.key)
        (B.acting (D.choice x s).pos.key 0) (OrderedCuts.left t))
      (compatible_restriction (L := B.group (D.choice x s).neg.key)
        (B.acting (D.choice x s).neg.key 0) (OrderedCuts.right t))]
    simp only [Ambient.eval_eq]

end PacketTable.Transfers
end Langlands.Endoscopy.Classification

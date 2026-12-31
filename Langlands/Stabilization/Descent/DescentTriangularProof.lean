import Langlands.Stabilization.Descent.DescentTriangular

/-! # Inversion of the endoscopic expansion on good inner parameters -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters
open StableParameters DescentRefinement DescentCorrection DescentComparison DescentMarking
open scoped Classical

universe u v w z s

namespace DescentTriangular

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} {P : S.Parameters} {R : P.Places}

private theorem transfer_eq (hp : ParameterPlacesStatement.{u}) (hr : P.RootComparison R)
    (d : Family P) (i : S.I) (x : (P.data i).Param) (hx : (R i).Good x)
    (h : ∀ j, ∀ y, (R (S.child i j).val).Good y → P.SA (S.child i j) y = d (S.child i j) y) :
    P.transferred i (fun j => d (S.child i j)) x =
      P.transferred i (fun j => P.SA (S.child i j)) x := by
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  apply congrArg
  apply finsum_mem_congr rfl
  intro y hy
  change (P.norm i j).onStab y = x at hy
  exact (h j y (hp F V S P R hr i j y (hy.symm ▸ hx))).symm

private theorem step (hp : ParameterPlacesStatement.{u}) (n : ℕ)
    (ih : Below.{u} n) : Below.{u} (n+1) := by
  intro K _ _ W T Q A d hr he hm i hi x hx
  -- Inner exclusion makes the matching identity available at this parameter.
  have h := hm i.val x hx (fun h => he i h.1)
  have ht := transfer_eq hp hr d i.val x hx fun j => ih Q A d hr he hm (T.child i.val j)
    (lt_of_lt_of_le (((T.family i.val).term j).smaller i.property) (Nat.le_of_lt_succ hi))
  rw [sum, dite_eq_left i.property, Pi.add_apply, ht] at h
  rw [SA, WellFounded.fix_eq, Pi.sub_apply]
  exact sub_eq_iff_eq_add'.mpr h

private theorem unique (hp : ParameterPlacesStatement.{u}) (P : S.Parameters) (R : P.Places)
    (d : Family P) (hr : P.RootComparison R) (he : InnerExclusion (S := S))
    (hm : Matches P R d) : ∀ i : S.Inner, ∀ x, (R i.val).Good x → P.SA i x = d i x := by
  have h : ∀ n, Below.{u} n := by
    intro n
    induction n with
    | zero =>
      intro K _ _ W T Q A b _ _ _ i hi
      exact (Nat.not_lt_zero _ hi).elim
    | succ n ih => exact step hp n ih
  intro i
  exact h (S.rank i + 1) P R d hr he hm i (Nat.lt_succ_self _)

private theorem recover (hp : ParameterPlacesStatement.{u}) (hr : P.RootComparison R)
    (d : Family P) (h : ∀ i : S.Inner, ∀ x, (R i.val).Good x → P.SA i x = d i x)
    (i : S.I) (x : (P.data i).Param) (hx : (R i).Good x) : sum P d i x = P.AE i x := by
  rw [sum, AE, Pi.add_apply, Pi.add_apply, transfer_eq hp hr d i x hx (fun j => h (S.child i j))]
  by_cases hi : (S.input i).X.QuasiSplitInner
  · rw [dite_eq_left hi, dite_eq_left hi, h ⟨i, hi⟩ x hx]
  · rw [dite_eq_right hi, dite_eq_right hi]

end DescentTriangular

open DescentTriangular DescentReciprocal

set_option maxHeartbeats 1600000 in
theorem descentTriangular : DescentTriangularStatement := by
  intro hplaces
  refine ⟨step hplaces, ?_, ?_⟩
  · intro F _ _ V S P R d hr he hm
    have hu := DescentTriangular.unique hplaces P R d hr he hm
    exact ⟨hu, recover hplaces hr d hu⟩
  intro hp hc hm href ht hr hu ha hi he hcover hcomp hfix hcon hf hx hl hs hn hcorr hrec hcent
    F _ _ V S P R D hroot hex hreal
  -- Correction uses all tests. The component comparison needs only the zero test.
  have matchRec : Matches P R (value P R D) := by
    intro i x hg hne
    obtain ⟨H, L, hw, hfin, hdata⟩ := hreal i x hg hne
    let E : Expansion F V := ⟨S, P, R, D, i, H⟩
    have hlocal (p) (hpx : p ∈ (E.H E.i).fibre x) :
        ∃ (B : Data L p) (M : Nonstandard.Presentations), Local B 0 M := by
      obtain ⟨B, M, _, _, _, h⟩ := hdata p hpx 0
      exact ⟨B, M, h⟩
    have hpair := (hcorr hp hc hm href ht hr hu ha hi he hcover hcomp hfix hcon hf hx hl hs hn
      E L x hw hfin hdata).1
    exact (hrec.2 hp hc hm href ht hcomp hfix hx E L x hw hfin hlocal).2.2 hpair
  have hSA := DescentTriangular.unique hplaces P R _ hroot hex matchRec
  have hAE (i x) (hg : (R i).Good x) (hn : x ∉ (P.data i).exceptional) :
      P.AE i x = (P.data i).invariant x :=
    ((matchRec i x hg hn).trans (recover hplaces hroot _ hSA i x hg)).symm
  refine ⟨matchRec, ?_, hAE, ?_⟩
  · intro i x hg
    refine ⟨hSA i x hg, ?_⟩
    rw [hSA i x hg]
    intro g hk
    have hz := (hcent F V S P i x (D i x) (R i.val)).1 hk
    change P.descended R D i x g = 0 at hz
    change ((components P D i x : ℂ)^2)⁻¹ * P.descended R D i x g = 0
    rw [hz, mul_zero]
  -- Apply uniqueness again to the original family for the forward implication.
  constructor
  · intro hmain i x hg
    have h := DescentTriangular.unique hplaces P R (P.descended R D) hroot hex hmain
    exact (hrec.1 P R D i x).2.mp ((hSA i x hg).symm.trans (h i x hg))
  · intro hall i x hg hne
    have hpos : ∀ k : S.Inner, ∀ y, (R k.val).Good y → P.SA k y = P.descended R D k y := by
      intro k y hy
      exact (hSA k y hy).trans ((hrec.1 P R D k y).2.mpr (hall k y hy))
    exact (hAE i x hg hne).symm.trans ((recover hplaces hroot _ hpos i x hg).symm)

end Langlands.Stabilization.Descent

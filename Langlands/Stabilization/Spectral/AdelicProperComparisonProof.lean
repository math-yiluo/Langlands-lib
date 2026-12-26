import Langlands.Stabilization.Spectral.AdelicProperComparison
import Langlands.Stabilization.Spectral.AdelicLeviComparisonProof
import Langlands.Stabilization.Spectral.SpectralTripletsProof

/-! # Cancellation of the proper spectral terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Spectral

open Descent Local.WeightedCharacters

attribute [local instance] SphericalModel.affine SphericalModel.finiteType

universe v w v' w' u

namespace AdelicProperLevi.Values

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
  {W : Type} [Group W] [TopologicalSpace W] {t : Bool}
  {P : AdelicProperLevi.{v,w,v',w',u} D V W t}
  {s : P.Entry → LeviSeries F W} (C : P.Values s)

private theorem inl_term (l : P.Label) (j : ↥(P.family.E V))
    (p : (P.family.source j.val).Pair V) :
    centralSum (s (.inl j)) (fun y =>
      (P.family.source j.val).restrictValues l.val.1 l.val.2 (C.source j y) p) =
      (P.family.source j.val).restrictValues l.val.1 l.val.2 (C.endoscopic j.val) p := by
  by_cases h : (P.family.source j.val).MapsTo l.val.1 l.val.2 p
  · simp only [DiscreteSource.restrictValues, h, ite_true, endoscopic, dite_eq_left j.property]
  · simp [DiscreteSource.restrictValues, h, centralSum]

theorem contribution_eq (l : P.Label) :
    C.contribution l = P.family.weightedEndoscopic l.val.1 l.val.2 C.endoscopic +
      ∑ x : Extra t, C.correction x l := by
  rw [contribution, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold AdelicEndoscopicFamily.weightedEndoscopic
    refine Eq.trans ?_ (Finset.sum_attach _ _)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (P.family.weight j.val * ·) (tsum_congr (C.inl_term l j))
  · refine Finset.sum_congr rfl fun x _ => ?_
    change 1 * ∑' _ : Unit, C.correction x l = C.correction x l
    simp

theorem ordinary_eq (hc : C.Comparison)
    (h : (∃ A stable, C.Inner A stable) ∨ P.SpectralInduction) (l : P.Label) :
    C.ordinary l = C.contribution l := by
  have hp := adelicLeviComparison P.family P.norms P.d P.inputs P.discrete V P.admissible
    l.val.1 l.val.2 (C.invariant l) C.endoscopic (hc l)
  rw [C.contribution_eq]
  rcases h with ⟨A, stable, hi⟩ | h
  · let x : Extra t := ⟨(), hi.proper⟩
    have hx : ∑ y : Extra t, C.correction y l = C.correction x l :=
      Finset.sum_eq_single x (fun y _ hne => (hne (Subsingleton.elim y x)).elim)
        (fun hne => (hne (Finset.mem_univ x)).elim)
    have he : P.family.Exhausts true := by simpa only [hi.proper] using P.exhausts
    have ha : C.ordinary l - P.family.weightedEndoscopic l.val.1 l.val.2 C.endoscopic =
        (C.invariant l).eval (P.stablePart A l) := (hp.2.2.2.2.2.1 A he).2
    apply sub_eq_zero.mp
    rw [hx, ← sub_sub, ha, hi.subtract, hi.vanishes l (hi.lower l)]
  · have hx : ∑ x : Extra t, C.correction x l = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact (Bool.false_ne_true (h.1.symm.trans x.property)).elim
    rw [hx, add_zero]
    exact hp.2.2.2.2.2.2 (h.2 l)

end AdelicProperLevi.Values

theorem adelicProperComparison : AdelicProperComparisonStatement.{v,w,v',w',u} := by
  intro hd F _ _ G _ _ D V W _ _ t J _ z E hc h
  have he : ∀ m l, (E.C m).ordinary l = (E.C m).contribution l := by
    intro m
    apply (E.C m).ordinary_eq (hc.2 m)
    exact h.imp (fun hi => hi.2 m) (fun hi => hi.2 m)
  obtain ⟨_, _, hs, ht⟩ := spectralTripletDescent hd E.T z (fun m => (E.P m).weyl)
    (fun m => (E.P m).coefficient) E.weights E.f
    (L := fun m => (E.P m).Label) (P := fun m => (E.P m).Source)
    (fun m => (E.C m).terms) E.expands E.other hc.1
  refine ⟨he, fun m => ((hs m).congr_fun (he m)).summable, ?_⟩
  refine Eq.trans ?_ ht.symm
  exact Finset.sum_congr rfl fun m _ => congrArg (((E.P m).weyl : ℂ)⁻¹ * ·) (tsum_congr (he m))

end Langlands.Stabilization.Spectral

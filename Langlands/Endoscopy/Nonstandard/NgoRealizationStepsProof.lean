import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps
import Langlands.Ngo.Nonstandard.ToralDescentProof
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.AffineTwistProof
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.Ngo.Nonstandard.PairedUnitsProof
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Assembly of the Laurent realization by Ngô's local pairs: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped ValuativeRel TensorProduct WithZero _root_.CategoryTheory.MonObj
open ToralTwist

attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

/-- Power series are the valuation ring of the Laurent series field, as `k`-algebras. -/
def laurentDisc (k : Type) [Field k] : PowerSeries k ≃ₐ[k] ↥𝒪[LaurentSeries k] :=
  AlgEquiv.ofRingEquiv (f := (LocalField.Laurent.powerSeriesEquivValuedIntegers k).trans
    (RingEquiv.subringCongr (Subring.ext fun x => (laurent_mem_integers k x).symm))) (by
      intro a
      apply Subtype.ext
      rfl)

set_option maxHeartbeats 1600000 in
theorem laurentRealizationSteps : LaurentRealizationStepsStatement := by
  intro hH hP₁ hP₂ hP₃ A B ψ Γ _ _ ρ M h₁ h₂ k _ _ hk π V _ _ _ e A₁ A₂ p _ _ hp hΓ he
  obtain ⟨P, q, hq, -⟩ := LocalModel.exists_unramifiedTorsor π (MonoidHom.id Γ)
  obtain ⟨MA⟩ := ToralTwist.exists_of_descent (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P ρ.first
    affineTwist twistMap
  obtain ⟨MB⟩ := ToralTwist.exists_of_descent (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P ρ.second
    affineTwist twistMap
  obtain ⟨W⟩ := toralTwistWeyl _ P ρ.first MA
  obtain ⟨Vw⟩ := toralTwistWeyl _ P ρ.second MB
  obtain ⟨hu₁, hu₂, -⟩ := pairedUnits ψ k k hk
  obtain ⟨⟨⟨g, h⟩, hgh, -⟩, hsq⟩ := toralDescent ψ MA MB hu₁ hu₂ ρ.compat
  have hcov := (hsq g h hgh).1
  obtain ⟨X, hXA, hXu, hX⟩ := hH ρ.first M.levi₁ h₁ k hk.2.1 (fun g => (ρ.compat g).1) π e A₁ p
    hp.2.1 hΓ P q hq MA W
  obtain ⟨Y, hYA, hYu, hY⟩ := hH ρ.second M.levi₂ h₂ k hk.2.2 (fun g => (ρ.compat g).2.1) π
    (e.trans (realPush ψ)) A₂ p hp.2.2 hΓ P q hq MB Vw
  refine ⟨X, Y, hXA, hYA, hXu, hYu, fun mx ny b c hbc => ?_⟩
  obtain ⟨Xp, Yp, hXp, hYp, hpair, R, Q, dt, du, hhaar, hR, hQ⟩ := hbc
  let : TopologicalSpace (rationalPoints R.T.toGrp) :=
    rationalPointTopology (LaurentSeries k) R.T.X
  let : MeasurableSpace (rationalPoints R.T.toGrp) := borel _
  let : TopologicalSpace (rationalPoints Q.T.toGrp) :=
    rationalPointTopology (LaurentSeries k) Q.T.X
  let : MeasurableSpace (rationalPoints Q.T.toGrp) := borel _
  have hdt : dt.IsHaarMeasure := by obtain ⟨_, _, _, _, h, -⟩ := hhaar; exact h
  have hdu : du.IsHaarMeasure := by obtain ⟨_, _, _, _, -, h, -⟩ := hhaar; exact h
  obtain ⟨sA, cA, hcA, JA, oA, leftA, LA, φA, dtA, hdtA, hgenA, hregA, hLA, hdtA_eq, hstA⟩ :=
    hX mx b Xp R dt hdt hR
  obtain ⟨-, cB, hcB, JB, oB, leftB, LB, φB, duB, hduB, -, -, hLB, hduB_eq, hstB⟩ :=
    hY ny c Yp Q du hdu hQ
  have h1 := hP₁ ψ k MA MB g h hk hgh q Xp Yp hpair
  have hc : cB = cA ≫ h.hom := by
    have := FieldPoints.effectiveEpi_specMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
    have : Epi (geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k))).left :=
      inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))))))
    have : Epi (geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k))) :=
      Over.epi_of_epi_left _
    rw [← cancel_epi (geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k))),
      ← hcB, ← h1, Category.assoc, hcov, ← Category.assoc, hcA, Category.assoc]
  generalize hxB : MB.space.chart q (toralPointMorphism Yp) = xB at hcB LB
  obtain rfl : xB = MA.space.chart q (toralPointMorphism Xp) ≫ g.hom := hxB.symm.trans h1.symm
  subst hc
  let PL : LocalPair.{0,0,0,0,0,0} :=
    { k := k
      F := LaurentSeries k
      disc := ⟨laurentDisc k⟩
      A := A
      B := B
      ψ := ψ
      good := hk
      D := Γ
      ρ := P
      a := ρ.first
      b := ρ.second
      together := ρ.compat
      M := MA
      N := MB
      W := W
      V := Vw
      g := g
      h := h
      paired := hgh
      section₀ := sA
      c := cA
      generic := hgenA
      reg := hregA
      J := JA
      K := JB
      s := oA
      t := oB
      left := leftA
      right := leftB }
  refine ⟨PL, rfl, rfl, rfl, HEq.rfl, ?_⟩
  refine ⟨dtA, duB, hdtA, hduB, (toralDiscriminantFactor Xp : ℂ), ?_, hstA, ?_⟩
  · refine ⟨⟨⟨q, MA.space.chart q (toralPointMorphism Xp)⟩, hcA, hcB, LA, LB⟩, ?_⟩
    obtain rfl := hdtA_eq
    obtain rfl := hduB_eq
    have key := hP₃ ψ φA φB _ _ dt du hdtA hduB hhaar
    rw [← hLA, ← hLB] at key
    exact key
  · rw [hstB, hP₂ M h₁ h₂ k hk Xp Yp hpair (toralRegular_of_toralOrbit b.val hXp)]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

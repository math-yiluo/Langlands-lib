import Langlands.Endoscopy.Nonstandard.UnitTransferReduction
import Langlands.Endoscopy.Nonstandard.FullLeviTransferProof
import Langlands.Endoscopy.Nonstandard.NgoRealizationStepsProof
import Langlands.Endoscopy.Nonstandard.GivenLaurentHalfProof
import Langlands.Endoscopy.Nonstandard.PairedFrameProof
import Langlands.Endoscopy.Nonstandard.PairedDiscriminantProof
import Langlands.Endoscopy.Nonstandard.PairedHaarTransportProof

/-! # Ngô's theorem and the Laurent identity for supplied full Levi families -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open PrescribedDiagrams.AllMeasures
open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped ValuativeRel TensorProduct WithZero _root_.CategoryTheory.MonObj
open ToralTwist

attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

/-- Apply the nonstandard fundamental lemma to the local pair built from
the given Laurent families, their paired charts and their measures. -/
theorem ngoFullLeviGivenFamilies : Langlands.Endoscopy.Nonstandard.NgoFullLeviStatement := by
  intro hNgo A B ψ Γ _ _ ρ M h₁ h₂ k _ _ hk π V _ _ _ e X Y p _ _ hp _ hXu hYu b c hbc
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
    givenLaurentHalf ρ.first M.levi₁ h₁ k hk.2.1 (fun g => (ρ.compat g).1) π e X p
      hp.2.1 hXu P q hq MA W b Xp R dt hdt hR
  obtain ⟨-, cB, hcB, JB, oB, leftB, LB, φB, duB, hduB, -, -, hLB, hduB_eq, hstB⟩ :=
    givenLaurentHalf ρ.second M.levi₂ h₂ k hk.2.2 (fun g => (ρ.compat g).2.1) π
      (e.trans (realPush ψ)) Y p hp.2.2 hYu P q hq MB Vw c Yp Q du hdu hQ
  have h1 := pairedFrame ψ k MA MB g h hk hgh q Xp Yp hpair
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
  have hm : CameralHaar ψ g JA JB dtA duB := by
    refine ⟨⟨⟨q, MA.space.chart q (toralPointMorphism Xp)⟩, hcA, hcB, LA, LB⟩, ?_⟩
    obtain rfl := hdtA_eq
    obtain rfl := hduB_eq
    have key := pairedHaarTransport ψ φA φB _ _ dt du hdtA hduB hhaar
    rw [← hLA, ← hLB] at key
    exact key
  have hd := pairedDiscriminant M h₁ h₂ k hk Xp Yp hpair (toralRegular_of_toralOrbit b.val hXp)
  rw [FullLeviTransferProof.coefficient_eq_one M h₁ h₂, Rat.cast_one, one_mul, hstA, hstB, ← hd]
  exact congrArg ((toralDiscriminantFactor Xp : ℂ) * ·) (hNgo PL dtA duB hm)

end Langlands.Endoscopy.Nonstandard

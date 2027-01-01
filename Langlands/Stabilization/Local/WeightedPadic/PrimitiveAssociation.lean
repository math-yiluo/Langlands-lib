import Langlands.Stabilization.Local.WeightedPadic.PrimitiveChange
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSplitting
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveReduction
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSymmetry
import Langlands.Representation.Exponents.FullPieceConjugatedInduction

/-! # Comparing actual inductions of associated discrete supports -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private pullIso from Langlands.Stabilization.Local.WeightedPadic.PrimitiveSymmetry

variable (X : SourceSpace F) (P : ParabolicDatum X.G)
  (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))

/-- The properties of discrete induction used in descent to a larger Levi. -/
structure Induced (X : SourceSpace F) (R : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) : Prop where
  finite : R.HasFiniteLength
  tempered : IsNormalizedExponentTempered X.D.reductive R
  unitary : IsUnitarizable R.representation
  semisimple : Representation.IsSemisimpleRepresentation R.representation

theorem discrete_tempered (hs : Discrete σ) :
    IsNormalizedExponentTempered P.hl.isConnectedReductive σ := by
  let : MeasurableSpace (rationalPoints P.M ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints P.M ⧸ Subgroup.center _) := ⟨rfl⟩
  exact squareIntegrableNormalizedTempered F P.M P.hl.isConnectedReductive Measure.haar σ
    (hs.2 Measure.haar)

theorem induced_discrete (hs : Discrete σ) : Induced X ((induction X P).obj σ) := by
  have ht := leviInductionNormalizedTempered F X.G X.D.reductive P.P P.M P.U P.p P.l P.r
    P.hp P.hl P.hr P.hmul σ (discrete_tempered X P σ hs)
  have hf := leviInductionFiniteLength F X.G X.D.reductive P.P P.M P.U P.p P.l P.r P.hp P.hl
    P.hr P.hmul σ (SmoothRep.hasFiniteLength_of_isIrreducible hs.1)
  have := arbitraryParabolicQuotientCompact F X.G X.D.reductive P.P P.p P.hp
  have hG := RationalPointFamily.rationalReductiveUnimodularity F X.G X.D.reductive standardCocharacter
  have hM := RationalPointFamily.rationalReductiveUnimodularity F P.M P.hl.isConnectedReductive
    standardCocharacter
  obtain ⟨A,a,ha⟩ := (splitComponentStatement F P.M P.hl.isConnectedReductive).1
  obtain ⟨pres⟩ := ht.nonempty_presentation P.p P.l a P.hp P.hl ha
  let b := rationalSquareIntegrableUnimodularForm P.M P.hl.isConnectedReductive hM σ hs.1 hs.2
  let c := leviInductionUnimodularForm P.p P.l P.r P.hp P.hr P.hl P.hmul hG
    (modularCharacter_of_presentation X.D.reductive P.p P.l P.r P.hp P.hl P.hr P.hmul pres hM) σ b
  exact ⟨hf,ht,⟨c⟩,admissibleUnitarySemisimplicity _ (compactOpenCofinal_of_nonarchimedean _)
    _ _ ht.isAdmissible ⟨c⟩⟩

variable (Q : ParabolicDatum X.G) (δ : SmoothRep.{0,0,u} ℂ (rationalPoints Q.M))

set_option maxHeartbeats 2600000 in
/-- Comparison with an ambient pullback for discrete data transported on the abstract Levis. -/
theorem associated_iso (hs : Discrete σ) (e : X.G ≅ X.G) (β : P.M ≅ Q.M)
    (hc : β.hom ≫ Q.l ≫ Q.p = P.l ≫ P.p ≫ e.hom)
    (T : σ ≃ₗ[ℂ] δ) (hT : ∀ m v, T (σ.representation m v) =
      δ.representation (rationalPoints.map β.hom m) (T v)) :
    Nonempty ((induction X P).obj σ ≅
      SmoothRep.pullback (ambientIsoPointsEquiv e) ((induction X Q).obj δ)) := by
  let B : ParabolicDatum X.G := ⟨Q.P,P.M,Q.U,Q.p ≫ e.inv,β.hom ≫ Q.l,Q.r,
    Q.hp.comp_iso e.symm,Q.hl.iso_comp β,Q.hr,isIso_subgroupMultiplication_iso_comp β Q.hmul⟩
  have he : P.l ≫ P.p = B.l ≫ B.p := by
    change _ = (β.hom ≫ Q.l) ≫ Q.p ≫ e.inv
    rw [← Category.assoc,Category.assoc β.hom,hc,Category.assoc,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  have h₁ := induced_discrete X P σ hs
  have h₂ := induced_discrete X B σ hs
  have hk := change_class X P.p P.l P.r P.hp P.hl P.hr P.hmul B.p B.l B.r B.hp B.hl B.hr
    B.hmul he σ hs.1 h₁.finite h₂.finite
  obtain ⟨E⟩ := iso_of_class h₁.finite h₂.finite h₁.semisimple h₂.semisimple hk
  let t := ambientIsoPointsEquiv β
  let u : σ ≅ SmoothRep.pullback t δ := SmoothRep.mkIso
    (Representation.Equiv.mk T (fun m => LinearMap.ext (fun v => hT m v)))
  have hpoint : ∀ m, rationalPoints.map (Q.l ≫ Q.p ≫ e.inv) (t m) =
      rationalPoints.map (B.l ≫ B.p) m := by
    intro m
    change rationalPoints.map (Q.l ≫ Q.p ≫ e.inv) (rationalPoints.map β.hom m) =
      rationalPoints.map ((β.hom ≫ Q.l) ≫ Q.p ≫ e.inv) m
    rw [← pointMap_comp_apply,Category.assoc]
  have heq := leviInductionFunctor_obj_pullback_eq (Q.p ≫ e.inv) Q.l B.l Q.r B.hp Q.hr
    Q.hl B.hl Q.hmul B.hmul t hpoint δ
  exact ⟨E ≪≫ (induction X B).mapIso u ≪≫ eqToIso heq ≪≫ (pullIso X Q e δ).symm⟩

/-- An inner pullback is realized by the action of the conjugating point. -/
def innerIsoRep (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) (g : rationalPoints X.G) :
    π ≅ SmoothRep.pullback (ambientIsoPointsEquiv (X.G.innerIso g)) π :=
  SmoothRep.mkIso (Representation.equivCompOfConj π.representation g
    (a := MonoidHom.id _) (b := rationalPoints.map (X.G.innerIso g).hom)
      (fun x => DFunLike.congr_fun (rationalPoints_map_innerIso g) x))

/-- Conjugate discrete inducing data give isomorphic full inductions. -/
theorem conjugate_iso (hs : Discrete σ) (g : rationalPoints X.G) (β : P.M ≅ Q.M)
    (hc : β.hom ≫ Q.l ≫ Q.p = P.l ≫ P.p ≫ (X.G.innerIso g).hom)
    (T : σ ≃ₗ[ℂ] δ) (hT : ∀ m v, T (σ.representation m v) =
      δ.representation (rationalPoints.map β.hom m) (T v)) :
    Nonempty ((induction X P).obj σ ≅ (induction X Q).obj δ) := by
  obtain ⟨E⟩ := associated_iso X P σ Q δ hs (X.G.innerIso g) β hc T hT
  exact ⟨E ≪≫ (innerIsoRep X _ g).symm⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support

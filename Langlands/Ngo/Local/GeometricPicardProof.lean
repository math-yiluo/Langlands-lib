import Langlands.Ngo.Local.GeometricPicard
import Langlands.Ngo.Local.CameralDualsProof
import Langlands.Ngo.Local.CameralComponentsProof
import Langlands.Ngo.Local.ArcCentreProof
import Langlands.Ngo.Local.ArithmeticMonodromyProof
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralFactorizationProof
import Langlands.Ngo.KostantCentralizerComponentsProof
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.RegularCentralizerFlat

/-! # Components of the actual geometric Picard functor -/

noncomputable section
universe u q z

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct Langlands.GroupScheme.HenselianComponents
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard FppfTorsor

private theorem picard_congr {K : Type u} [Field K]
    {H L : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj H.X] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [IsCommMonObj L.X] [IsAffineHom L.X.hom] [Smooth L.X.hom] (h : H = L) :
    Picard.functorOfTwists twistedTorsorStatement H = Picard.functorOfTwists twistedTorsorStatement L := by
  cases h
  rfl

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem geometricPicard : GeometricPicardStatement.{u,q,z} := by
  intro K _ _ G _ p hp b hb χ hχ ε hε a ha D c
  obtain ⟨hs, hcomm, _⟩ := regularCentralizerComparison K G p hp b hb χ hχ ε hε
  obtain ⟨j₀, hj₀, _⟩ := cameralComparison K G p hp b hb χ hχ ε hε
  obtain ⟨e, he⟩ := cameralFactorization K G p hp b hb χ hχ ε hε j₀ hj₀
  let J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))) :=
    { toGrp := regularCentralizer b ε, comm := hcomm }
  have hc : Cameral.IsComparison p b ε (e.hom ≫ Cameral.inclusion K D.datum) := he.symm ▸ hj₀
  have : IsAffine (toralBase K p.rootDatum).left := by
    change IsAffine (Spec (CommRingCat.of (toralInvariants K p.rootDatum)))
    infer_instance
  have : Smooth J.toGrp.X.hom := hs
  have hJ : IsAffine J.toGrp.X.left := isAffine_of_isAffineHom (regularCentralizer b ε).X.hom
  have hd := discArc_regular p a ha
  rw [discArc_discriminant] at hd
  let H := arcGroup c J
  let j := arcRootComparison (J := J) c e
  obtain ⟨hm, hA, hS, hj, hex, hlift⟩ := cameralComponents.{u,u,q} D hp c hd J e
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  have heq : H.toGrp = localCentralizer p b ε a := by
    unfold localCentralizer
    rw [← discCoordinates_spec p a]
    rfl
  refine ⟨hs, hcomm, e, hc, hm, hA, hS, hj, heq, picard_congr heq, hex, ?_⟩
  intro x hx
  obtain ⟨h, horb, hr⟩ := hlift x hx
  refine ⟨h, horb, arithmeticMonodromy.{u,u,q} D c x hx h horb, ?_⟩
  let _ := c.toRingHom.toAlgebra
  let A := Spec.algebraMap (toralInvariants K D.datum) (PowerSeries K)
  let L := (baseChange A).obj (regularCentralizer b ε)
  have : IsAffine L.X.left := hA
  have : Smooth L.X.hom := hS
  have : IsAffineHom L.X.hom := isAffineHom_of_isAffine _
  obtain ⟨hk, Z, z₀, hz, s, _, hsur, hsec⟩ := arcCentre kostantCentralizerComponents p hp b hb χ hχ ε hε
    (e.hom ≫ Cameral.inclusion K D.datum) hc c hj
  let sec := constantSection (toralBase K D.datum).hom A (centerToRegularCentralizer b ε z₀ hz hk) ∘ s
  exact cameralDuals.{u,u,q,z} D c x h H j hj hr sec hsur hsec

end Langlands.Ngo.Local

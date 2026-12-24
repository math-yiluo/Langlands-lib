import Langlands.Ngo.Local.NonregularDimension
import Langlands.Ngo.Local.RegularSpringerDimension
import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Loop.SpringerCriterion

/-! # Fields of definition of fixed affine flags -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local
namespace SpringerFlag

section Loop

variable {κ : CommRingCat.{u}} {H : GroupScheme (Spec (CommRingCat.of (PowerSeries κ)))}
    {A : CommAlgCat.{u} κ}

/-- Test the integral translate at a specified loop representative. -/
def OnSection [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (D : SpringerDatum H) (P : (discSpec A ⟶ D.V) → Prop)
    (x : D.fibre.toFunctor.obj A) (g : (loop H).obj A) : Prop :=
  ofCoset H A (QuotientGroup.mk g) = x.val ∧
  ∃ y : discSpec A ⟶ D.V,
    puncture A ≫ y = (g⁻¹ : puncturedSpec A ⟶ H.X) • (toUnit _ ≫ D.gamma) ∧ P y

/-- Compare loops modulo integral loops satisfying a prescribed condition. -/
def ByIntegral (H : GroupScheme (Spec (CommRingCat.of (PowerSeries κ))))
    (P : (discSpec A ⟶ H.X) → Prop) (g h : (loop H).obj A) : Prop :=
  ∃ v : (positive H).obj A, (inclusion H).app A v = g⁻¹ * h ∧ P v

end Loop

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G} (a : DiscParameter K p)

/-- The loop group on the geometric disc at the given coefficient field. -/
abbrev loops (G : GroupScheme (Spec (CommRingCat.of k))) (K : Type u)
    [Field K] [Algebra k K] :=
  loop (k := CommRingCat.of K) ((baseChange (springerDiscStructure k K)).obj G)

variable {Ω : Type u} [Field Ω] [Algebra K Ω]

theorem smoothDisc (p : SplitPinning G) (K : Type u) [Field K] [Algebra k K] :
    Smooth ((baseChange (springerDiscStructure k K)).obj G).X.hom := by
  let := p.isConnectedReductive.smooth
  change Smooth (pullback.snd G.X.hom (springerDiscStructure k K))
  infer_instance

set_option maxHeartbeats 1200000 in
/-- A loop represents a fixed Iwahori flag above `x` if its inverse
translate of the reference element extends with residue in the Borel Lie algebra. -/
def FixedAbove (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
    (x : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K Ω))
    (g : (loops G K).obj (CommAlgCat.of K Ω)) : Prop :=
  let A := CommAlgCat.of K Ω
  let r := springerDiscStructure k K
  letI := smoothDisc p K
  letI : Algebra k Ω := Algebra.compHom Ω (algebraMap k K)
  OnSection (κ := CommRingCat.of K) (A := A) (springerDatum p b ε a) (fun y =>
    ∃ z ∈ (SubgroupFunctor.range (principalBorelHom p)).lie Ω,
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω))) ≫ y.left ≫
        pullback.fst (Lie.vectorScheme G).hom r = (Lie.vectorPoints G Ω z).left) x g

set_option maxHeartbeats 1000000 in
/-- The ratio of the two representatives is an integral loop reducing
into the positive Borel. -/
def SameFlag (g h : (loops G K).obj (CommAlgCat.of K Ω)) : Prop :=
  let A := CommAlgCat.of K Ω
  let r := springerDiscStructure k K
  let H := (baseChange r).obj G
  letI : Algebra k Ω := Algebra.compHom Ω (algebraMap k K)
  ByIntegral (κ := CommRingCat.of K) (A := A) H (fun v =>
    ∃ z : (principalBorel p).affinePoints (CommAlgCat.of k Ω),
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω))) ≫
          v.left ≫ pullback.fst G.X.hom r =
        z.left ≫ (principalBorelHom p).hom.hom.left) g h

end SpringerFlag

open SpringerFlag

set_option maxHeartbeats 2000000 in
/-- Generic point form of the upper dimension bound for the affine
Springer fibre in the affine flag variety. -/
def FixedFlagBoundStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a))],
    ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (x : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K Ω))
      (g : (loops G K).obj (CommAlgCat.of K Ω)), FixedAbove p b a ε x g →
      ∃ (E : IntermediateField K Ω)
        (y : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K E))
        (h : (loops G K).obj (CommAlgCat.of K E)),
        Algebra.trdeg K E ≤ (lieDefectDimension (discArc p a) : Cardinal.{u}) ∧
        FixedAbove p b a ε y h ∧ SameFlag p ((loops G K).map (CommAlgCat.ofHom E.val) h) g

set_option maxHeartbeats 2000000 in
/-- A nonregular point admits a fixed flag over an extension which
cannot be represented over any algebraic extension of the point field. -/
def NonregularMovingFlagStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let F := (affineSpringer p b ε a).toFunctor
    ∀ (R : Type u) [Field R] [Algebra K R] (x : F.obj (CommAlgCat.of K R)),
      x ∉ Set.range ((springerDatum p b ε a).regularInclusion.app _) →
      ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
        (r : R →ₐ[K] Ω) (g : (loops G K).obj (CommAlgCat.of K Ω)),
        FixedAbove p b a ε (F.map (CommAlgCat.ofHom r) x) g ∧
        ∀ (E : IntermediateField K Ω) (j : R →ₐ[K] E), E.val.comp j = r →
          (letI := j.toRingHom.toAlgebra; Algebra.IsAlgebraic R E) →
          ∀ h : (loops G K).obj (CommAlgCat.of K E),
            ¬ SameFlag p ((loops G K).map (CommAlgCat.ofHom E.val) h) g

/-- The two geometric assertions about flags imply the strict
dimension inequality of Ngô, Proposition 3.7.1. -/
def SpringerFlagDimensionStatement : Prop :=
  FixedFlagBoundStatement.{u} → NonregularMovingFlagStatement.{u} →
    NonregularDimensionDropStatement.{u}

end Langlands.Ngo.Local

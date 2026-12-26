import Langlands.Ngo.Hitchin.DiscReferenceSection

/-! # The two local factors and their action in an integral frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}

/-- Evaluate the loop functors on the coefficient ring itself. -/
abbrev selfTest (k : CommRingCat.{u}) := CommAlgCat.of k k

lemma selfTest_comp {S : Scheme.{u}} (d : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) :
    (discSpec (selfTest k)).hom ≫ d = d := by
  change Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k k))) ≫ d = d
  have hi : PowerSeries.map (algebraMap k k) = RingHom.id (PowerSeries k) := by
    ext x n
    rfl
  rw [hi, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
    {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
    {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
    (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
    {d : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
    {u : (discSpec A).left ⟶ (family X S).left} (e : (discSpec A).hom ≫ d = u)
    (q : 𝟙_ _ ⟶ (P.pair.bundle.pullback d).X) (O : V.left.Opens)
    {U : Over (family X S).left} (i : Over.mk ((puncture A).left ≫ u) ⟶ U)

local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "G₁" => Functor.obj (baseChange d) G₀
local notation "J₁" => Functor.obj (baseChange d) J₀
local notation "r₀" => referenceField P q
local notation "D₀" => fixedDatum r₀ O
local notation "c₀" => coordinatesAtSection E P e q O i
local notation "Y₀" => fieldsAtSection E P e q O i
local notation "j₀" => inclusion A u

variable [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local instance : Flat (centralizer X J a).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (centralizer X J a).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ d
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) d))
local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) d))
local instance : IsCommMonObj (J₁).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange d).obj (centralizer X J a)).X)

variable {I : Picard X J a} (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)

/-- The local Picard factor in the reference coordinates. -/
def sectionPicard : DiscTorsor I i j₀ ≌ Discrete (Grassmannian J₁ A) :=
  (c₀).picardEquivalence (I := I) v

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsAffineHom χ.left]

local instance : Flat (G₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (family X S).hom))
local instance : LocallyOfFinitePresentation (G₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (family X S).hom))
local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ d
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
local instance : IsSeparated (D₀).V.hom := by
  have : IsAffineHom (D₀).V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    (fieldSpace a χ h).hom d inferInstance
  infer_instance
local instance : IsSeparated (𝟙_ (Over (Spec (CommRingCat.of (PowerSeries k))))).hom :=
  inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of (PowerSeries k)))))

/-- The local factor of Higgs modifications as the twisted Springer fibre. -/
def sectionSpringer : P.DiscModification i j₀ ≌ Discrete ((D₀).fibre.toFunctor.obj A) :=
  (fibreAtSection E P e q O i).springerEquivalence

/-- Twisting by the local centralizer, using its stabilizer evaluation in the
reference frame. -/
@[instance_reducible]
def sectionAction : letI := Loop.Picard.commGroup twistedTorsorStatement J₁ A
    MulAction (Grassmannian J₁ A) ((D₀).fibre.toFunctor.obj A) :=
  (D₀).picardAction twistedTorsorStatement (fixedCentralizer E r₀ O).hom_fixes
    (fixed_extends E r₀ O) A

variable {E P i} {F : P.OpenFrames E I U} {L : DiscTorsor I i (inclusion A u)}
    {M N : P.DiscModification i (inclusion A u)}
    (w : P.FramedDisc E I i (inclusion A u) F L M N)

/-- In these equivalences the actual framed operation on the disc induces the
local Picard action on the Springer fibre. -/
theorem section_smul (hw : DiscProduct.PunctureFormula w v) :
    (sectionAction (A := A) E P q O).smul
      (((sectionPicard E P e q O i (I := I) v).functor.obj L).as)
      (((sectionSpringer E P e q O i).functor.obj M).as) =
    ((sectionSpringer E P e q O i).functor.obj N).as :=
  (Y₀).springer_smul w v hw (fixedCentralizer E r₀ O).hom_fixes twistedTorsorStatement
    (fixed_extends E r₀ O)

end Langlands.Ngo.Hitchin.DiscLoop

import Langlands.Ngo.Hitchin.FrameOrbit
import Langlands.Ngo.Hitchin.HiggsFrameTranslation

/-! # The regular orbit on the complement of the discs -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

open FamilyDisc

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action

local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "p₀" => productMap X R s δ hs a χ h P E
local notation "i₀" => Over.hom (away X R s hs)
local notation "G₁" => Functor.obj (baseChange i₀) (familyGroup X G (test R))
local notation "J₁" => Functor.obj (baseChange i₀) (CommGroupScheme.toGrp (centralizer X J a))
local notation "r₁" => HiggsFiber.restrictFixed i₀ a h
local notation "j₁" => FppfTorsor.pullbackFunctor (CommGroupScheme.toGrp (centralizer X J a)) i₀
local notation "t₁" => fun L : Picard X J a => HiggsFiber.twistEquivalence E h L

local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ i₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R)).hom inferInstance)
local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ i₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) i₀))
local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) i₀))
local instance : IsCommMonObj (J₁).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange i₀).obj (centralizer X J a)).X)

variable (reg : P.RegularOver E (away X R s hs).hom)
  (rel : ∀ Q, LocallyRelated ((HiggsFiber.restrictFixed (away X R s hs).hom a h).obj P) Q)

/-- Forgetting the disc data gives the pullback of the fixed field pair. -/
theorem restrictPair_eq : restrictPair X R s δ hs a χ h = r₁ := rfl

/-- Forgetting the disc data gives the pullback of the centralizer torsor. -/
theorem restrictTorsor_eq : j₀ = j₁ := rfl

private def coveringOrbit : {O : OpenOrbit r₁ P j₁ (unit X R a J) t₁ // O.orbit.EssSurj} := by
  let A := HiggsFiber.regularAction E P i₀ reg
  let v : 𝟙_ (Over (away X R s hs).left) ⟶ ((j₁).obj (unit X R a J)).X :=
    (1 : 𝟙_ (Over (away X R s hs).left) ⟶ (J₁).X)
  let B := HiggsFiber.naturalTranslation E P i₀ reg
  exact ⟨A.frameOrbit (r := r₁) (P := P) (j := j₁) (I := unit X R a J) (F := t₁) rel v B,
    A.frameOrbit_essSurj (r := r₁) (P := P) (j := j₁) (I := unit X R a J) (F := t₁) rel v B⟩

set_option maxHeartbeats 2200000 in
private def discOrbit : {O : PairOrbit X R s δ hs a χ h P E // O.orbit.EssSurj} := by
  let d := coveringOrbit X R s hs a χ h P E reg rel
  unfold PairOrbit
  dsimp +instances only [QuotientObject.pseudofunctor, FppfTorsor.pseudofunctor,
    LocallyDiscrete.mkPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of,
    Bundled.of, Opposite.unop_op]
  exact d

/-- The orbit needed by disc gluing, induced by the actual Higgs translations. -/
def regularPairOrbit : PairOrbit X R s δ hs a χ h P E :=
  (discOrbit X R s δ hs a χ h P E reg rel).val

/-- All open pairs belong to the orbit of the restriction of the reference. -/
theorem regularPairOrbit_essSurj :
    (regularPairOrbit X R s δ hs a χ h P E reg rel).orbit.EssSurj :=
  (discOrbit X R s δ hs a χ h P E reg rel).property

include reg rel in
/-- With regularity and local conjugacy on the open, extension of centralizer
 torsors suffices for essential surjectivity of the product map. -/
theorem productMap_essSurj_of_regular [(j₀).EssSurj] : (p₀).EssSurj := by
  have := regularPairOrbit_essSurj X R s δ hs a χ h P E reg rel
  exact productMap_essSurj X R s δ hs a χ h P E (regularPairOrbit X R s δ hs a χ h P E reg rel)

end Langlands.Ngo.Hitchin.DiscProduct

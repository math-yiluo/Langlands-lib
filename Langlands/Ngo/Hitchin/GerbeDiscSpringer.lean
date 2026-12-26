import Langlands.Ngo.Hitchin.DiscSpringerSection

/-! # The local Springer action at a mark of a Higgs family -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Hitchin
open TwistBaseChange
open scoped HiggsPair

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] TwistBaseChange.action

namespace DiscFrames

/-- The transition of a local modification alone identifies the fields at
corresponding points. No global realization is necessary. -/
lemma pairPoint_value {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) {A : QuotientObject.Fiber G Z U}
    (M : StructuredArrow ((QuotientObject.reindex G Z i).obj A) (QuotientObject.reindex G Z j))
    (p : Over.mk i.left ⟶ A.P.X) :
    point D.hom Z _ (pairPoint i j M p ≫ M.right.a.hom) =
      changeLeg i j ≫ point U.hom Z _ (p ≫ A.a.hom) := by
  apply Over.OverMorphism.ext
  change ((((punctureLift i (I := A.P) p).left ≫ M.hom.e.iso.hom.left) ≫
    FppfTorsor.projection G j M.right.P) ≫ M.right.a.hom.left) ≫ Limits.pullback.fst Z.hom D.hom =
    𝟙 K.left ≫ (p.left ≫ A.a.hom.left) ≫ Limits.pullback.fst Z.hom U.hom
  have hc := QuotientObject.comm_left G Z M.hom
  change M.hom.e.iso.hom.left ≫ (QuotientObject.restrict G Z j M.right).a.hom.left =
    (QuotientObject.restrict G Z i A).a.hom.left at hc
  rw [Category.assoc, Category.assoc, Category.assoc,
    ← QuotientObject.restrict_fst G Z j M.right, ← Category.assoc M.hom.e.iso.hom.left,
    hc, QuotientObject.restrict_fst G Z i A, punctureLift_fst_assoc,
    Category.id_comp, Category.assoc]

end DiscFrames

namespace DiscProduct
open FamilyDisc DiscFrames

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

variable {U : V.left.Opens} {rs : C.left.Opens} (he : E.IsGerbePresentation U)
  (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range ((FamilyDisc.away X R s hs).hom ≫ a.left) ⊆ rs)

local notation "I₀" => unit X R a J
local notation "u₀" => FamilyDisc.away X R s hs
local notation "i₁" => punctureOpen X R s δ hs
local notation "j₂" => punctureIn X R s δ
local notation "v₀" => unitSection (J := J) X R s hs a
local notation "F₀" => gerbeFrames X R s δ hs a χ h P E he hu hi
variable (L : PicardFactors X R s δ hs a J) (M : PairFactors X R s δ hs a χ h P) (x : s)

local notation "L₀" => torsorAt X R s δ hs a L x
local notation "M₀" => pairAt X R s δ hs a χ h P M x

local notation "A₀" => atPoint X x R
local notation "t₀" => discMap X x R (δ x)

variable {J' G' : GroupScheme (Spec (CommRingCat.of (PowerSeries (X.left.residueField x))))} {θ : J' ⟶ G'}
  (c : DiscLoop.Coordinates (A := atPoint X x R) (u := discMap X x R (δ x)) E P
    (punctureOpen X R s δ hs x) θ)
  {D : SpringerDatum G'} (Y : c.Fields D)

/-- The actual section on the disc, computed directly from the corresponding
member of the tuple of modifications. -/
def springerSectionAt : D.Sections (c.pair M₀) := by
  refine ⟨Y.sectionMap M₀, ?_⟩
  change point (discSpec A₀).hom D.V _ (pairPoint (i₁ x) (j₂ x) M₀ c.p ≫
    (M₀).right.a.hom ≫ Y.map) = _
  have hp := pairPoint_value (i₁ x) (j₂ x) M₀ c.p
  rw [← Category.assoc, (point t₀ (HiggsFiber.fieldSpace a χ h) _).eq_symm_apply.mpr hp]
  exact Y.reference

/-- The Springer point at this mark. -/
def springerAt : D.fibre.toFunctor.obj A₀ :=
  ⟨Quotient.mk _ (c.pair M₀), (D.mem_fibre_iff _).mpr
    ⟨springerSectionAt X R s δ hs a χ h P E M x c Y⟩⟩

/-- The Picard class at this mark, framed by the unit on the complement. -/
def picardAt : Grassmannian J' A₀ := Quotient.mk _ (c.picard v₀ L₀)

local notation "w₀" => gerbeActionAt X R s δ hs a χ h P E he hu hi L M x
local notation "hw₀" => gerbeActionAt_apply X R s δ hs a χ h P E he hu hi L M x
local notation "N₁" => Functor.obj (localAction X R s δ hs a χ h P E F₀) (L, M)
local notation "S₀" => springerSectionAt X R s δ hs a χ h P E
local notation "z₀" => springerAt X R s δ hs a χ h P E

variable [Flat J'.X.hom] [IsSeparated D.V.hom] (hf : D.Fixes θ)

/-- The output field equals the local descent of the input field. -/
theorem gerbe_twistSection :
    c.twistSection w₀ v₀ hw₀ hf (S₀ M x c Y) = S₀ N₁ x c Y :=
  (SpringerDatum.sectionUniqueness D (c.pair (pairAt X R s δ hs a χ h P N₁ x))).elim _ _

/-- At each mark the action obtained from the gerbe induces the Springer
Picard action in the given coordinates. -/
theorem gerbe_springerAt [IsAffineHom J'.X.hom] [IsAffineHom G'.X.hom]
    [IsCommMonObj J'.X] [LocallyOfFinitePresentation J'.X.hom]
    (ht : TwistedTorsorStatement.{u}) (he' : D.Extends θ) :
    (D.picardAction ht hf he' A₀).smul (picardAt X R s δ hs a χ h P E L x c)
      (z₀ M x c Y) = z₀ N₁ x c Y :=
  Y.springer_smul w₀ v₀ hw₀ hf ht he'

end DiscProduct
end Langlands.Ngo.Hitchin

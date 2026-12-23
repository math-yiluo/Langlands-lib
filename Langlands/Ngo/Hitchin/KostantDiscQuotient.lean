import Langlands.Ngo.Hitchin.DiscOrbits
import Langlands.Ngo.Hitchin.KostantGeometricProduct

/-! # Diagonal arrow groupoid on the pinned geometric fibre -/

noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
universe v w z

namespace Langlands.Ngo
open Hitchin

namespace Hitchin.DiscProduct

variable {S T : Type (u+1)} [Category.{u} S] [Category.{u} T]

/-- A surjective presentation up to isomorphism, with the groupoid property
of the target recorded. -/
structure ProductPresentation (p : S ⥤ T) where
  arrows : ArrowPresentation p
  target : IsGroupoid T
  cover : p.EssSurj

namespace ProductPresentation

variable {p : S ⥤ T} (b : ProductPresentation p)

/-- The local arrow groupoid presents the target. -/
def equivalence : b.arrows.Object ≌ T := by
  have := b.cover
  exact b.arrows.comparison.asEquivalence

/-- Isomorphism classes are the orbits of the presented arrows, by the
original map on objects. -/
def classes : letI := b.target
    Quotient b.arrows.orbits ≃ Quotient (isIsomorphicSetoid T) := by
  letI := b.target
  have := b.cover
  exact b.arrows.orbitEquiv

end ProductPresentation

section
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

/-- The local construction with its orbit and comparison maps. -/
def productPresentation {U : V.left.Opens} {rs : C.left.Opens} (he : E.IsGerbePresentation U)
    (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)
    (ht : PunctureSections X R s δ a J) :
    ProductPresentation (productMap X R s δ hs a χ h P E) where
  arrows := diagonal X R s δ hs a χ h P E (gerbeFrames X R s δ hs a χ h P E he hu hi)
  target := inferInstance
  cover := productMap_essSurj_of_punctures X R s δ hs a χ h P E he hu hi ht

end
end Hitchin.DiscProduct

namespace ToralTwist.KostantPair.Centralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {Θ : Type v} [Group Θ]
  {ρ : EtaleRightTorsor S Θ} {α : Θ →* P.Aut} {A : ToralTwist f ρ α}
  {β : Θ →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {sectionMap : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ sectionMap}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (D : LineBundle S)

local notation "X₀" => Over.mk f
local notation "Q₀" => KostantPair.squareAction hg K (Centralizer.base H) (Centralizer.lie H)
local notation "L₀" => scalarTwist (SquareAction.space Q₀) D
local notation "T₀" => scalarTwist (SquareAction.base Q₀) D
local notation "χ₀" => Hitchin.Dilation.Equivariant.map (SquareAction.equivariant Q₀) L₀ T₀
local notation "h₀" => SquareAction.invariant_twist Q₀ L₀ T₀

open FamilyDisc

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced]
  (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (e.weightEquiv x))
variable [Finite Θ] [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsSeparated (Over.mk f).hom]
variable (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable (s : Finset (Over.mk f).left) (δ : ∀ x : s, Coordinate (k := k) (Over.mk f) x.val)
variable (hs : ∀ x : s, IsClosed ({x.val} : Set (Over.mk f).left))
variable (a : Parameter (Over.mk f) (H.base.twistedBase D) (test (CommAlgCat.of k Ω)))
variable (Y : H.lineHiggsFiber hg D a) (hi : H.lineRegularAway D (CommAlgCat.of k Ω) s hs a)

/-- The presentation on an algebraically closed extension, with the
comparison equivalence and orbit bijection supplied by `ProductPresentation`. -/
def geometricProduct :=
  letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  letI := hr.isAffineHom
  letI := hr.smooth
  letI := H.lineCharacteristic_affine hg D
  letI := H.lineGroup_affine D
  letI := H.lineGroup_smooth D
  DiscProduct.productPresentation (k := k) (G := B.bundle) (J := H.lineGroup D) X₀
    (CommAlgCat.of k Ω) s δ hs a χ₀ h₀ Y (H.lineEvaluation hg D)
    (lineGerbe H hg D) (H.lineRegular_preimage hg D) (by rintro _ ⟨y, rfl⟩; exact hi y)
    (H.linePunctureSections hg D ha Ω s δ hs a hi)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo

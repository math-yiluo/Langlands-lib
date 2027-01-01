import Langlands.Ngo.Hitchin.ResidualGeometry
import Langlands.Ngo.Hitchin.RigidifiedBounds
import Langlands.GroupScheme.FieldSeparatedProof

/-! # The product comparison with a rigidified Picard scheme and local bounds -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

section Comparison

variable {K : Type u} [Field K] {S T : Type (u+1)} [Category.{u} S] [Category.{u} T]
  {p : S ⥤ T} {b : ProductPresentation p}
  {F M : LocallyDiscrete (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}}
  (Q : b.QuotientPoints F)
  (e : T ≌ M.obj (.mk (op (Over.mk (𝟙 (Spec (CommRingCat.of K)))))))

/-- A stack map equipped with its comparison on geometric objects and arrows. -/
structure GluingMap where
  map : Pseudofunctor.StrongTrans F M
  comparison : Q.AtField map e

private theorem topologicalComparison [IsAlgClosed K] (c : GluingMap Q (M := M) e)
    (hP : IsDeligneMumford F ∧ IsProperStack F)
    (md : IsDeligneMumford M) (ms : IsSeparatedStack M) (mt : LocallyOfFiniteTypeStack M) :
    IsDeligneMumford F ∧ IsProperStack F ∧ IsHomeomorph (pointsMap c.map) ∧ IsProperStack M :=
  ⟨hP.1, hP.2, properDMHomeomorphismStatement K F M c.map hP.1 hP.2 md ms mt
    (ProductPresentation.QuotientPoints.isEquivalence c.comparison)⟩

end Comparison

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω)))
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action
variable (q : ReferenceSections X (CommAlgCat.of k Ω) s δ a χ h P) (O : V.left.Opens)

namespace LoopQuotient

variable {X Ω s δ hs a χ h P E q O}
local notation "R₀" => CommAlgCat.of k Ω
local notation "t₀" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "L₀" => LoopPicard X R₀ s δ a J
local notation "g₀" => loopGlue X R₀ s δ hs a χ h P E q O

variable [IsAlgClosed Ω] {x : test (CommAlgCat.of k Ω) ⟶ X} (W : RigidifiedRepresentation X J a x)
  {N : GroupScheme (Spec (CommRingCat.of Ω))} [IsAffineHom N.X.hom] [Smooth N.X.hom]
  {Y : Over (Spec (CommRingCat.of Ω))} (L : SchemeAction N Y)
  (g : N.X ⟶ W.group.X) (hg : IsMonHom g)

local notation "B₀" => RigidifiedRepresentation.residualProduct W N Y L g hg

variable (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O
    (W.residualProduct N Y L g hg) (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
  (gluing : ∀ l : LoopPicard X (CommAlgCat.of k Ω) s δ a J,
    Nonempty (W.unframedPoint (D.project l ≫ g) ≅ loopGlue X (CommAlgCat.of k Ω) s δ hs a χ h P E q O l))
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k Ω) s δ a J)

local notation "a₀" => actionAt X Ω s δ a χ h P E q O

/-- Local schemes realizing reduction of bounded Springer points and a proper
family covering the unframed Picard objects up to the same adjustments. -/
structure ProductBounds where
  corrections : Set L₀
  bounds : ∀ i : s, LocalBound Ω (a₀ i) ((fun l : L₀ => l i) '' corrections)
  realize : (LocalBound.pi bounds).scheme ⟶ Y
  reduce : ∀ i, i ≫ realize = D.reduce ((LocalBound.pi bounds).point i)
  base : Over (Spec (CommRingCat.of Ω))
  proper : IsProper base.hom
  family : Obj (parameterStack X J a) base
  covers : ∀ Q : Picard X J a, ∃ w ∈ corrections, ∃ j : t₀ ⟶ base,
    Nonempty ((HiggsFiber.productTorsor (parameterValue family j) (g₀ w)).Q ≅ Q)

variable (B : ProductBounds (hs := hs) W L g hg D)

include B gluing he hu hi ht in
def ProductBounds.properFamily : ProperFamily (B₀).quotient :=
  properFamilyOfLocal (X := X) (Ω := Ω) (s := s) (δ := δ) (hs := hs)
    (a := a) (χ := χ) (h := h) (P := P) (E := E) (q := q) (O := O) (rs := rs)
    (x := x) (N := N) (Y := Y) W L g hg D gluing he hu hi ht B.corrections B.bounds
    B.realize B.reduce B.base B.proper B.family B.covers

variable [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]

/-- Properness of the residual quotient before comparison with the Hitchin fibre. -/
theorem properDM (hg : IsMonHom g)
    (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O
      (W.residualProduct N Y L g hg) (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
    (B : ProductBounds (hs := hs) W L g hg D)
    (A : (W.residualProduct N Y L g hg).ShiftQuotient)
    (gluing : ∀ l : L₀, Nonempty (W.unframedPoint (D.project l ≫ g) ≅ g₀ l))
    (he : E.IsGerbePresentation O) (hu : χ.left ⁻¹ᵁ rs ≤ O)
    (hi : Set.range ((away X R₀ s hs).hom ≫ a.left) ⊆ rs)
    (ht : PunctureSections X R₀ s δ a J) :
    IsDeligneMumford (W.residualProduct N Y L g hg).quotient ∧
    IsProperStack (W.residualProduct N Y L g hg).quotient := by
  let U := ProductBounds.properFamily W L g hg D gluing he hu hi ht B
  have h₁ := @affineFrames k _ X Ω _ _ C a J _ _ x W N Y L g hg
  have h₂ := @smoothFrames k _ X Ω _ _ C a J _ x W N Y L g hg
  have h₃ : IsSeparated (W.residualProduct N Y L g hg).framed.X.hom := fieldSeparated Ω W.group.toGrp
  have h₄ : LocallyOfFiniteType (W.residualProduct N Y L g hg).framed.X.hom :=
    inferInstanceAs (LocallyOfFiniteType W.group.X.hom)
  exact @ResidualProduct.ShiftQuotient.properDM Ω _ _ (W.residualProduct N Y L g hg) A
    (inferInstanceAs (IsAffineHom N.X.hom)) h₁ (inferInstanceAs (Smooth N.X.hom)) h₂
    (inferInstanceAs (IsSeparated Y.hom)) h₃ (inferInstanceAs (LocallyOfFiniteType Y.hom)) h₄ U

local notation "M₀" => higgsFiberStack X a χ h

attribute [local instance] smoothLocal affineLocal smoothFrames affineFrames

/-- Gluing compatible with the loop presentation on geometric objects and
arrows gives the topological comparison under the two geometric criteria. -/
theorem product_homeomorphism (hg : IsMonHom g)
    (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O
      (W.residualProduct N Y L g hg) (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
    (B : ProductBounds (hs := hs) W L g hg D)
    (A : (W.residualProduct N Y L g hg).ShiftQuotient)
    (gluing : ∀ l : L₀, Nonempty (W.unframedPoint (D.project l ≫ g) ≅ g₀ l))
    (he : E.IsGerbePresentation O) (hu : χ.left ⁻¹ᵁ rs ≤ O)
    (hi : Set.range ((away X R₀ s hs).hom ≫ a.left) ⊆ rs)
    (ht : PunctureSections X R₀ s δ a J)
    (ζ : GluingMap (M := M₀)
      (D.quotientPoints (W.residualFrameModel N Y L g hg) gluing he hu hi ht)
      (higgsFiberAtParameter X a χ h))
    (md : IsDeligneMumford M₀) (ms : IsSeparatedStack M₀) (mt : LocallyOfFiniteTypeStack M₀) :
    IsDeligneMumford (W.residualProduct N Y L g hg).quotient ∧
    IsProperStack (W.residualProduct N Y L g hg).quotient ∧
    IsHomeomorph (pointsMap ζ.map) ∧ IsProperStack M₀ := by
  have hP := properDM W L g hg D B A gluing he hu hi ht
  exact topologicalComparison (K := Ω) (F := (W.residualProduct N Y L g hg).quotient) (M := M₀)
    _ _ ζ hP md ms mt

end LoopQuotient
end Langlands.Ngo.Hitchin.DiscProduct

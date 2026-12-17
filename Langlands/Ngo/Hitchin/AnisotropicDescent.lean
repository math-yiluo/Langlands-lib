import Langlands.Ngo.Hitchin.PointedCentralizerComparison
import Langlands.Ngo.Hitchin.PointedPicardSheaves
import Langlands.Ngo.Hitchin.NeutralStalkTransport

/-!
# The anisotropic open from the geometric Picard formulas

Ngô §6.1, first paragraph. Work with the original regular base and
take all marks after an integral surjective change of ground scheme
to the spectrum of an algebraically closed field.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology

universe u v w d e

namespace Langlands.Ngo.Hitchin

/-- The geometric input for the two Picard models at one fixed mark,
with the cocharacter formulas of §4.10.3 at the given subgroup labels. -/
def PointedPicardFormulas {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)
    (P : Over X.left) (r : B ⟶ P.left) (J J' : CommGroupScheme C.left)
    [Smooth J.X.hom] [Smooth J'.X.hom]
    {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
    (R : RootDatum I M N) {G : Type d} [Group G] (ρ : Representation ℤ G N)
    {K : Type e} [Field K] (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
    (p : (pointedSpace X rs a π x).left → Subgroup G × Subgroup G) : Prop :=
  let S := pointedSpace X rs a π x
  let c := pointedParameter X rs a π x
  let z := fixedMark X x S
  let b := pointedToralLift X rs a π x
  let w := S.hom ≫ r
  ∃ (D : PicardModel X rs π P c z b w R J) (D' : PicardModel X rs π P c z b w R J'),
    HasDualImage (A := S) p D'.q (fun Q =>
      (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ))) ∧
    HasDualImage (A := S) p D.q (componentDualPoints ρ W₀)

/-- The original regular base carries a unique anisotropic open.
On every geometric pointed chart its restriction is given by vanishing
monodromy invariants. -/
def AnisotropicDescentStatement : Prop :=
  ∀ (B₀ : Scheme.{u}) (X₀ : Over B₀) [Smooth X₀.hom] (A₀ : Over B₀) (C₀ : Over X₀.left)
    (rs₀ : C₀.left.Opens) (a₀ : Parameter X₀ C₀ A₀) (J₀ J₀' : CommGroupScheme C₀.left),
    let D := regularBase X₀ rs₀ a₀
    let c₀ := regularParameter X₀ rs₀ a₀
    (∀ (L : Type u) [Field L] [IsAlgClosed L] (s : Spec (CommRingCat.of L) ⟶ D.left),
      Anisotropic (testCurve X₀ D (Over.mk s)) (testCentralizer X₀ J₀ c₀ (Over.mk s)) ↔
        Finite (componentsAt X₀ J₀' c₀ s)) →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (b : Spec (CommRingCat.of k) ⟶ B₀)
      [IsIntegralHom b] [Surjective b] (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
      (q : X.left ⟶ X₀.left) (h : IsPullback q X.hom X₀.hom b)
      (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom]
      (f : (Over.map b).obj A ⟶ A₀), IsPullback f.left A.hom A₀.hom b →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let C := (Over.pullback q).obj C₀
    let p : C.left ⟶ C₀.left := Limits.pullback.fst C₀.hom q
    let rs := p ⁻¹ᵁ rs₀
    let a := changedParameter h f a₀
    ∀ (T : Over X.left) (π : T ⟶ C) [Surjective π.left] [Etale (π.left ∣_ rs)]
      (P : Over X.left) [Etale P.hom]
      (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
      [IsAffineHom J.X.hom] (ι : J'.toGrp ⟶ J.toGrp), IsRelativeIdentityComponent J.toGrp ι →
    (J' ≅ (CommGroupScheme.baseChange p).obj J₀') →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      [Module.Free ℤ N] [Module.Finite ℤ N] (R : RootDatum I M N)
      (G : Type d) [Group G] [Finite G] (ρ : Representation ℤ G N)
      (K : Type e) [Field K] [IsAlgClosed K] [CharZero K]
      (W₀ : (Multiplicative N →* Kˣ) → Subgroup G),
    let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
    ∀ (S : ∀ x : Mark, FrontierStratification (pointedSpace X rs a π x).left)
      (F : ∀ x : Mark, (S x).Index → Subgroup G × Subgroup G),
      (∀ x : Mark, Monotone (F x)) →
      (∀ x : Mark, ∃ r : Spec (CommRingCat.of k) ⟶ P.left, r ≫ P.hom = x.left ∧
        PointedPicardFormulas X rs a π x P r J J' R ρ W₀ (F x ∘ (S x).label)) →
    letI := latticeAction ρ
    (∃! U : D.left.Opens, IsAnisotropicOpen X₀ J₀ c₀ U) ∧
    ∃ r : (regularBase X rs a).left ⟶ D.left,
      IsPullback r (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left f.left ∧
      IsIntegralHom r ∧ Surjective r ∧
      ∀ U : D.left.Opens, IsAnisotropicOpen X₀ J₀ c₀ U →
        ∀ x : Mark, RestrictsToIndices (S x) {i | VanishingInvariants N (F x i)}
          (pointedAnisotropicOpen X rs a π (fixedMark X x A) (r ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin

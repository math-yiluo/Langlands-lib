import Langlands.Ngo.Hitchin.DiscQuotient

/-! # The diagonal relation on objects of the disc product -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ArrowPresentation

variable {S T : Type (u+1)} [Category.{u} S] [Category.{u} T] [IsGroupoid T]
  {p : S ⥤ T} (b : ArrowPresentation p)

/-- A representative arrow exists exactly when the images are isomorphic. -/
theorem nonempty_iff (x y : S) : Nonempty (b.Arrow x y) ↔ Nonempty (p.obj x ≅ p.obj y) :=
  ⟨fun ⟨h⟩ => ⟨asIso (b.realize x y h)⟩, fun ⟨i⟩ => ⟨(b.realize x y).symm i.hom⟩⟩

/-- Orbits described by existence of a presented arrow. -/
def orbits : Setoid S where
  r x y := Nonempty (b.Arrow x y)
  iseqv := by
    constructor
    · exact fun x => (b.nonempty_iff x x).mpr ⟨Iso.refl _⟩
    · intro x y h
      obtain ⟨i⟩ := (b.nonempty_iff x y).mp h
      exact (b.nonempty_iff y x).mpr ⟨i.symm⟩
    · intro x y z h k
      obtain ⟨i⟩ := (b.nonempty_iff x y).mp h
      obtain ⟨j⟩ := (b.nonempty_iff y z).mp k
      exact (b.nonempty_iff x z).mpr ⟨i ≪≫ j⟩

/-- The original object map gives a bijection on the orbit quotient when
it reaches every object up to isomorphism. -/
def orbitEquiv [p.EssSurj] : Quotient b.orbits ≃ Quotient (isIsomorphicSetoid T) :=
  Equiv.ofBijective (Quotient.map p.obj (fun x y h => (b.nonempty_iff x y).mp h)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact fun h => Quotient.sound ((b.nonempty_iff x y).mpr
        (Quotient.exact (s := isIsomorphicSetoid T) h))
    · intro x
      induction x using Quotient.inductionOn with | _ x =>
      exact ⟨Quotient.mk _ (p.objPreimage x), Quotient.sound ⟨p.objObjPreimageIso x⟩⟩)

end ArrowPresentation

section

variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X] [IsAffineHom H.X.hom]
  [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

theorem compare_difference_iff (B B' R : FppfTorsor H) :
    Nonempty (R ≅ (tensorTorsors B'.inverse B).Q) ↔ Nonempty ((tensorTorsors B' R).Q ≅ B) := by
  let d := tensorEquivalence B'
  change Nonempty (R ≅ d.inverse.obj B) ↔ Nonempty (d.functor.obj R ≅ B)
  exact ⟨fun ⟨i⟩ => ⟨d.functor.mapIso i ≪≫ d.counitIso.app B⟩,
    fun ⟨i⟩ => ⟨d.unitIso.app R ≪≫ d.inverse.mapIso i⟩⟩

end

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

variable (F : PairFrames X R s δ hs a χ h P E)
  (M N : PairFactors X R s δ hs a χ h P) (B B' : Picard X J a)

omit [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] in
private theorem product_iff (T : Picard X J a) :
    Nonempty (T ≅ (HiggsFiber.productTorsor B'.inverse B).Q) ↔
      Nonempty ((HiggsFiber.productTorsor B' T).Q ≅ B) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (CategoryTheory.Limits.pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (CategoryTheory.Limits.pullback.snd J.X.hom a.left))
  exact compare_difference_iff B B' T

local notation "z₀" => diagonal X R s δ hs a χ h P E F
local notation "w₀" => localAction X R s δ hs a χ h P E F
local notation "g₀" => glueTorsors X R s δ hs a J

set_option maxHeartbeats 3500000 in
/-- One tuple simultaneously translates the pair modifications forward and
accounts for the inverse change of the global Picard factor. -/
theorem diagonal_orbits_iff : (z₀).orbits.r (M, B) (N, B') ↔
    ∃ L : PicardFactors X R s δ hs a J,
      Nonempty ((HiggsFiber.productTorsor B' ((g₀).obj L)).Q ≅ B) ∧
      Nonempty ((w₀).obj (L, M) ⟶ N) := by
  let D := HiggsFiber.productTorsor B'.inverse B
  change Nonempty (LocalArrows X R s δ hs a χ h P E F M N B B' D) ↔ _
  constructor
  · rintro ⟨c⟩
    obtain ⟨p, _⟩ := Quotient.exists_rep c
    exact ⟨p.source.mods, (product_iff X R a B B' _).mp ⟨p.source.compare⟩, ⟨p.arrow⟩⟩
  · rintro ⟨L, hL, ⟨u⟩⟩
    obtain ⟨i⟩ := (product_iff X R a B B' _).mpr hL
    exact ⟨Quotient.mk _ ⟨⟨L, i⟩, u⟩⟩

end Langlands.Ngo.Hitchin.DiscProduct

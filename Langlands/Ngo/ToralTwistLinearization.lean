import Langlands.Ngo.KostantCoordinates
import Langlands.Ngo.ToralTwistDilation
import Langlands.Ngo.ToralIso
import Langlands.Ngo.Hitchin.DilationOfGm
import Langlands.Ngo.Hitchin.CoefficientFamily

/-! # Weighted linearization of the twisted characteristic base -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj

universe u v w z

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {δ : ToralDilation k P} (E : A.Dilation δ)

/-- Under the datum identification, the automorphisms preserve the simple roots. -/
def PreservesPinningBase (a : D →* P.Aut) : Prop :=
  ∀ (d : D) (i : p.rootIndex), i ∈ p.base.support ↔
    e.indexEquiv.symm ((a d).indexEquiv (e.indexEquiv i)) ∈ p.base.support

namespace ToralTwist

section Chart

variable (A) (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
  {C : Type u} [CommRing C] [Algebra k C] (b : Spec (CommRingCat.of C) ⟶ S)
  (hb : b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C)))
  (s : ρ.F.obj (op (Over.mk b)))

private def affineTestIso : (Over.map f).obj (Over.mk b) ≅
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hb.symm)

/-- The split Kostant point transported to the quotient in the chosen frame. -/
def kostantChartPoint (v : KostantTuple p C) : Over.mk b ⟶ A.base.bundle :=
  A.base.chart s ((Over.mapPullbackAdj f).homEquiv _ _
    ((affineTestIso b hb).hom ≫ kostantPoint p χ v ≫ (toralBaseIso k e).inv))

theorem kostantChartPoint_bijective {δ₀ : ToralDilation k p.rootDatum}
    (h : IsKostantCoordinates p χ δ₀) :
    Function.Bijective (A.kostantChartPoint p e χ b hb s) := by
  exact (A.base.chart s).bijective.comp (((Over.mapPullbackAdj f).homEquiv _ _).bijective.comp
    ((Iso.homCongr (affineTestIso b hb).symm (toralBaseIso k e).symm).bijective.comp (h C).1))

end Chart

/-- The pullback of one graded summand becomes free in a frame. -/
abbrev GradedFrame (M : S.Modules) (T : Over S) (n : ℕ) :=
  (AlgebraicGeometry.Scheme.Modules.pullback T.hom).obj M ≅
    SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin n))

/-- The basis section indexed by `i` in a specified trivialization. -/
def GradedFrame.vector {M : S.Modules} {T : Over S} {n : ℕ} (r : GradedFrame M T n)
    (i : Fin n) : PulledSection M T :=
  r.inv.app ⊤ ((SheafOfModules.freeSection (R := T.left.ringCatSheaf)
    (ULift.up.{u} i)).val (op ⊤))

/-- Weighted coordinates that recover the graded split bases in the outer charts. -/
structure Linearization where
  modules : KostantDegree p → S.Modules
  linear : Hitchin.WeightedLinearization (Hitchin.Dilation.ofGm E.baseAction) modules
    (kostantWeight p)
  rank_eq : linear.rank = kostantRank p
  frame {T : Over S} : ρ.F.obj (op T) → ∀ j, GradedFrame (modules j) T (kostantRank p j)
  characteristic : Lie.vectorScheme G ⟶ toralBase k p.rootDatum
  isCharacteristic : IsCharacteristicMap p characteristic
  coordinates {T : Over S} (t : ρ.F.obj (op T)) {C : Type u} [CommRing C] [Algebra k C]
    (b : Spec (CommRingCat.of C) ⟶ S) (hb : b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C)))
    (g : Over.mk b ⟶ T) (v : KostantTuple p C) (j : KostantDegree p) :
    linear.equiv (Over.mk b)
      (A.kostantChartPoint p e characteristic b hb (ρ.F.map g.op t) v) j =
      ∑ i, (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i) •
        PulledSection.map (modules j) g ((frame t j).vector i)

variable {p e E}

theorem Linearization.etaleSplit (L : Linearization p e E)
    {U : Scheme.{u}} (q : U ⟶ S) [IsFinite q] [Etale q] [Surjective q]
    (s : ρ.F.obj (op (Over.mk q))) : Hitchin.EtaleSplit L.modules L.linear.rank := by
  rw [L.rank_eq]
  exact ⟨U, q, inferInstance, inferInstance, inferInstance, fun j => ⟨L.frame s j⟩⟩

theorem Linearization.hasSplitPresentation (L : Linearization p e E)
    {U : Scheme.{u}} (q : U ⟶ S) [IsFinite q] [Etale q] [Surjective q]
    (s : ρ.F.obj (op (Over.mk q))) (h : Hitchin.WeightedTwistStatement.{u}) (B : LineBundle S)
    (T : Hitchin.LineTwist (Hitchin.Dilation.ofGm E.baseAction) B) :
    Hitchin.HasSplitPresentation B T.bundle :=
  L.linear.hasSplitPresentation h (L.etaleSplit q s) B T

end ToralTwist

/-- The graded principal centralizer supplies weighted linear coordinates after
twisting by any action preserving the chosen base of the root datum. -/
def ToralTwistLinearizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
      {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
      {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
      {ρ : EtaleRightTorsor S D} {a : D →* P.Aut}, PreservesPinningBase p e a →
      ∀ {A : ToralTwist f ρ a} {δ : ToralDilation k P} (E : A.Dilation δ),
        Nonempty (ToralTwist.Linearization p e E)

theorem ToralTwistLinearizationStatement.hasWeightedLinearization
    (h : ToralTwistLinearizationStatement.{u,v,w,z}) (hg : GoodCharacteristic k p.base)
    (ha : PreservesPinningBase p e a) :
    Hitchin.HasWeightedLinearization (Hitchin.Dilation.ofGm E.baseAction) := by
  obtain ⟨L⟩ := h k G p hg e ha E
  exact ⟨KostantDegree p, L.modules, kostantWeight p, ⟨L.linear⟩⟩

end Langlands.Ngo

import Langlands.Ngo.Nonstandard.PairedUnitsProof
import Langlands.Ngo.Nonstandard.ToralDescentProof
import Langlands.Ngo.Nonstandard.ToralTwistEquivarianceProof
import Langlands.Ngo.Hitchin.PairedTwist
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.Hitchin.CameralNormalization

/-! # The common generically regular Hitchin base of a pair -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard
open Hitchin
universe u v i j y z

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

/-- The two toral twists on the same curve, with the rational pairing and
scalar actions for the line twist. -/
structure PairedCoefficients where
  A : BasedDatum.{i,u,y}
  B : BasedDatum.{j,u,z}
  ψ : Isogeny A B
  good : GoodResidueCharacteristic ψ k
  G : Type v
  [group : Group G]
  ρ : EtaleRightTorsor X.left G
  a : G →* A.datum.Aut
  b : G →* B.datum.Aut
  together : ∀ d, ψ.ActsTogether (a d) (b d)
  M : ToralTwist X.hom ρ a
  N : ToralTwist X.hom ρ b
  g : M.space.bundle ≅ N.space.bundle
  h : M.base.bundle ≅ N.base.bundle
  paired : IsPairedTwistIso ψ M N g h
  δ : ToralDilation k A.datum
  ε : ToralDilation k B.datum
  L : M.Dilation δ
  R : N.Dilation ε

namespace PairedCoefficients
attribute [local instance] group
variable {X} (P : PairedCoefficients.{u,v,i,j,y,z} X) (D : LineBundle X.left)

theorem equivariant :
    (Dilation.ofGm P.L.spaceAction).Equivariant (.ofGm P.R.spaceAction) P.g.hom ∧
    (Dilation.ofGm P.L.baseAction).Equivariant (.ofGm P.R.baseAction) P.h.hom :=
  toralTwistEquivariance P.ψ P.M P.N (pairedUnits P.ψ k k P.good).2.1
    P.g P.h P.paired P.L P.R

theorem square_regular : P.g.hom ≫ P.N.cover = P.M.cover ≫ P.h.hom ∧
    P.h.hom.left ⁻¹ᵁ P.N.regular = P.M.regular := by
  obtain ⟨h₁, h₂, h⟩ := pairedUnits P.ψ k k P.good
  have H := (toralDescent P.ψ P.M P.N h₁ h₂ P.together).2 P.g P.h P.paired
  exact ⟨H.1, H.2 h⟩

/-- Comparison of the two Chevalley bundles after the same line twist. -/
def coeffIso : P.L.twistedBase D ≅ P.R.twistedBase D :=
  Dilation.Equivariant.mapIso (i := P.h) P.equivariant.2 (scalarTwist _ D) (scalarTwist _ D)

theorem coeffIso_regular : (P.coeffIso D).hom.left ⁻¹ᵁ P.R.twistedRegular D =
    P.L.twistedRegular D := by
  apply LineTwist.twistOpen_unique _ P.L.regular_stable
  intro Z e x
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, P.R.preimage_twistedRegular e]
  unfold coeffIso Dilation.Equivariant.mapIso
  dsimp only
  erw [Dilation.Equivariant.map_chart P.equivariant.2 (scalarTwist _ D) (scalarTwist _ D) e x, Over.comp_left, Scheme.Hom.comp_preimage,
    P.square_regular.2]

/-- The cover comparison over the whole family, including ramified fibres. -/
def cameralIso {S : Over (Spec (.of k))} (c : Parameter X (P.L.twistedBase D) S) :
    cameralCover X (P.L.twistedCover D) c ≅
      cameralCover X (P.R.twistedCover D) (c ≫ (P.coeffIso D).hom) :=
  pairedTwistedCameralIso X P.h P.g P.equivariant.2 P.equivariant.1
    P.L.cover_equivariant P.R.cover_equivariant P.square_regular.1.symm D c

variable {A B : Over (Spec (.of k))}
  (e : (schemeYoneda _).obj A ≅ base X (P.L.twistedBase D))
  (f : (schemeYoneda _).obj B ≅ base X (P.R.twistedBase D))

/-- Comparison of the representing schemes before taking any open. -/
def baseIso : A ≅ B := representedBaseIso X (P.coeffIso D) e f

theorem evaluation_baseIso : (Over.pullback X.hom).map (P.baseIso D e f).hom ≫ evaluation X f =
    evaluation X e ≫ (P.coeffIso D).hom := evaluation_representedBaseIso X _ e f

variable [Smooth X.hom]

theorem baseIso_regular : (P.baseIso D e f).hom.left ⁻¹ᵁ
    genericallyRegular X (P.R.twistedRegular D) (evaluation X f) =
    genericallyRegular X (P.L.twistedRegular D) (evaluation X e) := by
  rw [← genericallyRegular_pullback, P.evaluation_baseIso]
  unfold genericallyRegular regularOpen
  simp only [Over.comp_left, Scheme.Hom.comp_preimage, P.coeffIso_regular]

/-- The common open of generically regular parameters over the original field. -/
def regularIso : regularBase X (P.L.twistedRegular D) (evaluation X e) ≅
    regularBase X (P.R.twistedRegular D) (evaluation X f) := by
  let U := genericallyRegular X (P.R.twistedRegular D) (evaluation X f)
  let i := P.baseIso D e f
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  let j := asIso (i.hom.left ∣_ U)
  refine Over.isoMk (A.left.isoOfEq (P.baseIso_regular D e f).symm ≪≫ j) ?_
  change ((A.left.isoOfEq (P.baseIso_regular D e f).symm).hom ≫ (i.hom.left ∣_ U)) ≫
    U.ι ≫ B.hom = _
  rw [Category.assoc, morphismRestrict_ι_assoc, i.hom.w]
  exact A.left.isoOfEq_hom_ι_assoc _ _

theorem regularIso_inclusion : (P.regularIso D e f).hom ≫
    regularInclusion X (P.R.twistedRegular D) (evaluation X f) =
    regularInclusion X (P.L.twistedRegular D) (evaluation X e) ≫ (P.baseIso D e f).hom := by
  let U := genericallyRegular X (P.R.twistedRegular D) (evaluation X f)
  apply Over.OverMorphism.ext
  change ((A.left.isoOfEq (P.baseIso_regular D e f).symm).hom ≫
     ((P.baseIso D e f).hom.left ∣_ U)) ≫ U.ι = _
  rw [Category.assoc, morphismRestrict_ι]
  exact A.left.isoOfEq_hom_ι_assoc _ _

theorem regularIso_parameter : (Over.pullback X.hom).map (P.regularIso D e f).hom ≫
    regularParameter X (P.R.twistedRegular D) (evaluation X f) =
    regularParameter X (P.L.twistedRegular D) (evaluation X e) ≫ (P.coeffIso D).hom := by
  rw [regularParameter, regularParameter, ← Category.assoc, ← Functor.map_comp,
    P.regularIso_inclusion, Functor.map_comp, Category.assoc, P.evaluation_baseIso, Category.assoc]

end PairedCoefficients
end Langlands.Ngo.Nonstandard

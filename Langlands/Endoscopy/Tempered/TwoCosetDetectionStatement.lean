import Langlands.Endoscopy.Tempered.TableWeakStatement
import Langlands.Endoscopy.Tempered.TwoPieceInductionStatement

/-! # The packet operator when the parabolic lies in the identity component -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction MeasureTheory HarmonicAnalysis Whittaker

universe u v w i g r o a l q

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

abbrev residualOcc := (P.B.packet P.p.residual).Occ
abbrev parabolic := (P.R.model P.p).P
abbrev inducingAt (b : P.residualOcc) :=
  P.R.linear.inducing P.p ((P.B.packet P.p.residual).toSupport b)
abbrev pairedAt (b : P.residualOcc) := P.R.op P.p P.z ((P.B.packet P.p.residual).toSupport b)

/-- Include the half modulus in the action before restricting. -/
abbrev twistAt (b : P.residualOcc) :=
  twist (P.R.model P.p).half.toMonoidHom ((P.inducingAt b).comp (P.R.model P.p).project)

abbrev piece (b : P.residualOcc) := smoothInduced (P.parabolic.comap P.H.subtype)
  (openSubgroupInducingRepresentation P.parabolic (P.B.group P.x).identity (P.twistAt b))

/-- Evaluate the normalized map before applying the paired Levi equivalence. -/
abbrev translated (b : P.residualOcc) (F : SmoothFunctions P.parabolic (P.twistAt b))
    (x : (P.B.group P.x).X) :=
  eval P.parabolic (twist (P.R.model P.p).half.toMonoidHom
    (((P.inducingAt b).comp (P.R.lift P.p P.z.toWeyl).act.symm.toMonoidHom).comp
      (P.R.model P.p).project)) ((P.pairedAt b).normalized F) x

/-- Restriction of the normalized map on zero extensions and support of its output. -/
def OnSections (b : P.residualOcc) (T : (P.piece b).IntertwiningMap (P.piece b)) : Prop :=
  ∀ j : SectionIntertwiner P.parabolic (P.B.group P.x).identity (P.twistAt b),
    ExtendsInductionByZero P.parabolic (P.B.group P.x).identity (P.twistAt b) j →
    ∀ F, (∀ h : P.H, (P.pairedAt b).extension (P.translated b (j F) h) =
      eval _ _ (T F) h) ∧ ∀ x, x ∉ P.H → P.translated b (j F) x = 0

set_option maxHeartbeats 850000 in
/-- Local data at an even orthogonal place with a connected lift and a
parabolic contained in the identity component. -/
structure TwoCoset where
  even : P.B.C.kind (P.B.P P.x).group = .evenO
  inside : P.parabolic ≤ P.H
  lift : (P.R.lift P.p P.z.toWeyl).rep ∈ P.H
  ε : (P.B.group P.x).X
  outside : ε ∉ P.H
  square : ε * ε = 1
  cover : ∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = ε * h
  conj : ∀ h : P.H, (h : (P.B.group P.x).X) * ε = ε * (P.c h : (P.B.group P.x).X)
  preserves : MeasurePreserving P.c P.haar P.haar
  T : ∀ b, (P.piece b).IntertwiningMap (P.piece b)
  sections : ∀ b, P.OnSections b (T b)
  adm : ∀ b, IsAdmissible (P.piece b)
  split : ∀ b, Splitting.{g,max g r,l,q} (P.piece b)
  U : Subgroup P.H
  χ : U →* ℂˣ
  d : U ≃* U
  stable : ∀ u : U, P.c u = (d u : P.H)
  fixes : ∀ u : U, χ (d u) = χ u
  b₀ : P.residualOcc
  line : Module.finrank ℂ (functionals U χ (P.piece b₀)) = 1
  unique : ∀ b, b ≠ b₀ → ¬ Nontrivial (functionals U χ (P.piece b))
  surj : Function.Surjective (P.pairedAt b₀).selfMap

end TablePlace

/-- The two cosets cancel the index. An invariant test detects the resulting sum. -/
def TwoCosetDetectionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    (D : P.TwoCoset.{u,v,w,i,g,r,o,a,l,q}),
    (∀ f, P.R.value P.p P.z (P.extend (outerAverage P.c f)) = P.R.value P.p P.z (P.extend f) ∧
      P.R.value P.p P.z (P.extend f) = operatorSum P.haar P.piece D.adm D.T (outerAverage P.c f)) ∧
    ∃ f, outerAverage P.c f = f ∧ P.R.value P.p P.z (P.extend f) ≠ 0

end Langlands.Endoscopy.Tempered

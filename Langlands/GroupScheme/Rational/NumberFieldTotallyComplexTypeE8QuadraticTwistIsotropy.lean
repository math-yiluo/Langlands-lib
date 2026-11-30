import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CyclicReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeEQuadraticSplitIsotropy
import Langlands.GroupScheme.Rational.TypeE6InnerQuadraticTwistIsotropy
import Langlands.GroupScheme.Rational.QuasiSplitTypeE8Splitting
import Langlands.GroupScheme.LinearKernelTowerSection
import Langlands.LinearAlgebra.FiniteCartanExceptionalColumns

/-! # Isotropy of quadratic twists of type `E₈` over totally complex number fields

This module states and proves `NotAnisotropicClosedGmStatement`: a group scheme over a field
that is not anisotropic contains a closed copy of `𝔾_m`. It then proves
`NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement`: over a totally complex
number field, a twist of a quasi-split simply connected group of type `E₈` by a cocycle on a
quadratic Galois cover, acting by conjugation, contains a closed copy of `𝔾_m`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.LinearAlgebra.FiniteCartanMatrix

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A group scheme over a field that is not anisotropic, that is, of nonzero split rank,
contains a closed copy of `𝔾_m`. -/
def NotAnisotropicClosedGmStatement : Prop :=
  ∀ (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k))),
    ¬ IsAnisotropic H →
      ∃ μ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H, IsClosedSubgroup μ

/-- A group scheme over a field that is not anisotropic contains a closed copy of `𝔾_m`:
a coordinate line of a nontrivial closed split torus. -/
theorem exists_isClosedSubgroup_gm_of_not_isAnisotropic {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : ¬ IsAnisotropic H) :
    ∃ μ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H, IsClosedSubgroup μ := by
  classical
  by_contra hno
  apply hH
  refine isAnisotropic_iff.mpr fun I _ i hi => ⟨fun a => hno ?_⟩
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  have hsec : CommGroupScheme.groupHom (splitTorus.single (Spec (CommRingCat.of k)) I a) ≫
      CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of k)) I a) =
        𝟙 (Gm (Spec (CommRingCat.of k))).toGrp := by
    have h := splitTorus.single_comp_proj (Spec (CommRingCat.of k)) I a a
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at h
    exact congrArg CommGroupScheme.groupHom h
  exact ⟨_, (LinearKernelTower.isClosedSubgroup_of_section _ _ hsec).comp hi⟩

/-- Proof of `NotAnisotropicClosedGmStatement`. -/
theorem notAnisotropicClosedGm : NotAnisotropicClosedGmStatement.{u} :=
  fun _ _ _ hH => exists_isClosedSubgroup_gm_of_not_isAnisotropic hH

/-- Over a totally complex number field, a twist of a quasi-split simply connected group of
type `E₈` by a conjugation cocycle on a quadratic Galois cover contains a closed copy of
`𝔾_m`. -/
theorem numberFieldTotallyComplexTypeE8QuadraticTwistIsotropy :
    NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement.{u} := by
  intro K _ _ hK G _ _ d e hsc hcart hqs L _ _ _ _ hL ξ H φ hHa hφ
  let : IsAffineHom H.X.hom := hHa
  let j := φ.toBaseChangeIso
  have hscH : IsSimplyConnected H := (isSimplyConnected_fieldExtension_iff (K := L) H).mp
    (IsSimplyConnected.of_iso j.symm (isSimplyConnectedFieldExtension K L G hsc))
  let : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
  obtain ⟨dH⟩ := titsIndexExistence K H hscH.isSemisimple
  obtain ⟨eH, hEH, -⟩ := φ.exists_inner_numbering_of_conjugation d dH e (CartanMatrix.E 8) hcart
    (d.starIsTrivial_of_cartan_rigid e hcart CartanENumbering.rigid_eight) ξ hφ
  obtain ⟨S, s, hS, hs⟩ := quasiSplitTypeE8Splitting K G d e hsc hcart hqs
  let b := algebraBaseMap K L
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  let SL := (CommGroupScheme.baseChange b).obj S
  let r : SL.toGrp ⟶ (GroupScheme.baseChange b).obj G := (GroupScheme.baseChange b).map s
  have hsplitH : HasSplitMaximalTorus ((GroupScheme.baseChange b).obj H) := by
    have hmax : IsMaximalTorus r :=
      (maximalTorusBaseChange K L G S s hs.1 hs.2.1).mp hs
    have hmax' : IsMaximalTorus (T := SL) (r ≫ j.hom) := hmax.comp_iso j
    exact ⟨SL, r ≫ j.hom, hS.baseChange b, hmax'⟩
  exact exists_isClosedSubgroup_gm_of_not_isAnisotropic
    (numberFieldTotallyComplexTypeEQuadraticSplitIsotropy K L hK hL H dH 8 eH (by norm_num)
      hscH hEH hsplitH)

end Langlands.GroupScheme

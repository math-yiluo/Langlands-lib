import Langlands.Correspondence.Laumon.ClosedSupportSmoothPullback
import Langlands.Correspondence.Laumon.ConstantSupportedClass
import Langlands.Correspondence.Laumon.UnitEndomorphismPullback
import WeilConjectures.SmoothPurity.UpperShriekBaseChangePasting

/-!
# Detecting a supported class by restriction to a section

For two pullbacks with a common closed support, a section of the ambient
maps gives a test for equality. Smooth base change for one of the pullbacks
and horizontal pasting make the exchange along the section invertible.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {I J X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType I.hom] [QuasiCompact I.hom] [IsSeparated I.hom]
  [LocallyOfFiniteType J.hom] [QuasiCompact J.hom] [IsSeparated J.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {i : I ⟶ X} {j : J ⟶ Y} {r : J ⟶ I} {s : X ⟶ Y} {t : I ⟶ J}
  {g h : Y ⟶ X}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])

set_option backward.isDefEq.respectTransparency false in
/-- The property that exceptional exchange is invertible is invariant under an
isomorphism of the coefficient. -/
lemma isIso_upperShriekBaseChange_of_coefficient_iso (sq : IsPullback t i j s)
    {M N : D[Y]} (e : M ≅ N) [IsIso (upperShriekBaseChange ℓ sq M)] :
    IsIso (upperShriekBaseChange ℓ sq N) := by
  have hn := (upperShriekBaseChangeNatTrans ℓ sq).naturality e.hom
  simp only [Functor.comp_map, ← upperShriekBaseChange_eq_upperShriekBaseChangeNatTrans_app] at hn
  have hinv : IsIso (L[t].map (E[j].map e.hom)) := inferInstance
  have hcomp : IsIso (L[t].map (E[j].map e.hom) ≫ upperShriekBaseChange ℓ sq N) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left (L[t].map (E[j].map e.hom)) (upperShriekBaseChange ℓ sq N)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If two maps with the same closed zero fibre admit a common section whose
image meets that fibre, their pullbacks of the class of that fibre agree.
One of the maps is smooth, and the zero fibre upstairs is preirreducible. -/
theorem supportedClassPullbackFromPoint_eq_of_section
    (sqg : IsPullback r j i g) (sqh : IsPullback r j i h) (sqs : IsPullback t i j s)
    (ht : t ≫ r = 𝟙 I) (hg : s ≫ g = 𝟙 X) (hh : s ≫ h = 𝟙 X)
    [IsClosedImmersion i.left] [IsClosedImmersion j.left] [Smooth g.left]
    [Nonempty I.left] [PreirreducibleSpace J.left]
    (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (a : unit(I) ≅ E[i].obj (L[toPoint X].obj T))
    (z : R[i].obj unit(I) ⟶ L[toPoint X].obj T) :
    supportedClassPullbackFromPoint ℓ T sqg z = supportedClassPullbackFromPoint ℓ T sqh z := by
  let M := L[toPoint X].obj T
  let N := L[toPoint Y].obj T
  have := isIso_upperShriekBaseChange_of_closed_of_smooth ℓ sqg M
  have houter : IsIso (upperShriekBaseChange ℓ (sqs.paste_horiz sqg) M) := by
    rw [isIso_upperShriekBaseChange_iff_of_eq ℓ _ (IsPullback.of_id_fst (f := i)) ht hg M]
    exact isIso_upperShriekBaseChange_of_isOpenImmersion_right ℓ IsPullback.of_id_fst M
  have : IsIso (upperShriekBaseChange ℓ sqs (L[g].obj M)) :=
    isIso_upperShriekBaseChange_of_paste_horiz ℓ sqs sqg M houter
  have : IsIso (upperShriekBaseChange ℓ sqs N) :=
    isIso_upperShriekBaseChange_of_coefficient_iso ℓ sqs (upperStarFromPointIso ℓ T g)
  let b : unit(J) ≅ E[j].obj N :=
    Functor.Monoidal.εIso L[r] ≪≫ L[r].mapIso a ≪≫
      asIso (upperShriekBaseChange ℓ sqg M) ≪≫ E[j].mapIso (upperStarFromPointIso ℓ T g)
  have hdet := supportedClassPullback_injective ℓ sqs b
    (upperStar_map_injective_on_unit_of_preirreducible ℓ t)
  have hpb :
      supportedClassPullbackFromPoint ℓ T sqs (supportedClassPullbackFromPoint ℓ T sqg z) =
        supportedClassPullbackFromPoint ℓ T sqs (supportedClassPullbackFromPoint ℓ T sqh z) := by
    rw [supportedClassPullbackFromPoint_paste, supportedClassPullbackFromPoint_paste]
    exact supportedClassPullbackFromPoint_congr ℓ T _ _ rfl (hg.trans hh.symm) z
  simp only [supportedClassPullbackFromPoint_apply ℓ T sqs, cancel_mono] at hpb
  exact hdet hpb

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullbackFromPoint_eq_of_section

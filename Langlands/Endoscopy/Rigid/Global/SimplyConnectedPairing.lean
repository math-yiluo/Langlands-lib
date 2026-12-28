import Langlands.Endoscopy.Rigid.Global.CoherentRealization
import Langlands.Endoscopy.Rigid.Global.DiagonalPairing
import Langlands.Endoscopy.Rigid.Reductive.ScDefect

/-! # The simply connected correction in the rigid product formula

The pairing in Kaletha, *Global rigid inner forms*, Proposition 4.4.1, is
applied to the localization before pushing forward to the quasi-split group.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CoverDiagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup Reductive
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)

/-- The pair `Z_sc → G_sc` with quotient the given adjoint group. -/
def scPair : ReductiveObject F :=
  ⟨_, B.sc, B.adj, B.sc, B.sc, B.scCenter, B.scProjection, 𝟙 _, 𝟙 _⟩

open private self_cover from Langlands.Endoscopy.Rigid.Reductive.ScDefect

theorem scPair_valid (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] :
    B.scPair.IsValid K := by
  have hsc := B.cover.isSimplyConnectedCover.isSimplyConnected
  have hD : IsDerivedSubgroup (𝟙 B.sc) :=
    ⟨(derivedSubgroup_total_admissible B.sc).1,
      (SubgroupFunctor.range_id B.sc).trans (semisimplePerfect F B.sc hsc.isSemisimple).symm⟩
  exact ⟨hsc.isSemisimple.isConnectedReductive, B.quotient.isAdjoint.isSemisimple.isConnectedReductive,
    kernelι_mono _, B.isogeny.isCentral_kernelι, B.scCenter_finite,
    ⟨hsc.isSemisimple.isConnectedReductive, hD, self_cover hsc⟩,
    B.scProjection_surjective K, B.scProjection_kernel K⟩

variable [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {E : PExtension ιF} {W : LocalExtensions F} (hW : W.IsCanonical)
  (L : ∀ v, LocalizingMap v E (W v))
  (z : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) B.scCenter))

local notation "hc" => B.scPair_valid (AlgebraicClosure F)

/-- Local plus center for the simply connected pair. -/
abbrev ScPlusAt (v : Place F) := ReductiveDualPlus (completedReductivePair_valid B.scPair v hc)

/-- The multiplicative correction `⟨z_sc,v, ẏ'_v⟩`. -/
def correction (v : Place F) (y : B.ScPlusAt v) : ℂˣ :=
  placePairing hW hc v (schemeLocalization B.scCenter (L v) (RigidH1.mk E z)) y

theorem correction_one (v : Place F) : B.correction hW L z v 1 = 1 := rfl

theorem correction_mul (v : Place F) (y y' : B.ScPlusAt v) :
    B.correction hW L z v (y * y') = B.correction hW L z v y * B.correction hW L z v y' := rfl

theorem correction_unitLift (v : Place F) (y : B.ScPlusAt v) : B.correction hW L 1 v y = 1 := by
  have he : schemeLocalization B.scCenter (L v) (RigidH1.mk E 1) = localTrivial W B.scPair v := by
    apply congrArg (Rigid.RigidH1.mk (W v))
    apply Subtype.ext
    apply Subtype.ext
    funext w
    exact map_one (localizePoint ιF v B.sc)
  rw [correction, he, placePairing_trivial]

theorem correction_changeMap (L' : ∀ v, LocalizingMap v E (W v)) (v : Place F)
    (y : B.ScPlusAt v) : B.correction hW L z v y = B.correction hW L' z v y := by
  unfold correction
  apply congrArg (fun x : LocalRigidClasses W B.scPair v => placePairing hW hc v x y)
  exact congrArg forgetCentralQuotient (localizationModCenter_congr
    (schemeCoefficientMap ιF v B.scCenter)
    (bandConjugate_of_localBandH1Vanishes (localBandH1Vanishes v) (L v) (L' v)) z)

variable {I : ReductiveFamily E} (hi : I.Localizes)

include hi in
theorem correction_finite (y : ∀ v, B.ScPlusAt v) :
    {v | B.correction hW L z v (y v) ≠ 1}.Finite :=
  placePairing_finite hW hc (hi.pointedTotal hW hc L (RigidH1.mk E z)) y

include hi in
theorem correction_product (a : CompatibleChoices B.scPair.q) (s : ReductiveDualPlus hc) :
    (∏ᶠ v, B.correction hW L z v (diagonalPlus ιF hc a v s)) = 1 :=
  hi.pairing_product hW hc a L (RigidH1.mk E z) s

include hi in
/-- A common diagonal change of the local central lifts leaves the product unchanged. -/
theorem correction_mul_diagonal (a : CompatibleChoices B.scPair.q) (s : ReductiveDualPlus hc)
    (y : ∀ v, B.ScPlusAt v) :
    (∏ᶠ v, B.correction hW L z v (y v * diagonalPlus ιF hc a v s)) =
      ∏ᶠ v, B.correction hW L z v (y v) := by
  simp only [correction_mul]
  rw [finprod_mul_distrib (B.correction_finite hW L z hi y)
    (B.correction_finite hW L z hi (fun v => diagonalPlus ιF hc a v s)),
    B.correction_product hW L z hi a s, mul_one]

end Langlands.Endoscopy.Rigid.Global.CoverDiagram

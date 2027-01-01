import Langlands.Representation.Aubert.General.RationalAubertRankAdjunction
import Langlands.Representation.Aubert.General.RationalOppositeCellUnit
import Langlands.Representation.Aubert.General.ContragredientJacquetTransport
import Langlands.Representation.Aubert.General.RationalFaceComparison

/-! # Integral duality for the two normalized inductions in rational Levi coordinates -/

noncomputable section
open scoped Classical CategoryTheory.MonObj NNReal
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep FaceStage
open Langlands.AlgebraicGeometry.PointTopology

section Chart
variable {H B : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {P M U : Subgroup H} (d : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set H))
  (b : B ≃ₜ* M)
  (C : (normalizedInductionFunctor.{u,max (u+1) v} d hc).op ⋙ contragredientFunctor ≅
    contragredientFunctor ⋙ normalizedInductionFunctor.{u,max (u+1) v} d hc)

/-- Transfer induction duality to a chart for the inducing group. -/
def inductionDualInChart :
    (coarseInduction.{u,max (u+1) v} d hc b).op ⋙ contragredientFunctor ≅
      contragredientFunctor ⋙ coarseInduction.{u,max (u+1) v} d hc b :=
  Functor.associator (pullbackFunctor b.symm).op
      (normalizedInductionFunctor.{u,max (u+1) v} d hc).op contragredientFunctor ≪≫
    Functor.isoWhiskerLeft (pullbackFunctor b.symm).op C ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (contragredientPullbackNatIso b.symm)
      (normalizedInductionFunctor d hc) ≪≫ Functor.associator _ _ _

/-- On each representation one applies the given duality, then identifies the
pulled-back dual by keeping its linear functional. -/
theorem inductionDualInChart_hom_app (A : SmoothRep.{0,u,max (u+1) v} ℂ B) :
    (inductionDualInChart d hc b C).hom.app (Opposite.op A) =
      C.hom.app (Opposite.op (pullback b.symm A)) ≫
        (normalizedInductionFunctor d hc).map (contragredientPullbackIso b.symm A).hom := by
  simp only [inductionDualInChart, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.comp_id,
    contragredientPullbackNatIso_hom_app]
  rfl
end Chart

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
local instance : MeasurableSpace (RationalPoint k G.X) := borel _
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν K
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ
local notation "bK" => leviRationalPointHomeomorph i ν K

/-- Integral duality of the opposite parabolic for every smooth inducing representation. -/
theorem oppositeIntegralDuality :
    ∃ meas : Measure (⊤ : Subgroup (RationalPoint k G.X)),
      ∃ C, IsNaturalIntegralDuality.{u,max (u+1) v} (opp) (closedN) ⊤ meas C := by
  let := hG.smooth
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : SecondCountableTopology (RationalPoint k G.X) :=
    reductiveRationalPoint_secondCountable k G hG
  let : BorelSpace (RationalPoint k G.X) := ⟨rfl⟩
  let χ := Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i)
  have hPO : IsClosed (oppositeParabolic i ζ : Set (RationalPoint k G.X)) :=
    isClosed_dynamic_parabolic k G χ
  obtain ⟨hπ, _, _, _, hcompact⟩ := rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ
  have : LocallyCompactSpace (oppositeParabolic i ζ) := hPO.locallyCompactSpace
  have : LocallyCompactSpace (oppositeUnipotent i ζ) := (closedN).locallyCompactSpace
  have : LocallyCompactSpace (levi i ν K) :=
    ((opp).isClosed_levi_of_continuous_projection hPO hπ).locallyCompactSpace
  have hMod : ∀ m : levi i ν K, Measure.modularCharacter m = 1 :=
    standardLevi_modularCharacter_eq_one i ν rationalReductiveUnimodularity
      GroupScheme.dynamicCentralizerReductive standardCocharacter hG hi hν K
  have hδU : IsUnimodularModulus (oppositeUnipotent i ζ) (closedN) :=
    DynamicNormalization.dynamicUnipotent_isUnimodular k G hG χ (closedN)
  refine exists_isNaturalIntegralDuality_of_compactSpace (opp) (closedN) hPO hπ
    (rationalReductiveUnimodularity k G hG standardCocharacter) ?_
  intro q
  simpa only [HaarModulus.closedRestrictCharacter_eq] using
    (opp).modularCharacter_eq_restrictCharacter_of_unimodular hπ hMod hδU q

/-- Choose the standard integral comparison before transferring coordinates. -/
def standardDual :
    (normalizedInductionFunctor.{u,max (u+1) v} (std) (closedU)).op ⋙ contragredientFunctor ≅
      contragredientFunctor ⋙ normalizedInductionFunctor.{u,max (u+1) v} (std) (closedU) :=
  (standardIntegralDuality.{u,v} hG i ν hi hν K).choose_spec.choose

/-- The same standard measure works at all objects. -/
theorem standardDual_integral :
    IsNaturalIntegralDuality.{u,max (u+1) v} (std) (closedU) ⊤
      (standardIntegralDuality.{u,v} hG i ν hi hν K).choose
      (standardDual.{u,v} hG i ν hi hν K) :=
  (standardIntegralDuality.{u,v} hG i ν hi hν K).choose_spec.choose_spec

/-- Choose the opposite integral comparison before transferring coordinates. -/
def oppositeDual :
    (normalizedInductionFunctor.{u,max (u+1) v} (opp) (closedN)).op ⋙ contragredientFunctor ≅
      contragredientFunctor ⋙ normalizedInductionFunctor.{u,max (u+1) v} (opp) (closedN) :=
  (oppositeIntegralDuality.{u,v} hG i ν hi hν K ζ hζ).choose_spec.choose

/-- The same opposite measure works at all objects. -/
theorem oppositeDual_integral :
    IsNaturalIntegralDuality.{u,max (u+1) v} (opp) (closedN) ⊤
      (oppositeIntegralDuality.{u,v} hG i ν hi hν K ζ hζ).choose
      (oppositeDual.{u,v} hG i ν hi hν K ζ hζ) :=
  (oppositeIntegralDuality.{u,v} hG i ν hi hν K ζ hζ).choose_spec.choose_spec

variable [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology
variable [IsTopologicalGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

/-- The standard integral comparison in rational Levi coordinates. -/
def standardInductionDual :
    (coarseInduction.{u,max (u+1) v} (std) (closedU) bK).op ⋙ contragredientFunctor ≅
      contragredientFunctor ⋙ coarseInduction.{u,max (u+1) v} (std) (closedU) bK :=
  inductionDualInChart.{u,v} (B := RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)
    (std) (closedU) bK (standardDual.{u,v} hG i ν hi hν K)

/-- The opposite integral comparison in rational Levi coordinates. -/
def oppositeInductionDual :
    (coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).op ⋙ contragredientFunctor ≅
      contragredientFunctor ⋙ coarseInduction.{u,max (u+1) v} (opp) (closedN) bK :=
  inductionDualInChart.{u,v} (B := RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)
    (opp) (closedN) bK (oppositeDual.{u,v} hG i ν hi hν K ζ hζ)

end Langlands.Aubert.General.RationalPointFamily.Connected

import Langlands.Shimura.PEL.HarrisTaylorCMFirstOrderMarkCoefficients

/-! # Naturality of the marked Harris graph comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.CategoryTheory.RigidMarkedFibre
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.FirstOrderLifts Langlands.LinearAlgebra
open Langlands.LinearAlgebra.SquareZeroTensorGraph Langlands.LinearAlgebra.SquareZeroGraphPairing
open Langlands.Algebra.RosatiSymmetric Langlands.Shimura.PEL.PolarizedWeilLevel

set_option quotPrecheck false

local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "fieldTest" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

variable {κ : Type} [Field κ] [Algebra ℚ κ] (γ₀ : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ))
  (K : SmallCMLevel D)
  (Y : CMPointedLevelGroupoid D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (cmFieldPointedTest D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ γ₀ z) K.obj)

local notation "pt" k => orderPoint κ γ₀ z k
local notation "gₒ" φ => orderMap κ γ₀ z φ
local notation "reduceG" k => pullG (pt k) K.obj
local notation "starA" => auxiliaryStarRing D C
local notation "Yₜ" => cmFieldRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor γ₀ z K.obj Y
local notation "Bκ" => (letI := auxiliaryStarRing D C; (Yₜ).actionObj.abelianScheme)
local notation "R[" k "]" => TrivSqZeroExt κ (Fin k → κ)
local notation "J[" k "]" => TrivSqZeroExt.kerIdeal κ (Fin k → κ)
local notation "bₒ" k => Spec.map (fstMap κ k)
local notation "sₒ" k => Spec.map (constMap κ k)
local notation "tₒ" φ => Spec.map (tangentMap κ φ)
local notation "qₒ" k => quotientBaseMap J[k]
local notation "res" k => coefficientResidueSchemeIso κ k
local notation "jₒ" k => constantReductionIso (sₒ k) (qₒ k) (coefficientQuotient_comp_constant κ k) Bκ
local notation "Bₛ" k => (AbelianScheme.baseChange (sₒ k)).obj Bκ
local notation "hJ" k => kerIdeal_mul_self κ k
local notation "rMark" => cmPointedRationalMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor K.obj
local notation "aIso" => cmPointedPullbackAbelianIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor K.obj
local notation "hodgeMark" => cmFirstOrderHodgeMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K.obj Y

local notation "resMark" => cmFirstOrderResidueMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K Y
local notation "cIso" => cmFirstOrderCoefficientIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K Y

variable (V : letI := auxiliaryStarRing D C
    Scheme.AffineOpenCover.{0} (cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K.obj
      Y).actionObj.abelianScheme.X.left)
  [Finite V.I₀] (β : V.I₀ → V.I₀)
  (hβ : letI := auxiliaryStarRing D C
    ∀ i, coverOpens V i ≤ ι[(cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K.obj
      Y).actionObj.abelianScheme.X].left ⁻¹ᵁ coverOpens V (β i))
  (hInv : Function.Involutive β)
  {W : letI := auxiliaryStarRing D C; Submodule κ (H1 (cmFieldRepresentative D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor γ₀ z K.obj Y).actionObj.abelianScheme.X.hom V)}
  (hW : letI := auxiliaryStarRing D C; IsCompl (hodgeF1 (cmFieldRepresentative D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor γ₀ z K.obj Y).actionObj.abelianScheme.X.hom V) W)
  [finiteHodge : letI := auxiliaryStarRing D C
    Module.Finite κ (hodgeF1 (cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K.obj
      Y).actionObj.abelianScheme.X.hom V)]
  {dual : ∀ k : ℕ, ArtinianPoincareDualFamily (R := TrivSqZeroExt κ (Fin k → κ))
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability)}
  (tens : ∀ k : ℕ, ArtinianPoincareTensorFamily
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability) (dual k))
  (hPerfect : ∀ k : ℕ, (tens k).Perfect (TrivSqZeroExt.kerIdeal κ (Fin k → κ)))
  (hHodge : ∀ k : ℕ, (tens k).HodgeCompatible (TrivSqZeroExt.kerIdeal κ (Fin k → κ)))
  (hSwap : ∀ k : ℕ, (tens k).PolarizationSwap (TrivSqZeroExt.kerIdeal κ (Fin k → κ))
    (kerIdeal_mul_self κ k))
  (hMark : ∀ k : ℕ, (tens k).MarkingCompatible (TrivSqZeroExt.kerIdeal κ (Fin k → κ))
    (kerIdeal_mul_self κ k))
  (hFun : ∀ k : ℕ, (tens k).DualEndomorphismCompatible
    (TrivSqZeroExt.kerIdeal κ (Fin k → κ)) (kerIdeal_mul_self κ k))

local notation "graph" k => cmMarkedFibreGraphEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor γ₀ z K.obj Y V β hβ hInv hW k (tens k) (hPerfect k) (hHodge k)
    (hSwap k) (hMark k) (hFun k)
local notation "stepE" k => cmMarkedFibreStepEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor γ₀ z K.obj Y V k (tens k) (hPerfect k) (hHodge k) (hSwap k) (hMark k)
local notation "Uₛ" k => scalarAffineCover (Bκ).X.hom R[k] V

local notation "Xₐ" X => (letI := starA; (X).1.obj.representative.1.actionObj.abelianScheme)
local notation "Xφ" φ:max X:max => (letI := starA
  ((pullG (gₒ φ) K.obj).obj (X).1).obj.representative.1.actionObj.abelianScheme)

set_option maxHeartbeats 4000000 in
/-- If the Hodge mark of the pulled-back representative is the direct scalar
extension of the old Hodge mark up to the rationalized coefficient comparison,
then the new Hodge step is the scalar span of the old one, both read in the
scalar extension of the field reference. -/
theorem cmFirstOrderHodgeStep_coefficient_span {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (X : Marked (reduceG k) Y) (m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y)
    (hm : letI := starA
      letI := coefficientAlgebra φ
      letI := coefficientAlgebra_tower φ
      letI := coefficientAlgebra_tower_rat φ
      rationalBaseChangeIso (qₒ l) (cIso φ X) ≪≫ hodgeMark l (⟨_, m⟩ : Marked (reduceG l) Y) =
        scalarDirectMark (R := R[k]) (T := R[l]) (coefficientAlgebra_preservesIdeal φ) Bκ
          (hodgeMark k X))
    (Cₓ : Scheme.AffineOpenCover.{0} (Xₐ X).X.left) [Finite Cₓ.I₀]
    (Cₓ' : Scheme.AffineOpenCover.{0} (Xφ φ X).X.left) [Finite Cₓ'.I₀] :
    letI := starA
    letI := coefficientAlgebra φ
    letI := coefficientAlgebra_tower φ
    ((stepE l) (Quotient.mk _ (⟨_, m⟩ : Marked (reduceG l) Y))).val.val.map
        (scalarCompPullbackH1 (R := R[k]) (T := R[l]) Bκ V) =
      Submodule.span R[l] (scalarPullbackH1 (scalarStructure (Bκ).X.hom R[k]) R[l] (Uₛ k) ''
        ((stepE k) (Quotient.mk _ X)).val.val.carrier) := by
  letI := starA
  letI := coefficientAlgebra φ
  letI := coefficientAlgebra_tower φ
  letI := coefficientAlgebra_tower_rat φ
  have rl := cmMarkedFibreStepEquiv_rep D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor γ₀ z K.obj Y V l (tens l) (hPerfect l) (hHodge l) (hSwap l) (hMark l)
    (⟨_, m⟩ : Marked (reduceG l) Y) Cₓ'
  have rk := cmMarkedFibreStepEquiv_rep D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor γ₀ z K.obj Y V k (tens k) (hPerfect k) (hHodge k) (hSwap k) (hMark k) X Cₓ
  have he := markedHodgeF1_eq_of_trans hm (hJ l) (scalarAffineCover (Xₐ X).X.hom R[l] Cₓ) Cₓ' (Uₛ l)
  have hd := markedHodgeF1_scalar_direct (R := R[k]) (T := R[l]) (B := Xₐ X)
    (coefficientAlgebra_preservesIdeal φ) (hJ k) (hJ l) Bκ V Cₓ (hodgeMark k X)
  have h₁ := congrArg (Submodule.map (scalarCompPullbackH1 (R := R[k]) (T := R[l]) Bκ V))
    (rl.trans he)
  have h₂ := congrArg (fun N => Submodule.span R[l]
    (scalarPullbackH1 (scalarStructure (Bκ).X.hom R[k]) R[l] (Uₛ k) '' N.carrier)) rk
  exact h₁.trans (hd.trans h₂.symm)

set_option maxHeartbeats 800000 in
/-- The scalar span identity of the Hodge steps gives the coefficient image
of the graph parameter. -/
theorem cmMarkedFibreGraphEquiv_coefficient_of_span {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (X : Marked (reduceG k) Y)
    (m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y)
    (hsp : letI := starA
      letI := coefficientAlgebra φ
      letI := coefficientAlgebra_tower φ
      ((stepE l) (Quotient.mk _ (⟨_, m⟩ : Marked (reduceG l) Y))).val.val.map
          (scalarCompPullbackH1 (R := R[k]) (T := R[l]) Bκ V) =
        Submodule.span R[l] (scalarPullbackH1 (scalarStructure (Bκ).X.hom R[k]) R[l] (Uₛ k) ''
          ((stepE k) (Quotient.mk _ X)).val.val.carrier)) :
    ((graph l) (Quotient.mk _ (⟨_, m⟩ : Marked (reduceG l) Y))).val =
      mapGraphCoefficients φ ((graph k) (Quotient.mk _ X)).val := by
  letI := starA
  letI := coefficientAlgebra φ
  letI := coefficientAlgebra_tower φ
  have vl := cmMarkedFibreGraphEquiv_val D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor γ₀ z K.obj Y V β hβ hInv hW l (tens l) (hPerfect l) (hHodge l) (hSwap l)
    (hMark l) (hFun l) (Quotient.mk _ (⟨_, m⟩ : Marked (reduceG l) Y))
  have vk := cmMarkedFibreGraphEquiv_val D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor γ₀ z K.obj Y V β hβ hInv hW k (tens k) (hPerfect k) (hHodge k) (hSwap k)
    (hMark k) (hFun k) (Quotient.mk _ X)
  have hsc := constantHodgeGraphEquiv_scalar Bκ V β hβ hInv hW φ
    ((stepE k) (Quotient.mk _ X)).val ((stepE l) (Quotient.mk _ (⟨_, m⟩ : Marked (reduceG l) Y))).val hsp
  exact vl.trans (hsc.trans (congrArg (mapGraphCoefficients φ) vk.symm))

set_option maxHeartbeats 600000 in
/-- If the Hodge mark of a marking of the pointed pullback along a coefficient
map is the direct scalar extension of the old Hodge mark, up to the
rationalized coefficient comparison, then its graph parameter is the
coefficient image of the old graph parameter. -/
theorem cmFirstOrderMarkedGraphCoefficients_of_mark {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (X : Marked (reduceG k) Y)
    (m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y)
    (hm : letI := starA
      letI := coefficientAlgebra φ
      letI := coefficientAlgebra_tower φ
      letI := coefficientAlgebra_tower_rat φ
      rationalBaseChangeIso (qₒ l) (cIso φ X) ≪≫ hodgeMark l (⟨_, m⟩ : Marked (reduceG l) Y) =
        scalarDirectMark (R := R[k]) (T := R[l]) (coefficientAlgebra_preservesIdeal φ) Bκ
          (hodgeMark k X)) :
      ((graph l) (Quotient.mk _ (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y))).val =
        mapGraphCoefficients φ ((graph k) (Quotient.mk _ X)).val := by
  letI := starA
  let Cₓ := @finiteAffineCover _ (@QuasiCompact.compactSpace_of_compactSpace _ (Spec (.of R[k]))
    X.1.obj.representative.1.actionObj.abelianScheme.X.hom _ _)
  let Cₓ' := @finiteAffineCover _ (@QuasiCompact.compactSpace_of_compactSpace _ (Spec (.of R[l]))
    ((pullG (gₒ φ) K.obj).obj X.1).obj.representative.1.actionObj.abelianScheme.X.hom _ _)
  let := Cₓ.finite
  let := Cₓ'.finite
  have hsp := cmFirstOrderHodgeStep_coefficient_span D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor γ₀ z K Y V tens hPerfect hHodge hSwap hMark φ X m hm
    Cₓ.cover Cₓ'.cover
  have r := cmMarkedFibreGraphEquiv_coefficient_of_span D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor γ₀ z K Y V β hβ hInv hW tens hPerfect hHodge hSwap
    hMark hFun φ X m hsp
  exact r

set_option maxHeartbeats 600000 in
/-- The pointed pullback along a coefficient map admits a residue marking
whose graph parameter is the coefficient image of the original graph
parameter. -/
theorem exists_cmFirstOrderMarkedGraphCoefficients {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (X : Marked (reduceG k) Y) :
    ∃ m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y,
      ((graph l) (Quotient.mk _ (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y))).val =
        mapGraphCoefficients φ ((graph k) (Quotient.mk _ X)).val := by
  letI := starA
  have e := exists_cmFirstOrderHodgeMark_coefficient D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor γ₀ z K Y φ X
  exact e.elim fun m hm => ⟨m, cmFirstOrderMarkedGraphCoefficients_of_mark D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor γ₀ z K Y V β hβ hInv hW tens
    hPerfect hHodge hSwap hMark hFun φ X m hm⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

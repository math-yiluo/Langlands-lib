import Langlands.Shimura.PEL.HarrisTaylorCMTangentGraphNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMMarkedFormsReduction
import Langlands.AbelianScheme.ArtinianHodgeInversionCover
import Langlands.AbelianScheme.ArtinianDeRhamSelfProductRank
import Langlands.AbelianScheme.ArtinianMarkedHodgeClassification
import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareTensorPerfect

/-! # Marked Harris first-order lifts as polarized equivariant forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.CategoryTheory.RigidMarkedFibre

/-- Into an object whose only automorphism is the identity, any two
isomorphisms agree. -/
theorem iso_eq_of_subsingleton_aut {𝒞 : Type*} [Category 𝒞] {y x : 𝒞} [Subsingleton (x ≅ x)]
    (m m' : y ≅ x) : m = m' := by
  have e : m'.symm ≪≫ m = Iso.refl x := Subsingleton.elim _ _
  calc m = m' ≪≫ (m'.symm ≪≫ m) := by rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
    _ = m' := by rw [e, Iso.trans_refl]

end Langlands.CategoryTheory.RigidMarkedFibre

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.FirstOrderLifts
open Langlands.LinearAlgebra Langlands.LinearAlgebra.SquareZeroTensorGraph
open Langlands.LinearAlgebra.SquareZeroGraphPairing
open Langlands.Algebra.RosatiSymmetric Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section ConstantForms

variable (P₀ : Prerequisites.{0}) {D₀ : Type} [Ring D₀] [Algebra ℚ D₀] [StarRing D₀]
  {κ₀ : Type} [Field κ₀] [Algebra ℚ κ₀]
  (Y₀ : PolarizedAction P₀.preservation P₀.composition P₀.unitCoherence
    P₀.associativity P₀.comparison P₀.symmetry P₀.stability P₀.square P₀.universality
    (Spec (.of κ₀)) D₀)
  (U₀ : Scheme.AffineOpenCover.{0} Y₀.actionObj.abelianScheme.X.left) [Finite U₀.I₀]

/-- The action of the coefficient algebra on the Hodge step of a constant
polarized field reference, by reduction of its rational endomorphisms: the
action cutting out the polarized graph parameters. -/
abbrev constantPolarizedHodgeAction :
    D₀ → Module.End κ₀ (hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀) :=
  fun a => liftedHodgeRationalPullback (I := (⊥ : Ideal κ₀)) (Ideal.bot_mul ⊥) U₀ U₀
    (Y₀.actionObj.action a).asHom

variable {F₀ : Type} [Field F₀] [NumberField F₀] (ϖ : Spec (.of κ₀) ⟶ Spec (.of F₀))

/-- The duality between the Hodge step and the Lie algebra intertwines the
action on the Hodge step with the action on Lie covectors. -/
theorem constantPolarizedHodgeAction_lie (a : D₀)
    (p : hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀) :
    fieldHodgeLieDualEquiv Y₀.actionObj.abelianScheme U₀
        (constantPolarizedHodgeAction P₀ Y₀ U₀ a p) =
      cmLieCovectorAction ϖ Y₀.actionObj.abelianScheme Y₀.actionObj.action a
        (fieldHodgeLieDualEquiv Y₀.actionObj.abelianScheme U₀ p) :=
  fieldHodgeLieDualEquiv_action Y₀.actionObj.abelianScheme U₀ ϖ Y₀.actionObj.action
    (Ideal.bot_mul ⊥) a p

variable (β₀ : U₀.I₀ → U₀.I₀)
  (hβ₀ : ∀ i, coverOpens U₀ i ≤ ι[Y₀.actionObj.abelianScheme.X].left ⁻¹ᵁ coverOpens U₀ (β₀ i))
  (hInv₀ : Function.Involutive β₀)
  {Q₀ : Submodule κ₀ (H1 Y₀.actionObj.abelianScheme.X.hom U₀)}
  (hQ₀ : IsCompl (hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀) Q₀)
  [Module.Finite κ₀ (hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀)]
  {dual₀ : ∀ n : ℕ, ArtinianPoincareDualFamily (R := TrivSqZeroExt κ₀ (Fin n → κ₀)) P₀}
  (tens₀ : ∀ n : ℕ, ArtinianPoincareTensorFamily P₀ (dual₀ n))
  (htens₀ : ∀ n : ℕ, (tens₀ n).Perfect (TrivSqZeroExt.kerIdeal κ₀ (Fin n → κ₀)))
  (hHodge₀ : ∀ n : ℕ, (tens₀ n).HodgeCompatible (TrivSqZeroExt.kerIdeal κ₀ (Fin n → κ₀)))
  (hSwap₀ : ∀ n : ℕ, (tens₀ n).PolarizationSwap (TrivSqZeroExt.kerIdeal κ₀ (Fin n → κ₀))
    (kerIdeal_mul_self κ₀ n))
  (hMark₀ : ∀ n : ℕ, (tens₀ n).MarkingCompatible (TrivSqZeroExt.kerIdeal κ₀ (Fin n → κ₀))
    (kerIdeal_mul_self κ₀ n))
  (naturality : DualAbelianBaseChangeNaturalityStatement.{0})

set_option quotPrecheck false

local notation "Graphs₀[" n "]" => constantPolarizedGraphs P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ n (tens₀ n)
  (htens₀ n) (hHodge₀ n) (hSwap₀ n) (hMark₀ n) naturality
local notation "cross₀" => constantPolarizedCross P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ 1 (tens₀ 1)
  (htens₀ 1) (hHodge₀ 1) (hSwap₀ 1) (hMark₀ 1) naturality
local notation "ρ₀" => constantPolarizedHodgeAction P₀ Y₀ U₀
local notation "σ₀" => cmLieCovectorAction ϖ Y₀.actionObj.abelianScheme Y₀.actionObj.action
local notation "δ₀" => fieldHodgeLieDualEquiv Y₀.actionObj.abelianScheme U₀

/-- The polarized graph parameters of a constant polarized field reference,
for every finite coefficient space, as the Rosati-balanced symmetric forms on
its Hodge step, provided the parameters are stable under coefficient maps. -/
def constantPolarizedFormsEquiv
    (hClosed : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) {f},
      f ∈ Graphs₀[k] → mapGraphCoefficients φ f ∈ Graphs₀[l]) (n : ℕ) :
    ↥(Graphs₀[n]) ≃ forms ρ₀ (I := Fin n → κ₀) :=
  finiteGraphFormsEquiv ρ₀ (fun n => Graphs₀[n]) hClosed cross₀ (fun _ => Iff.rfl) n

/-- The polarized graph parameters of a constant polarized field reference as
the Rosati-balanced symmetric forms on its Lie covectors. -/
def constantPolarizedLieFormsEquiv
    (hClosed : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) {f},
      f ∈ Graphs₀[k] → mapGraphCoefficients φ f ∈ Graphs₀[l]) (n : ℕ) :
    ↥(Graphs₀[n]) ≃ forms σ₀ (I := Fin n → κ₀) :=
  (constantPolarizedFormsEquiv P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀ hSwap₀ hMark₀
    naturality hClosed n).trans
    (formsCongr (I := Fin n → κ₀) ρ₀ σ₀ δ₀ (constantPolarizedHodgeAction_lie P₀ Y₀ U₀ ϖ))

/-- The Lie-covector form of a graph parameter is the transport of its
Hodge-step form along the duality. -/
theorem constantPolarizedLieFormsEquiv_apply
    (hClosed : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) {f},
      f ∈ Graphs₀[k] → mapGraphCoefficients φ f ∈ Graphs₀[l]) (n : ℕ) (f : ↥(Graphs₀[n])) :
    constantPolarizedLieFormsEquiv P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀ hSwap₀ hMark₀
        naturality hClosed n f =
      formsCongr (I := Fin n → κ₀) ρ₀ σ₀ δ₀ (constantPolarizedHodgeAction_lie P₀ Y₀ U₀ ϖ)
        (finiteGraphFormsEquiv ρ₀ (fun n => Graphs₀[n]) hClosed cross₀ (fun _ => Iff.rfl) n f) :=
  rfl

/-- A graph parameter whose value is the coefficient image of another one has
as form the coefficient image of the other form. -/
theorem constantPolarizedLieFormsEquiv_map
    (hClosed : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) {f},
      f ∈ Graphs₀[k] → mapGraphCoefficients φ f ∈ Graphs₀[l])
    {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) (f : ↥(Graphs₀[k])) (f' : ↥(Graphs₀[l]))
    (hf : f'.val = mapGraphCoefficients φ f.val) :
    constantPolarizedLieFormsEquiv P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀ hSwap₀ hMark₀
        naturality hClosed l f' =
      mapCoefficients σ₀ φ (constantPolarizedLieFormsEquiv P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀
        htens₀ hHodge₀ hSwap₀ hMark₀ naturality hClosed k f) := by
  have e₀ := congrArg
    (finiteGraphFormsEquiv ρ₀ (fun n => Graphs₀[n]) hClosed cross₀ (fun _ => Iff.rfl) l)
    (Subtype.ext hf : f' = ⟨mapGraphCoefficients φ f.val, hClosed φ f.property⟩)
  have e₁ := finiteGraphFormsEquiv_map ρ₀ (fun n => Graphs₀[n]) hClosed cross₀ (fun _ => Iff.rfl) φ f
  have e₂ := congrArg (formsCongr (I := Fin l → κ₀) ρ₀ σ₀ δ₀
    (constantPolarizedHodgeAction_lie P₀ Y₀ U₀ ϖ)) (e₀.trans e₁)
  have e₃ := formsCongr_mapCoefficients ρ₀ σ₀ δ₀ (constantPolarizedHodgeAction_lie P₀ Y₀ U₀ ϖ) φ
    (finiteGraphFormsEquiv ρ₀ (fun n => Graphs₀[n]) hClosed cross₀ (fun _ => Iff.rfl) k f)
  have a₁ := constantPolarizedLieFormsEquiv_apply P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀
    hHodge₀ hSwap₀ hMark₀ naturality hClosed l f'
  have a₂ := constantPolarizedLieFormsEquiv_apply P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀
    hHodge₀ hSwap₀ hMark₀ naturality hClosed k f
  exact a₁.trans (e₂.trans (e₃.trans (congrArg (mapCoefficients σ₀ φ) a₂.symm)))

/-- The graph parameters are stable under coefficient maps as soon as they
are in bijection with a family in which every coefficient image of a value
is again a value. -/
theorem constantPolarizedGraphs_closed_of_equiv {M : ℕ → Type*}
    (g : ∀ n : ℕ, M n ≃ ↥(Graphs₀[n]))
    (hg : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) (x : M k),
      ∃ y : M l, (g l y).val = mapGraphCoefficients φ (g k x).val)
    {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) {f} (hf : f ∈ Graphs₀[k]) :
    mapGraphCoefficients φ f ∈ Graphs₀[l] := by
  exact ((g k).surjective ⟨f, hf⟩).elim fun x hx => (hg φ x).elim fun y hy =>
    Eq.subst (motive := fun v => v ∈ Graphs₀[l])
      (hy.trans (congrArg (fun v : ↥(Graphs₀[k]) => mapGraphCoefficients φ v.val) hx))
      (g l y).property

/-- Coordinates of a family in bijection with the graph parameters, with
values in the Rosati-balanced symmetric forms on Lie covectors. -/
def constantPolarizedLieCoordinates {M : ℕ → Type*} (g : ∀ n : ℕ, M n ≃ ↥(Graphs₀[n]))
    (hg : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) (x : M k),
      ∃ y : M l, (g l y).val = mapGraphCoefficients φ (g k x).val) (n : ℕ) :
    M n ≃ forms σ₀ (I := Fin n → κ₀) :=
  (g n).trans (constantPolarizedLieFormsEquiv P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀
    hSwap₀ hMark₀ naturality
    (constantPolarizedGraphs_closed_of_equiv P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀
      hSwap₀ hMark₀ naturality g hg) n)

/-- The coordinates send an element whose graph parameter is the coefficient
image of that of another element to the coefficient image of its form. -/
theorem constantPolarizedLieCoordinates_map {M : ℕ → Type*} (g : ∀ n : ℕ, M n ≃ ↥(Graphs₀[n]))
    (hg : ∀ {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) (x : M k),
      ∃ y : M l, (g l y).val = mapGraphCoefficients φ (g k x).val)
    {k l : ℕ} (φ : (Fin k → κ₀) →ₗ[κ₀] (Fin l → κ₀)) (x : M k) (y : M l)
    (hxy : (g l y).val = mapGraphCoefficients φ (g k x).val) :
    constantPolarizedLieCoordinates P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀ hSwap₀
        hMark₀ naturality g hg l y =
      mapCoefficients σ₀ φ (constantPolarizedLieCoordinates P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀
        htens₀ hHodge₀ hSwap₀ hMark₀ naturality g hg k x) :=
  constantPolarizedLieFormsEquiv_map P₀ Y₀ U₀ ϖ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀ hSwap₀
    hMark₀ naturality
    (constantPolarizedGraphs_closed_of_equiv P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ tens₀ htens₀ hHodge₀
      hSwap₀ hMark₀ naturality g hg) φ (g k x) (g l y) hxy

end ConstantForms

end Langlands.Shimura.PEL.PolarizedWeilLevel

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
local notation "orderPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationStability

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
local notation "hJ" k => kerIdeal_mul_self κ k

section Graphs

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

set_option maxHeartbeats 2400000 in
/-- Every coefficient image of the graph parameter of a marked first-order
lift is again the graph parameter of a marked lift. -/
theorem cmMarkedFibreGraphEquiv_exists_coefficient {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (x : MarkedClasses (reduceG k) Y) :
    ∃ y : MarkedClasses (reduceG l) Y,
      ((graph l) y).val = mapGraphCoefficients φ ((graph k) x).val := by
  letI := starA
  exact Quotient.inductionOn x fun X =>
    (exists_cmFirstOrderMarkedGraphCoefficients D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor γ₀ z K Y V β hβ hInv hW tens hPerfect hHodge
      hSwap hMark hFun φ X).elim fun m hm => ⟨Quotient.mk _ ⟨_, m⟩, hm⟩

include V β hβ hInv hW tens hPerfect hHodge hSwap hMark hFun in
set_option maxHeartbeats 2400000 in
/-- When the residue representative has no nontrivial automorphisms, the
marked first-order lifts are the Rosati-balanced symmetric forms on its Lie
covectors, naturally in every coefficient map, on actual pulled-back
representatives with any of their markings. -/
theorem exists_cmMarkedLieFormsCoordinates_of_cover [Subsingleton (Y ≅ Y)] :
    letI := starA
    ∃ e : ∀ k : ℕ, MarkedClasses (reduceG k) Y ≃
        forms (cmLieCovectorAction γ₀ Y.obj.representative.1.actionObj.abelianScheme
          Y.obj.representative.1.actionObj.action) (I := Fin k → κ),
      ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (X : Marked (reduceG k) Y)
        (m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y),
        e l (Quotient.mk _ (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y)) =
          mapCoefficients (cmLieCovectorAction γ₀ Y.obj.representative.1.actionObj.abelianScheme
            Y.obj.representative.1.actionObj.action) φ (e k (Quotient.mk _ X)) := by
  letI := starA
  have hg := fun {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
      (x : MarkedClasses (reduceG k) Y) =>
    cmMarkedFibreGraphEquiv_exists_coefficient D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor γ₀ z K Y V β hβ hInv hW tens hPerfect hHodge
      hSwap hMark hFun φ x
  exact ⟨constantPolarizedLieCoordinates P Yₜ V γ₀ β hβ hInv hW tens hPerfect hHodge hSwap hMark
      dualityNaturality (fun k => graph k) hg,
    fun k l φ X m =>
      (exists_cmFirstOrderMarkedGraphCoefficients D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor γ₀ z K Y V β hβ hInv hW tens hPerfect hHodge
        hSwap hMark hFun φ X).elim fun m' hm' =>
      constantPolarizedLieCoordinates_map P Yₜ V γ₀ β hβ hInv hW tens hPerfect hHodge hSwap hMark
        dualityNaturality (fun k => graph k) hg φ (Quotient.mk _ X)
        (Quotient.mk _ (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y))
        ((congrArg (fun m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y =>
            ((graph l) (Quotient.mk _
              (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y))).val)
          (iso_eq_of_subsingleton_aut m m')).trans hm')⟩

end Graphs

set_option maxHeartbeats 2400000 in
/-- The marked first-order lifts of a residue representative without
nontrivial automorphisms are naturally the Rosati-balanced symmetric forms on
its Lie covectors: the inversion-adapted refinement of a finite affine cover,
a complement of the Hodge step and the Poincaré tensors supply the graph
coordinates. -/
theorem exists_cmMarkedLieFormsCoordinates [Subsingleton (Y ≅ Y)] :
    letI := starA
    ∃ e : ∀ k : ℕ, MarkedClasses (reduceG k) Y ≃
        forms (cmLieCovectorAction γ₀ Y.obj.representative.1.actionObj.abelianScheme
          Y.obj.representative.1.actionObj.action) (I := Fin k → κ),
      ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (X : Marked (reduceG k) Y)
        (m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y),
        e l (Quotient.mk _ (⟨(pullG (gₒ φ) K.obj).obj X.1, m⟩ : Marked (reduceG l) Y)) =
          mapCoefficients (cmLieCovectorAction γ₀ Y.obj.representative.1.actionObj.abelianScheme
            Y.obj.representative.1.actionObj.action) φ (e k (Quotient.mk _ X)) := by
  letI := starA
  let C₀ := @finiteAffineCover _ (@QuasiCompact.compactSpace_of_compactSpace _ (Spec (.of κ))
    (Bκ).X.hom _ _)
  let := C₀.finite
  letI : Module.Finite κ (H1 (Bκ).X.hom (inversionCover Bκ C₀.cover)) :=
    (deRhamH1_finite_free_and_rank Bκ (inversionCover Bκ C₀.cover)).1
  have hc := isComplemented_hodgeF1 (A := Bκ) (inversionCover Bκ C₀.cover)
  exact Exists.elim hc fun W hW =>
    exists_cmMarkedLieFormsCoordinates_of_cover D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor γ₀ z K Y (inversionCover Bκ C₀.cover)
      (swapChart C₀.cover ι[(Bκ).X].left)
      (doubledCover_le_preimage C₀.cover ι[(Bκ).X].left (inversion_left_sq Bκ))
      (swapChart_swapChart C₀.cover ι[(Bκ).X].left) hW
      (dual := fun k => artinianPoincareDual P (R := R[k]))
      (fun k => poincareTensorOf (artinianPoincareDual P (R := R[k])))
      (fun k => poincareTensorOf_perfect P (artinianPoincareDual P (R := R[k])) J[k] (hJ k))
      (fun k => poincareTensorOf_hodgeCompatible P (artinianPoincareDual P (R := R[k])) J[k]
        (hJ k))
      (fun k => poincareTensorOf_polarizationSwap (artinianPoincareDual P (R := R[k])) J[k] (hJ k))
      (fun k => poincareTensorOf_markingCompatible (artinianPoincareDual P (R := R[k])) J[k]
        (hJ k))
      (fun k => poincareTensorOf_dualEndomorphismCompatible (artinianPoincareDual P (R := R[k]))
        J[k] (hJ k))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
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
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

set_option maxHeartbeats 2400000 in
/-- The marked tangent comparison: at small level, the polarized marked
first-order lifts of a residue representative over any field are naturally
the Rosati-balanced symmetric forms on its Lie covectors. -/
theorem cmMarkedTangentFormsStatement :
    CMMarkedTangentFormsStatement D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor := by
  letI := auxiliaryStarRing D C
  intro _ _ U κ _ β X
  letI : _root_.Algebra ℚ κ := ((Spec.preimage β).hom.comp (algebraMap ℚ F)).toAlgebra
  letI : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) k.val).X.hom :=
    (connectedSpecTest D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ β).property.muFinite
  letI : ∀ k : Index (fun _ => True), Etale (mu (Spec (.of κ)) k.val).X.hom :=
    (connectedSpecTest D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ β).property.muEtale
  letI : Subsingleton (X ≅ X) :=
    cmLevelGroupoid_aut_subsingleton D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor β
      (connectedSpecTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β).property.lieNaturality
      (connectedSpecTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β).property.torsionUnits
      (connectedSpecTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β).property.pairAdditivity
      (cmResidueClosurePoint κ)
      (cmFieldPointedTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β (cmResidueClosurePoint κ)).property.finiteFibers
      U X
  exact exists_cmMarkedLieFormsCoordinates D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor β (cmResidueClosurePoint κ) U X

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

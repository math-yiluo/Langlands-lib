import Langlands.AbelianScheme.ArtinianConstantHodgeGraphComparison
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianChosenPolarizationPairing
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianRationalPolarizationCriterion
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimitivePolarizationTransport
import Langlands.AbelianScheme.PolarizedFiniteLevel.PullbackCoherence
import Langlands.LinearAlgebra.SquareZeroPolarizedGraphs
import Langlands.Shimura.PEL.PolarizedWeilConstantReference
import Langlands.Shimura.PEL.PolarizedWeilMarkedHodgeRealization

/-! # The constant polarized Hodge graph comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.FirstOrderLifts
open Langlands.LinearAlgebra SquareZeroGraphPairing
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2600000
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

section Reduction

variable (P : Prerequisites.{0}) {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {T S Q : Scheme.{0}} [QuasiSeparatedSpace T] [QuasiSeparatedSpace S] [QuasiSeparatedSpace Q]
  (s : S ⟶ T) (q : Q ⟶ S) {r : Q ⟶ T} (hr : q ≫ s = r)
  [Surjective r]
  (Y : PolarizedAction P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality T D)

local notation "B" => Y.actionObj.abelianScheme
local notation "B₀" => (baseChange q).obj ((baseChange s).obj B)
local notation "Yᵣ" => polarizedPullbackSurjective P r Y
local notation "V" => (Y.dualWitness P).pullback P s
local notation "V₀" => (V).pullback P q
local notation "Wᵣ" => (Y.dualWitness P).pullback P r
local notation "j" => constantReductionIso s q hr B
local notation "Y₀" => transportDvrGenericPolarizedAction (S := Q) (R := D) P Yᵣ B₀ V₀ j

/-- The transported action on the reduced constant reference agrees with
the successive pullback of the rational action on the field. -/
private theorem constantReducedPolarizedAction_action (a : D) :
    ((Y₀).actionObj.action a).asHom =
      rationalBaseChangeHom q (rationalBaseChangeHom s (Y.actionObj.action a).asHom) := by
  let e := transportDvrGenericActionIso (S := Q) (R := D) P Yᵣ B₀ V₀ j
  let c := (rationalization Q).mapIso j
  let a₀ := (Y.actionObj.action a).asHom
  have he : comp0 _ _ _ ((Y₀).actionObj.action a).asHom c.hom =
      comp0 _ _ _ c.hom (rationalBaseChangeHom r a₀) :=
    RationalAlgebraAction.intertwines e.hom a
  exact (cancel_mono c.hom).mp (he.trans (constantReductionIso_comp s q hr a₀).symm)

/-- The transported polarization on the reduced constant reference agrees
with the successive pullback of the actual polarization. -/
private theorem constantReducedPolarizedAction_polarization :
    (Y₀).polarization = (V).pullbackMap P q V₀ ((Y.dualWitness P).pullbackMap P s V Y.polarization) := by
  let l := (V).pullbackMap P q V₀ ((Y.dualWitness P).pullbackMap P s V Y.polarization)
  have he : (Yᵣ).polarization = DualWitness.transportMap P (j).symm Wᵣ V₀ l := by
    subst r
    have hj : (constantReductionIso s q rfl B).symm = baseChangeCompIso s q B := by
      simp only [constantReductionIso, NatIso.trans_app, eqToIso_refl, Iso.refl_trans,
        Iso.symm_symm_eq, baseChangeCompNatIso, NatIso.ofComponents.app]
    rw [hj]
    exact (Y.dualWitness P).pullbackMap_comp P s q V ((Y.dualWitness P).pullback P (q ≫ s)) V₀ Y.polarization
  change DualWitness.transportMap P j V₀ Wᵣ (Yᵣ).polarization = l
  rw [he]
  exact DualWitness.transportMap_symm_transportMap P (j).symm Wᵣ V₀ l

end Reduction

/- The quotient ring written with the instance path of `Ideal.Quotient.mk`, so that
its spectrum is syntactically the source of `quotientBaseMap`. -/
local notation "Rq[" R "," I "]" => @HasQuotient.Quotient R (@Ideal R (@Ring.toSemiring R CommRing.toRing))
  (@Ideal.instHasQuotient R CommRing.toRing) I

variable (P : Prerequisites.{0}) {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {κ : Type} [Field κ] [Algebra ℚ κ]
  (Y : PolarizedAction P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (Spec (.of κ)) D)

local notation "Aκ" => Y.actionObj.abelianScheme

variable (U : Scheme.AffineOpenCover.{0} Y.actionObj.abelianScheme.X.left) [Finite U.I₀]
  (β : U.I₀ → U.I₀)
  (hβ : ∀ i, coverOpens U i ≤ ι[Y.actionObj.abelianScheme.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  {Q : Submodule κ (H1 Y.actionObj.abelianScheme.X.hom U)}
  (hQ : IsCompl (hodgeF1 Y.actionObj.abelianScheme.X.hom U) Q)
  [Module.Finite κ (hodgeF1 Y.actionObj.abelianScheme.X.hom U)] (n : ℕ)

local notation "F" => hodgeF1 (Aκ).X.hom U
local notation "Rε" => TrivSqZeroExt κ (Fin n → κ)
local notation "J" => TrivSqZeroExt.kerIdeal κ (Fin n → κ)
local notation "s" => Spec.map (constMap κ n)
local notation "q" => quotientBaseMap J
local notation "i" => (coefficientResidueSchemeIso κ n).hom
local notation "hj" => coefficientQuotient_comp_constant κ n
local notation "j" => constantReductionIso s q hj Aκ
local notation "hJ" => kerIdeal_mul_self κ n
local notation "Yᵣ" => polarizedPullbackSurjective P i Y
local notation "Yₛ" => polarizedPullbackSurjective P s Y
local notation "Aₛ" => (baseChange s).obj Aκ
local notation "V" => (Y.dualWitness P).pullback P s
local notation "W" => (V).pullback P q
local notation "Y₀" => transportDvrGenericPolarizedAction P Yᵣ (quotientBaseChange J Aₛ) W j
local notation "Uₛ" => scalarAffineCover (Aκ).X.hom Rε U
local notation "E" => constantHodgeCoordinates Aκ U (R := Rε) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)
local notation "H" => H1 (scalarStructure (Aκ).X.hom Rε) Uₛ
local notation "X" => (Rε ⊗[κ] ↥F) × (Rε ⊗[κ] Q)
local notation "ρ[" a "]" =>
  liftedHodgeRationalPullback (I := (⊥ : Ideal κ)) (Ideal.bot_mul ⊥) U U (Y.actionObj.action a).asHom
local notation "T[" a "]" =>
  deRhamRationalPullback (A := Aₛ) (B := Aₛ) hJ Uₛ Uₛ ((Y₀).actionObj.action a).asHom

variable {dual : ArtinianPoincareDualFamily (R := TrivSqZeroExt κ (Fin n → κ)) P}
  (tens : ArtinianPoincareTensorFamily P dual)
  (htens : tens.Perfect (TrivSqZeroExt.kerIdeal κ (Fin n → κ)))
  (hHodge : tens.HodgeCompatible (TrivSqZeroExt.kerIdeal κ (Fin n → κ)))
  (hSwap : tens.PolarizationSwap (TrivSqZeroExt.kerIdeal κ (Fin n → κ)) (kerIdeal_mul_self κ n))
  (hMark : tens.MarkingCompatible (TrivSqZeroExt.kerIdeal κ (Fin n → κ)) (kerIdeal_mul_self κ n))

local notation "pairing" =>
  tens.polarizationPairing (A := Aₛ) hJ htens Uₛ W (Y₀).polarization (Y₀).isPolarization

include htens hHodge hSwap hMark in
private theorem constantMarkedHodge_selfOrthogonal
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0}) (y : H) :
    y ∈ markedHodgeF1 (A := Aₛ) (B := Aₛ) hJ Uₛ Uₛ (Iso.refl (Rationalization.of (quotientBaseChange J Aₛ))) ↔
      ∀ x ∈ markedHodgeF1 (A := Aₛ) (B := Aₛ) hJ Uₛ Uₛ
        (Iso.refl (Rationalization.of (quotientBaseChange J Aₛ))), pairing x y = 0 := by
  have h := markedHodgeF1_selfOrthogonal_of_rationalSimilitude hJ (maximalIdeal_mul_kerIdeal κ n)
      tens htens hHodge hSwap hMark Uₛ Uₛ W (Y₀).polarization (Y₀).isPolarization
      V (Yₛ).polarization (Yₛ).isPolarization naturality
      (Iso.refl (Rationalization.of (quotientBaseChange J Aₛ))) 1 (by
        change (W).rationalPullback P W (id0 _) (homToHom0 (Y₀).polarization) = _
        rw [DualWitness.rationalPullback_id, Units.val_one, one_smul,
          constantReducedPolarizedAction_polarization P s q hj Y]
        rfl)
  exact h y

include htens hHodge hSwap hMark in
private theorem constantHodge_selfOrthogonal (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (y : H) :
    y ∈ hodgeF1 (scalarStructure (Aκ).X.hom Rε) Uₛ ↔
      ∀ x ∈ hodgeF1 (scalarStructure (Aκ).X.hom Rε) Uₛ, pairing x y = 0 := by
  have he : markedHodgeF1 (A := Aₛ) (B := Aₛ) hJ Uₛ Uₛ
      (Iso.refl (Rationalization.of (quotientBaseChange J Aₛ))) =
        hodgeF1 (scalarStructure (Aκ).X.hom Rε) Uₛ := by
    change (hodgeF1 (scalarStructure (Aκ).X.hom Rε) Uₛ).comap
      (deRhamRationalPullback (A := Aₛ) (B := Aₛ) hJ Uₛ Uₛ (id0 _)) = _
    rw [deRhamRationalPullback_id, Submodule.comap_id]
  have h := constantMarkedHodge_selfOrthogonal P Y U n tens htens hHodge hSwap hMark naturality y
  rw [he] at h
  exact h

include htens hHodge hSwap hMark in
private theorem constantHodgeCoordinates_selfOrthogonal
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0}) (y : X) :
    y.2 = 0 ↔ ∀ z : Rε ⊗[κ] ↥F, pairing (E (z, 0)) (E y) = 0 := by
  have he (z : X) : E z ∈ hodgeF1 (scalarStructure (Aκ).X.hom Rε) Uₛ ↔ z.2 = 0 := by
    rw [← constantHodgeCoordinates_first Aκ U (R := Rε) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ),
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_graph_iff, LinearMap.zero_apply]
  have h₀ := constantHodge_selfOrthogonal P Y U n tens htens hHodge hSwap hMark naturality (E y)
  refine (he y).symm.trans (h₀.trans ?_)
  constructor
  · intro h z
    exact h _ ((he (z, 0)).mpr rfl)
  · intro h z hz
    let x := (E).symm z
    have hxz : E x = z := (E).apply_symm_apply z
    have hx : x.2 = 0 := (he x).mp (by rw [hxz]; exact hz)
    have hz2 : E (x.1, 0) = z :=
      (congrArg (E) (Prod.ext rfl hx.symm : (x.1, (0 : Rε ⊗[κ] Q)) = x)).trans hxz
    rw [← hz2]
    exact h x.1

include htens hSwap in
private theorem constantPolarizedPairing_skew (x y : H) : pairing x y = -pairing y x := by
  have k := tens.polarizationPairing_skew hJ htens hSwap Uₛ W (Y₀).polarization (Y₀).isPolarization
  exact k x y

include hHodge hSwap hMark in
/-- The reduced cross pairing of the chosen constant polarized reference. -/
def constantPolarizedCross (naturality : DualAbelianBaseChangeNaturalityStatement.{0}) :
    Q ≃ₗ[κ] Module.Dual κ F :=
  transportedReducedCross E pairing (constantPolarizedPairing_skew P Y U n tens htens hSwap)
    (constantHodgeCoordinates_selfOrthogonal P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark naturality)

local notation "cross" d => constantPolarizedCross P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark d
local notation "G" => constantHodgeGraphEquiv Aκ U β hβ hInv hQ n

private theorem constantTransportedAction_eq (a : D) :
    (E).symm.toLinearMap.comp (T[a].comp (E).toLinearMap) =
      constantHodgeAction Aκ U β hβ hInv hQ hJ (Y.actionObj.action a).asHom := by
  rw [constantReducedPolarizedAction_action P s q hj Y]
  rfl

private theorem constantTransportedAction_preserves (a : D) (x : Rε ⊗[κ] ↥F) :
    (((E).symm.toLinearMap.comp (T[a].comp (E).toLinearMap)) (x, 0)).2 = 0 := by
  rw [constantTransportedAction_eq P Y U β hβ hInv hQ n a]
  exact constantHodgeAction_preserves_first Aκ U β hβ hInv hQ hJ _ x

private theorem constantTransportedAction_first (a : D) :
    SquareZeroGraphAction.firstAction ((E).symm.toLinearMap.comp (T[a].comp (E).toLinearMap)) =
      ρ[a] := by
  rw [constantTransportedAction_eq P Y U β hβ hInv hQ n a]
  exact constantHodgeAction_first Aκ U β hβ hInv hQ hJ _

include htens in
private theorem constantPolarizedPairing_adjoint (hFun : tens.DualEndomorphismCompatible J hJ)
    (a : D) (x y : H) : pairing (T[a] x) y = pairing x (T[star a] y) := by
  have k := tens.polarizationPairing_adjoint hJ htens hFun Uₛ W (Y₀).polarization (Y₀).isPolarization
    ((Y₀).actionObj.action a).asHom ((Y₀).actionObj.action (star a)).asHom ((Y₀).involutionCompatible a)
  exact k x y

include hHodge hSwap hMark in
private theorem constantPolarizedGraph_mem_iff
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hFun : tens.DualEndomorphismCompatible J hJ) (f : ↥F →ₗ[κ] (Fin n → κ) ⊗[κ] Q) :
    f ∈ polarizedGraphSubmodule (I := Fin n → κ) (cross naturality) (fun a => ρ[a]) ↔
      (∀ y, y ∈ (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap ↔
          ∀ x ∈ (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap, pairing x y = 0) ∧
        ∀ (a : D) x, x ∈ (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap →
          T[a] x ∈ (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap := by
  have k := mem_polarizedGraphSubmodule_iff E pairing (fun a => T[a]) (fun a => ρ[a])
    (constantPolarizedPairing_skew P Y U n tens htens hSwap)
    (constantHodgeCoordinates_selfOrthogonal P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark naturality)
    (constantTransportedAction_preserves P Y U β hβ hInv hQ n)
    (constantTransportedAction_first P Y U β hβ hInv hQ n)
    (constantPolarizedPairing_adjoint P Y U n tens htens hFun) f
  exact k

include hHodge hSwap hMark in
private theorem constantPolarizedGraph_mem_iff_of_eq
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hFun : tens.DualEndomorphismCompatible J hJ) (f : ↥F →ₗ[κ] (Fin n → κ) ⊗[κ] Q)
    (L : Submodule Rε (H1 (Aₛ).X.hom Uₛ))
    (hL : L = (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap) :
    ((∀ y, y ∈ L ↔ ∀ x ∈ L, pairing x y = 0) ∧ ∀ a : D, ∀ x ∈ L, T[a] x ∈ L) ↔
      f ∈ polarizedGraphSubmodule (I := Fin n → κ) (cross naturality) (fun a => ρ[a]) := by
  subst hL
  exact (constantPolarizedGraph_mem_iff P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark
    naturality hFun f).symm

/- The underlying submodule of a complemented Hodge lift, retyped with the
semiring structure that Lean infers directly on the coefficient ring. -/
private def constantHodgeSummandSubmodule (M : LiftedHodgeSummands (I := J) (B := Aₛ) Uₛ) :
    Submodule Rε (H1 (Aₛ).X.hom Uₛ) :=
  M.1

private theorem constantHodgeGraphEquiv_symm_mem (g : ↥F →ₗ[κ] (Fin n → κ) ⊗[κ] Q)
    (y : H1 (Aₛ).X.hom Uₛ) :
    y ∈ ((G).symm g).1 ↔ (E).symm y ∈ (SquareZeroTensorGraph.lift g).val :=
  Iff.rfl

private theorem constantHodgeGraphEquiv_mem (M : LiftedHodgeSummands (I := J) (B := Aₛ) Uₛ)
    (y : H1 (Aₛ).X.hom Uₛ) :
    y ∈ M.1 ↔ (E).symm y ∈ (SquareZeroTensorGraph.lift (G M)).val := by
  have h := congrArg (fun M' : LiftedHodgeSummands (I := J) (B := Aₛ) Uₛ => y ∈ M'.1)
    ((G).symm_apply_apply M)
  exact (Iff.of_eq h).symm.trans (constantHodgeGraphEquiv_symm_mem P Y U β hβ hInv hQ n _ y)

private theorem constantHodgeCoordinates_map_mem (f : ↥F →ₗ[κ] (Fin n → κ) ⊗[κ] Q) (y : H) :
    y ∈ (SquareZeroTensorGraph.lift f).val.map (E).toLinearMap ↔
      (E).symm y ∈ (SquareZeroTensorGraph.lift f).val :=
  Submodule.mem_map_equiv _

private theorem constantHodgeSummandSubmodule_eq (M : LiftedHodgeSummands (I := J) (B := Aₛ) Uₛ) :
    constantHodgeSummandSubmodule P Y U n M =
      (SquareZeroTensorGraph.lift (G M)).val.map (E).toLinearMap :=
  Submodule.ext fun y => (constantHodgeGraphEquiv_mem P Y U β hβ hInv hQ n M y).trans
    (constantHodgeCoordinates_map_mem P Y U β hβ hInv hQ n (G M) y).symm

include hHodge hSwap hMark in
private theorem constantPolarizedHodgeStep_iff
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hFun : tens.DualEndomorphismCompatible J hJ) (M : LiftedHodgeSummands (I := J) (B := Aₛ) Uₛ) :
    ((∀ y, y ∈ M.1 ↔ ∀ x ∈ M.1, pairing x y = 0) ∧ ∀ a : D, ∀ x ∈ M.1, T[a] x ∈ M.1) ↔
      G M ∈ polarizedGraphSubmodule (I := Fin n → κ) (cross naturality) (fun a => ρ[a]) :=
  constantPolarizedGraph_mem_iff_of_eq P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark naturality hFun
    (G M) (constantHodgeSummandSubmodule P Y U n M) (constantHodgeSummandSubmodule_eq P Y U β hβ hInv hQ n M)

include hHodge hSwap hMark in
/-- The actual invariant self-annihilating steps are classified by the
submodule of graph parameters cut out by symmetry and Rosati balance. -/
def constantPolarizedHodgeGraphEquiv (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hFun : tens.DualEndomorphismCompatible J hJ) :
    PolarizedHodgeSteps (P := P) (A := Aₛ) hJ Uₛ Yᵣ W j (pairing).toLinearMap ≃
      polarizedGraphSubmodule (I := Fin n → κ) (cross naturality) (fun a => ρ[a]) :=
  Equiv.subtypeEquiv (G)
    (constantPolarizedHodgeStep_iff P Y U β hβ hInv hQ n tens htens hHodge hSwap hMark naturality hFun)

end Langlands.Shimura.PEL.PolarizedWeilLevel

import Langlands.BaseChange.CyclicPrincipalSeriesActualWeylIntertwiner
import Langlands.BaseChange.CyclicPrincipalSeriesDetTwist
import Langlands.BaseChange.CyclicPrincipalSeriesRowTwist

/-!
# The row permutation on the determinant-twisted principal series

Compose the actual determinant twist with the Weyl intertwiner associated to
the inverse shift of the inducing parameters. On Iwahori fixed vectors this
is the right row shift in the sign-normalized Weyl eigenbasis.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesActualRowTwist

open CyclicPrincipalSeriesActualWeylIntertwiner CyclicPrincipalSeriesDetTwist
open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylIntertwiner CyclicPrincipalSeriesRowTwist

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q)

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "I" => OpenSubgroup.toSubgroup (rotationParahoric hπ (BlockShape.singletons (m + 1)))

/-- An actual determinant-twist intertwiner realizing the right shift of the
sign-normalized Weyl basis. -/
def HasActualRowTwist (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (a : W) (ζ : ℂˣ) : Prop :=
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  let V := principalSeries hϖ m hq z
  let E := normalizedEvaluateEquiv hπ hϖ hq z
  ∃ (T : (twist η V).IntertwiningMap V) (R : Module.End ℂ (W → ℂ)),
    (∀ f : fixedVectors V I,
      E (fixedVectorsMap T I (fixedTwistSource hϖ hπ hq z ζ f)) = R (E f)) ∧
      ∀ w, R (weylEigenbasis b z hz hreg w) = weylEigenbasis b z hz hreg (w * a)

variable [MeasurableSpace F] [BorelSpace F]
  (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
  (hmass : μ.real (𝒪[F] : Set F) = 1)

include hord hmass in
/-- A uniform inverse permutation of the parameters gives a genuine
determinant-twist intertwiner with the normalized Weyl action. -/
theorem hasActualRowTwist (b : ℂˣ) (hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (a : W) (ζ : ℂˣ) (hscale : ∀ i, z (a⁻¹ i) = ζ * z i) :
    HasActualRowTwist hπ hϖ hq b z hz hreg a ζ := by
  have hparams : z ∘ (a⁻¹ : W) = fun i => ζ * z i := funext hscale
  have hW := hasActualCoordinateIntertwiner_weyl hπ hϖ hq hord μ hmass b hb z a
    (fun i j hij _ => hreg i j hij)
  rw [hparams] at hW
  obtain ⟨S, R, hR, hS⟩ := hW
  obtain ⟨D, hD⟩ := exists_detTwistEquiv hϖ hq z ζ
  refine ⟨S.comp D.toIntertwiningMap, R, ?_, ?_⟩
  · intro f
    rw [fixedVectorsMap_comp, LinearMap.comp_apply, hS, ← fixedVectorsEquiv_toLinearMap]
    exact congrArg R (normalizedEvaluateEquiv_detTwist hϖ hπ hq z ζ D hD f)
  · have hR' : IsCoordinateIntertwiner b (z ∘ (a⁻¹ : W)) z
        ((-1 : ℂ) ^ permutationInversionCount (m + 1) a) R := by
      rw [hparams]
      exact hR
    exact apply_weylEigenbasis b z hz hreg a
      (fun i => by rw [hscale, Units.val_mul]) hR'

end Langlands.BaseChange.CyclicPrincipalSeriesActualRowTwist

namespace Langlands.BaseChange

open CyclicPrincipalSeriesActualRowTwist

/-- For a regular tuple with a uniform row shift, the determinant-twist
intertwiner on the actual principal series acts by that right shift in its
sign-normalized Weyl coordinates. -/
def CyclicPrincipalSeriesActualRowTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (_hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (b : ℂˣ) (_hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (a : Equiv.Perm (Fin (m + 1))) (ζ : ℂˣ),
    (∀ i, z (a⁻¹ i) = ζ * z i) →
    HasActualRowTwist hπ hϖ hq b z hz hreg a ζ

theorem cyclicPrincipalSeriesActualRowTwist :
    CyclicPrincipalSeriesActualRowTwistStatement.{u} := by
  intro F _ _ _ _ _ _ m π hπ ϖ hϖ hord q hq μ _ hmass b hb z hz hreg a ζ hscale
  exact hasActualRowTwist hπ hϖ hq hord μ hmass b hb z hz hreg a ζ hscale

end Langlands.BaseChange

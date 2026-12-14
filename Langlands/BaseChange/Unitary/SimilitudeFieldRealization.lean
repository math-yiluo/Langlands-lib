import Langlands.BaseChange.Unitary.SimilitudeRealizedLocalComparison
import Langlands.BaseChange.Unitary.SimilitudeFieldCoefficients
import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedCoordinates

/-! # Global realization of a field-coefficient local similitude datum -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency.types false

open NumberField _root_.Algebra Langlands.Global Langlands.GroupScheme
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ} [NeZero n]
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "γ₀" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))

/-- The three local identifications returned by global realization, expressed on
the entire coefficient algebra of the local similitude model. -/
structure SimilitudeRealizationCharts where
  α : F ≃+* K₀
  β : E.base.M ≃+* Z₀
  e : E.extension.L ≃+* T₀
  continuous : Continuous α
  continuous_symm : Continuous α.symm
  scalar (x : F) : β (E.base.scalar x) = algebraMap K₀ Z₀ (α x)
  conjugation (z : E.base.M) : β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z)
  upperScalar (x : F) : e (algebraMap F E.extension.L x) = algebraMap K₀ T₀ (α x)
  generator (z : E.extension.L) : e (E.generator z) = γ₀ (e z)

/-- Use the prescribed quasi-split chart to pass from scalar identifications to
the comparison of both local groups. -/
def SimilitudeRealizationCharts.comparison (C : SimilitudeRealizationCharts D E) :
    SimilitudeRealizedLocalComparison D E :=
  similitudeRealizedLocalComparison D E C.α C.β C.e C.continuous C.continuous_symm C.scalar
    C.conjugation C.upperScalar C.generator

omit [NeZero n] in
private theorem generator_action_eq (z : T₀) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : K₀ ≃ₐ[k] K₀) D.generator z = γ₀ z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- In the field case, global realization at the unique fixed coefficient index
gives a global datum and compatible charts for the original product coordinates. -/
theorem exists_similitudeRealizationCharts (hfield : IsField E.base.M)
    (hreal : ∀ (Q A : Type) [Field Q] [Algebra F Q] [CommRing A] [Algebra F A],
      SimilitudeStableBaseChangeGlobalRealization (F := F) (Q := Q) (E := A)) :
    ∃ (k M L B : Type) (fieldK : Field k) (fieldM : Field M) (fieldL : Field L) (ringB : Ring B),
      letI : Field k := fieldK
      letI : Field M := fieldM
      letI : Field L := fieldL
      letI : Ring B := ringB
      ∃ (_ : NumberField k) (_ : NumberField M) (_ : NumberField L)
        (_ : IsTotallyReal k) (_ : IsTotallyComplex M) (_ : IsTotallyReal L)
        (_ : Algebra k M) (_ : IsQuadraticExtension k M) (_ : Algebra k L)
        (_ : FiniteDimensional k L) (_ : Algebra k B) (_ : Algebra M B) (_ : IsScalarTower k M B),
      ∃ D : SimilitudeStableBaseChangeGlobalDatum k M L B n E.degree,
        Nonempty (SimilitudeRealizationCharts D E) := by
  obtain ⟨w, hw, hall⟩ := E.base.exists_fixedIndex_of_isField hfield
  let ev : E.base.M ≃+* E.base.unitary.B w :=
    RingEquiv.ofBijective (Pi.evalRingHom _ w)
      ⟨fun _ _ h => E.base.eq_of_eval_eq w hall h, RingHomSurjective.is_surjective⟩
  let : Algebra F E.base.M := E.base.scalar.toAlgebra
  let : Algebra F (E.base.unitary.B w) := (ev.toRingHom.comp E.base.scalar).toAlgebra
  let evA : E.base.M ≃ₐ[F] E.base.unitary.B w := { ev with commutes' := fun _ => rfl }
  have hq : IsQuadraticExtension F (E.base.unitary.B w) :=
    { finrank_eq_two' := evA.toLinearEquiv.finrank_eq.symm.trans E.quadratic }
  let c : E.base.unitary.B w ≃ₐ[F] E.base.unitary.B w :=
    { E.base.unitary.fixedConj w hw with commutes' := E.base.fixedConj_scalar w hw }
  have hc (z : E.base.M) : c (ev z) = ev (E.base.unitary.coefficientConjugation z) :=
    E.base.fixedConj_apply_eval w hw z
  let inv : AlgebraInvolution F (E.base.unitary.B w) :=
    { linear := c.toLinearMap
      map_one := map_one c
      map_mul := fun a b => (map_mul c a b).trans (mul_comm _ _)
      involutive := by
        intro a
        obtain ⟨z, rfl⟩ := ev.surjective a
        change c (c (ev z)) = ev z
        rw [hc, hc, E.base.coefficientConjugation_involutive] }
  obtain ⟨z, hz⟩ := E.exists_coefficientConjugation_ne
  have hne : inv (ev z) ≠ ev z := by
    change c (ev z) ≠ ev z
    rw [hc]
    exact ev.injective.ne hz
  obtain ⟨k', M', L', B', fk, fm, fl, rb, nk, nm, nl, tr, tc, tr', am, qm, al, fd, ab, mb, st,
    D', α, β, e, hα, hα', hβ, hconj, he, hact⟩ :=
    hreal (E.base.unitary.B w) E.extension.L n E.degree inv E.generator (NeZero.pos n)
      ⟨ev z, hne⟩ hq ⟨E.base.unitary.localData w, E.base.discreteValuation_scalar F w hw hall⟩
      E.cyclic ⟨E.extension, ⟨AlgEquiv.refl⟩⟩
  refine ⟨k', M', L', B', fk, fm, fl, rb, nk, nm, nl, tr, tc, tr', am, qm, al, fd, ab, mb, st,
    D', ⟨⟨α, ev.trans β, e, hα, hα', hβ, ?_, he, ?_⟩⟩⟩
  · intro y
    change β (ev (E.base.unitary.coefficientConjugation y)) = _
    rw [← hc]
    exact hconj (ev y)
  · intro y
    exact (hact y).trans (generator_action_eq D' (e y))

end Langlands.BaseChange.Unitary

import Langlands.Global.UnitaryFieldLocalization
import Langlands.Global.AdelicFunctoriality.Norm

/-!
# Presentations of the quadratic algebra at a place

Use the actual completions of the extension field, so the embeddings
that enter matrix localization also specify the places for GL factors.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.UnitaryMatrixModel

open _root_.Langlands.Global.AdelicFunctoriality
open _root_.Langlands.Endoscopy
open scoped Langlands.PadicField.CanonicalLocalField

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Places above `i`, using the finite and infinite fibres of the adelic norm. -/
abbrev Fibre (L : Type u) [Field L] [NumberField L] [Algebra K L] : Place K → Type u
  | .inl v => InfinitePlacesAbove L v
  | .inr v => FinitePlacesAbove L v

/-- The place on the extension field specified by a point of the fibre. -/
def upstairs : (i : Place K) → Fibre L i → Place L
  | .inl _, w => .inl w.val
  | .inr _, w => .inr w.val

variable {F E : Type u} [Field F] [TopologicalSpace F] [Field E] [TopologicalSpace E]
  [Algebra F E]

/-- An ordered pair of degree-one places. The two embeddings of the global
field into the base completion are interchanged by the given automorphism. -/
structure IsSplitAt (σ : L ≃ₐ[K] L) (i : Place K) (eF : F ≃+* placeCompletion K i)
    (w w' : Fibre L i) (e : F ≃+* placeCompletion L (upstairs i w))
    (e' : F ≃+* placeCompletion L (upstairs i w')) : Prop where
  distinct : w ≠ w'
  exhaustive : ∀ z : Fibre L i, z = w ∨ z = w'
  continuous_left : Continuous e
  continuous_left_symm : Continuous e.symm
  continuous_right : Continuous e'
  continuous_right_symm : Continuous e'.symm
  commutes : ∀ x, baseMap (upstairs i w) e (algebraMap K L x) = baseMap i eF x
  conjugation : ∀ x, baseMap (upstairs i w) e (σ x) = baseMap (upstairs i w') e' x

/-- A single place with a quadratic field presentation, using the image
of the number field basis in the completion. -/
structure IsFieldAt (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L)
    (i : Place K) (eF : F ≃+* placeCompletion K i)
    (w : Fibre L i) (eE : E ≃+* placeCompletion L (upstairs i w))
    (B : Module.Basis (Fin 2) F E) (τ : E ≃ₐ[F] E) : Prop where
  unique : ∀ z : Fibre L i, z = w
  continuous : Continuous eE
  continuous_symm : Continuous eE.symm
  presentation : IsFieldPresentation β σ B τ (baseMap i eF) (baseMap (upstairs i w) eE)

/-- The split case, with a choice of order on the two places. -/
def HasSplitPair (σ : L ≃ₐ[K] L) (i : Place K) (eF : F ≃+* placeCompletion K i) : Prop :=
  ∃ (w w' : Fibre L i) (e : F ≃+* placeCompletion L (upstairs i w))
    (e' : F ≃+* placeCompletion L (upstairs i w')), IsSplitAt σ i eF w w' e e'

/-- Local presentations for a quadratic number field over any topological
copy of the base completion, using p-adic field towers at finite places. -/
def LocalPresentationsStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L), σ ≠ 1 →
  (∀ (v : FinitePlace K) (p : ℕ) [Fact p.Prime] (P : PadicField.{u} p)
    (eP : P.Carrier ≃+* placeCompletion K (.inr v)), Continuous eP → Continuous eP.symm →
    HasSplitPair σ (.inr v) eP ∨
    ∃ (w : FinitePlacesAbove L v) (Q : PadicField.{u} p) (_ : Algebra P.Carrier Q.Carrier)
      (_ : Algebra.IsQuadraticExtension P.Carrier Q.Carrier)
      (_ : IsScalarTower (Padic p) P.Carrier Q.Carrier)
      (eQ : Q.Carrier ≃+* placeCompletion L (.inr w.val))
      (B : Module.Basis (Fin 2) P.Carrier Q.Carrier),
      IsFieldAt β σ (.inr v) eP w eQ B (QuasiSplitUnitary.conjugation P Q)) ∧
  (∀ (v : InfinitePlace K) (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (eF : F ≃+* placeCompletion K (.inl v)), Continuous eF → Continuous eF.symm →
    HasSplitPair σ (.inl v) eF ∨
    ∃ (w : InfinitePlacesAbove L v) (E : Type u) (_ : Field E) (_ : TopologicalSpace E)
      (_ : IsTopologicalRing E) (_ : Algebra F E) (_ : IsModuleTopology F E)
      (_ : Algebra.IsSeparable F E) (eE : E ≃+* placeCompletion L (.inl w.val))
      (B : Module.Basis (Fin 2) F E) (τ : E ≃ₐ[F] E),
      IsFieldAt β σ (.inl v) eF w eE B τ)

end Langlands.Global.UnitaryMatrixModel

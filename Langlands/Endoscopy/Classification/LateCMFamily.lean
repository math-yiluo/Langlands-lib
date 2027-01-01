import Langlands.Endoscopy.Classification.LateCMCharacters
import Langlands.Global.Arithmetic.CMHalfWeightLocalNormControl

/-! # Matching tame families and characters at inert places -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.CompletionPadic LocalClassField LocalFactor.RankOne
open ClassFieldTheory.Global.RelativeWeilGroup Parameter Parameter.LocalKind Weil.Local
open ValuativeRel Global.CMHalfWeight

universe i
namespace Late
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]

local instance completionCM : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
  FiniteCompletion.isNonarchimedeanLocalField v

/-- The line of every slot is obtained by geometric reciprocity from its stated
character. All slots share the same quadratic kernel and Weil comparison. -/
def CMFamilyAt {I : Type i} (m : I → ℕ+) (s : I → ℂˣ)
    (ρ : (Σ j, Fin (m j).val) → (FiniteCompletion E w)ˣ →ₜ* ℂˣ) : Prop :=
  ∃ (p : ProjectionAt v) (η : Quadratic (Wv v))
    (α : SeparableClosure (FiniteCompletion K v) ≃ₐ[FiniteCompletion K v]
      AlgebraicClosure (FiniteCompletion K v))
    (h : Wv v ≃ₜ* localWeilGroup (padicField v))
    (ι : localWeilGroup (towerPadicField v w) ≃ₜ* η.val.ker)
    (e : ReciprocityCandidate (towerPadicField v w))
    (F : Family ((wildAt v).comap η.val.ker.subtype) (quadraticLAction η) m (fun j => s j)
      (fun j => Fin (m j).val) (fun _ _ => 1)),
    GeometricAt v p ∧ (∀ x, x ∈ η.val.ker ↔ Even (degreeAt v x).toAdd) ∧
    GeometricWeilReciprocityRelation _ (towerPadicField v w).canonicalTopologicalData e ∧
    (∀ x, localProjection (padicField v) (h x) = α.autCongr
      (Weil.Local.SepClosed.localProjection (FiniteCompletion K v)
        (SeparableClosure (FiniteCompletion K v)) x)) ∧
    (∀ x, localDegree (padicField v) (h x) = degreeAt v x) ∧
    (∀ y, h (ι y).val = completionWeilMap v w y) ∧
    (∀ y, p.ab (ι y).val = Units.map (Algebra.norm (FiniteCompletion K v))
      (reciprocityUnits (towerPadicField v w) e y)) ∧
    Function.Injective F.label ∧ (∀ j, F.isolated j) ∧
    (∃ z ∈ (towerPadicField v w).canonicalTopologicalData.unitSubgroup,
      Function.Injective (fun a => ρ a z)) ∧
    ∀ a, (∀ y, (lWeil (F.rep a.1 a.2).val (ι y)).val 0 0 =
        ↑(ρ a (reciprocityUnits (towerPadicField v w) e y))) ∧
      ∀ z ∈ (towerPadicField v w).canonicalTopologicalData.principalUnits 1, ρ a z = 1

end Late

open Late in
/-- At an unramified quadratic place of sufficient residue cardinality, realize
all line slots simultaneously with the specified signs and base restrictions. -/
def LateCMFamilyStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal →
    Module.finrank (FiniteCompletion K v) (FiniteCompletion E w) = 2 →
    ∀ {I : Type i} [Fintype I] (m : I → ℕ+) (s : I → ℂˣ), (∀ j, s j ^ 2 = 1) →
    (∑ j, (m j).val) ≤ Nat.card 𝓀[FiniteCompletion K v] + 1 →
    ∃ ρ : (Σ j, Fin (m j).val) → (FiniteCompletion E w)ˣ →ₜ* ℂˣ,
      CMFamilyAt v w m s ρ ∧ ∀ a (x : (FiniteCompletion K v)ˣ),
        ρ a (completionUnitInclusion v w x) =
          if Even ((padicField v).canonicalTopologicalData.orderHom x).toAdd then 1 else s a.1

end Langlands.Endoscopy.Classification

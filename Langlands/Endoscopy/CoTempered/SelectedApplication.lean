import Langlands.Endoscopy.CoTempered.SelectedStandard
import Langlands.Endoscopy.GenericIntertwining.FlagRepresentatives
import Langlands.Endoscopy.GenericIntertwining.InducedStep
import Langlands.Endoscopy.GenericIntertwining.SelectedNonvanishing
import Langlands.LocalField.PadicBridge
import Langlands.Topology.LocallyProfiniteProof

/-! # Jacquet and integral inputs for the selected standard -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped Classical

namespace Langlands.Endoscopy.CoTempered

open Aubert.General GenericIntertwining

universe u g r i o

/-- A Jacquet filtration with a distinguished piece containing the inducing
representation alone or alongside a different irreducible. In the other
pieces all simple factors are separated from it by a scalar of different norm. -/
def SeparatedJacquetPieces {H : Type g} [Group H] (A T : Rep.{r} ℂ H) : Prop :=
  ∃ (n : ℕ) (s : ObjectRepFiltration A n) (a : Fin n),
    (Nonempty ((s.gradedRepresentation a).ρ.Equiv T.ρ) ∨
      ∃ U : Rep.{r} ℂ H, Representation.IsIrreducible U.ρ ∧ ¬ Nonempty (U.ρ.Equiv T.ρ) ∧
        Nonempty ((s.gradedRepresentation a).ρ.Equiv (T.ρ.prod U.ρ))) ∧
    ∀ b, b ≠ a → ∃ (k : ℕ) (t : ObjectRepFiltration (s.gradedRepresentation b) k),
      t.HasSimpleFactors ∧ ∀ j, ∃ (z : H) (x y : ℂ), ‖x‖ ≠ ‖y‖ ∧
        (∀ v, (t.gradedRepresentation j).ρ z v = x • v) ∧ ∀ v, T.ρ z v = y • v

namespace StarData

/-- The locally compact totally disconnected topology supplies the open subgroups. -/
theorem nonarchimedean (D : StarData.{u,g,r,i,o}) : NonarchimedeanGroup D.G := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨K, -, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig D.G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨K, hK⟩

end StarData

section
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField

/-- Matrix data of the two orders for the reordering integral. The source
orders first by decreasing exponent. The target respects the tie order.
The coarse source order may group blocks of equal exponent. -/
def ReorderingFlags {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    (w : Lift D E) (Q B : Subgroup G) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (K : PadicField.{u} p) (n : ℕ)
    (ρ : G →* GeneralLinear n K.Carrier) (q s t : Fin n → ℤ)
    (b : Fin n → ℝ) (a : Fin n → ℤ),
    _root_.Topology.IsClosedEmbedding ρ ∧ Monotone q ∧
    (∀ i j, q i ≤ q j → b j ≤ b i) ∧
    (∀ i j, b j < b i ∨ (b i = b j ∧ a i < a j) → s i < s j) ∧
    (∀ i j, t i < t j → a i < a j ∨ b j < b i) ∧
    CellCriteria.FactorClosed ρ.range ((shape q).parabolic K.Carrier)
      ((shape q).oppositeUnipotentSubgroup K.Carrier) ∧
    (∀ x : G, x ∈ Q ↔ ρ x ∈ (shape q).parabolic K.Carrier) ∧
    (∀ x : G, x ∈ B ↔ ρ x ∈ (shape q).oppositeUnipotentSubgroup K.Carrier) ∧
    (∀ x : G, x ∈ D.N ↔ IsUpper s (ρ x).val ∧ IsUnitDiagonal s (ρ x).val) ∧
    ∀ x : G, w.rep * x * w.rep⁻¹ ∈ E.N ↔ IsUpper t (ρ x).val ∧ IsUnitDiagonal t (ρ x).val

end

namespace StarMaps

variable {D : StarData.{u,g,max g r,i,o}} (M : StarMaps D) (C : MainDiagram.Column M.P₂ D.I)

/-- The four inputs to the image argument, with the two multiplicity
conditions on the selected induction and its complement stated separately. -/
def SelectedImageInputs : Prop :=
  D.LargestProper ∧ (∃ v, C.reorder (M.into v) ≠ 0) ∧
    HasJordanHolderMultiplicity (Rep.of D.std.act) D.π.obj 1 ∧
    (∃ S : Subrepresentation M.P₂.act, IsCompl M.into.range S ∧
      HasJordanHolderMultiplicity (Rep.of S.toRepresentation) D.π.obj 0) ∧
    (∀ m, HasJordanHolderMultiplicity (Rep.of M.P₂.act) D.π.obj m →
      HasJordanHolderMultiplicity (Rep.of C.P₁.act) D.π.obj m)

/-- The top induction as a smooth object. -/
abbrev smoothTop : SmoothRep.{0,g,max g r} ℂ D.G :=
  SmoothRep.of M.P₂.act (Induction.smoothInduced_smooth _ _)

/-- Coarse inducing data, the opposite Jacquet functor and its filtration
on the refined induction, including the possible second standard summand. -/
def JacquetData (Q : Parabolic D.G) (B : Subgroup D.G) : Prop :=
  letI := D.nonarchimedean
  D.std.P = Q.P ∧
    ∃ (P' : Subgroup D.G) (op : IsSemidirectDecomposition P' Q.M B)
      (hB : IsClosed (B : Set D.G)) (T : SmoothRep.{0,g,max g r} ℂ Q.M),
      let I := normalizedInductionFunctor.{g,max g r} Q.split Q.closed
      let J := jacquetFunctor.{g,max g r} op hB
      T.IsIrreducible ∧ Nonempty ((I.obj T).representation.Equiv D.std.act) ∧
        Nonempty (I ⊣ J) ∧ SeparatedJacquetPieces (J.obj M.smoothTop).obj T.obj

/-- The normalized reordering at the convergent parameter. On expanding
the fine induction, the selected inclusion is induced from a split
inclusion in the coarse Levi. -/
def Reordering (Q : Parabolic D.G) (B : Subgroup D.G) : Prop :=
  letI := D.nonarchimedean
  ∃ (O : OuterParabolic Q.P Q.M Q.N)
    (S : Refinement O) (π : SmoothRep.{0,g,max g r} ℂ S.M)
    (T : SmoothRep.{0,g,max g r} ℂ Q.M) (j : T ⟶ S.inside π) (p : S.inside π ⟶ T),
    let F : Parabolic D.G := ⟨S.P, S.M, S.N, S.split, S.closed⟩
    let I := normalizedInductionFunctor.{g,max g r} O.split O.closedRadical
    ∃ (E : Parabolic D.G) (w : Lift F E)
    (_ : MeasurableSpace w.domain) (_ : BorelSpace w.domain) (μ : Measure w.domain)
    (_ : IsLocallyFiniteMeasure μ) (_ : μ.IsOpenPosMeasure)
    (J : (F.ind π.representation).IntertwiningMap (E.ind (w.act π.representation)))
    (e₂ : M.P₂.act.Equiv (F.ind π.representation))
    (e₁ : C.P₁.act.Equiv (E.ind (w.act π.representation)))
    (e : (I.obj T).representation.Equiv D.std.act) (c : ℂ),
    IsClosed (F.M : Set D.G) ∧
    ReorderingFlags.{u,g} w Q.P B ∧ w.Realizes π.representation μ J ∧
    j ≫ p = 𝟙 T ∧
    (∀ (_ : SecondCountableTopology D.G) (f : I.obj T),
      S.expand π (e₂ (M.into (e f))) = SmoothRep.hom (I.map j) f) ∧
    c ≠ 0 ∧ ∀ f, e₁ (C.reorder f) = c • J (e₂ f)

end StarMaps

/-- Reduction of the selected image inputs to the Jacquet filtration,
matching factors and the convergent normalized integral on a refinement. -/
def SelectedApplicationStatement : Prop :=
  ∀ (D : StarData.{u,g,max g r,i,o}) (M : StarMaps D) (C : MainDiagram.Column M.P₂ D.I)
    (Q : Parabolic D.G) (B : Subgroup D.G),
    M.JacquetData Q B → M.Reordering C Q B →
    HaveSameJordanHolderFactors (Rep.of M.P₂.act) (Rep.of C.P₁.act) →
    M.SelectedImageInputs C

end Langlands.Endoscopy.CoTempered

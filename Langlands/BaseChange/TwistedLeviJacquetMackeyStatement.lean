import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes

/-!
# Mackey relations on the proper twisted induction span of a Levi product

Rogawski (1988), Lemma 8.2 and §9, for the Levi products `∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)` over a
cyclic extension `E/F`, with the entrywise action of `σ`, in the unnormalized conventions of
`leviProperInducedSpan`, `IsLeviInductionTransfer` and `IsLeviJacquetTransfer`.

The proper induced span `U = leviProperInducedSpan σ B μ` is filtered by the number of blocks of
the inducing refinement: `leviInducedPiece σ B μ C` is the part of `U` spanned by the twisted
characters induced from the single proper refinement `C`, and `leviInducedFiltration σ B μ k` is
the sum of the pieces of the proper refinements with at least `k` blocks. The theorem
`leviInducedFiltration_zero` proves that level zero is all of `U`.

`TwistedLeviJacquetMackeyStatement` asserts, for induction transfers `CT C` and relative Jacquet
transfers `L C`, that the operators `x ↦ x ∘ₗ (L C ∘ₗ CT C)` preserve `U`, act on each piece by a
scalar modulo the strictly finer levels, with a nonzero diagonal scalar, and that their products
lie in their linear span. It is stated here and not proved. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear MeasureTheory HarmonicAnalysis

universe u v z

section Pieces

variable {F : Type u} [CommRing F] [TopologicalSpace F] {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The generators of `leviProperInducedSpan σ B μ` induced from the single proper refinement
`C`: the twisted characters, with respect to `μ` and `relInducedSigmaIntertwiner σ B C Ξ A`, of
the admissible unnormalized inductions `Ind_{relParabolic E B C}^{B.Levi E} (Ξ ∘ relProjection)`
of the irreducible admissible representations `Ξ` of `C.Levi E` on complex spaces in `Type z`
with an intertwiner `A : Ξ ≅ Ξ ∘ σ`. -/
def leviInducedTracesFrom (C : ProperRefinement E B) : Set (Distribution (B.Levi E)) :=
  { d | ∃ (X : Type z) (iAdd : AddCommGroup X),
      letI := iAdd
      ∃ (iMod : Module ℂ X),
        letI := iMod
        ∃ (Ξ : Representation ℂ (C.1.Levi E) X) (_ : IsAdmissible Ξ) (_ : Ξ.IsIrreducible)
          (A : Ξ.Equiv (Ξ.comp (leviAut σ C.1).toMonoidHom))
          (hI : IsAdmissible (Induction.smoothInduced (relParabolic E B C.1)
            (Ξ.comp (relProjection E B C.1)))),
          d = twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C.1 Ξ A).toLinearMap }

/-- The piece of the proper induced span induced from `C`: the elements of
`leviProperInducedSpan σ B μ` lying in the span of `leviInducedTracesFrom σ B μ C`, as a
submodule of the proper induced span. -/
def leviInducedPiece (C : ProperRefinement E B) :
    Submodule ℂ (leviProperInducedSpan.{u, v, z} σ B μ) :=
  (Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)).comap
    (leviProperInducedSpan.{u, v, z} σ B μ).subtype

/-- Level `k` of the block filtration of the proper induced span: the sum of the pieces
`leviInducedPiece σ B μ C` over the proper refinements `C` of `B` with at least `k` blocks. -/
def leviInducedFiltration (k : ℕ) : Submodule ℂ (leviProperInducedSpan.{u, v, z} σ B μ) :=
  ⨆ C : ProperRefinement E B, ⨆ _ : k ≤ C.1.length, leviInducedPiece.{u, v, z} σ B μ C

/-- Level zero of the block filtration is the whole proper induced span: the pieces of all
proper refinements together span it. -/
theorem leviInducedFiltration_zero : leviInducedFiltration.{u, v, z} σ B μ 0 = ⊤ := by
  let U := leviProperInducedSpan.{u, v, z} σ B μ
  have hpiece (C : ProperRefinement E B) :
      Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) ≤ U := by
    apply Submodule.span_le.mpr
    intro d hd
    exact Submodule.subset_span ⟨C.1, C.2.1, C.2.2, hd⟩
  have hmap (C : ProperRefinement E B) : (leviInducedPiece.{u, v, z} σ B μ C).map U.subtype =
      Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) := by
    unfold leviInducedPiece
    apply Submodule.map_comap_eq_of_le
    rw [Submodule.range_subtype]
    exact hpiece C
  apply Submodule.map_injective_of_injective U.subtype_injective
  rw [Submodule.map_subtype_top]
  unfold leviInducedFiltration
  simp only [iSup_pos (Nat.zero_le _), Submodule.map_iSup, hmap]
  refine le_antisymm (iSup_le hpiece) (Submodule.span_le.mpr ?_)
  rintro d ⟨C, hCB, hlen, hd⟩
  exact (le_iSup (fun C => Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C))
    ⟨C, hCB, hlen⟩) (Submodule.subset_span hd)

/-- The Mackey relations for the families `CT` and `L` of test maps. With
`U = leviProperInducedSpan σ B μ`, there are endomorphisms `T C` of `U` and complex numbers
`a C D`, indexed by proper refinements of `B`, such that

* `T C x = x ∘ₗ (L C ∘ₗ CT C)` as distributions, for every `x` in `U`;
* the diagonal scalar `a C C` is nonzero;
* for `x` in the piece `leviInducedPiece σ B μ D`, the difference `T C x - a C D • x` lies in
  the filtration level `leviInducedFiltration σ B μ (D.1.length + 1)`;
* the product `T C * T D`, which applies `T D` first, lies in the complex span of the `T`. -/
def HasLeviJacquetMackeyRelations
    (CT : ∀ C : ProperRefinement E B, SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E))
    (L : ∀ C : ProperRefinement E B, SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)) :
    Prop :=
  let U := leviProperInducedSpan.{u, v, z} σ B μ
  ∃ (T : ProperRefinement E B → Module.End ℂ U)
    (a : ProperRefinement E B → ProperRefinement E B → ℂ),
    (∀ C (x : U), (T C x : Distribution (B.Levi E)) = (x : Distribution (B.Levi E)) ∘ₗ
      (L C ∘ₗ CT C)) ∧
    (∀ C, a C C ≠ 0) ∧
    (∀ C D (x : U), x ∈ leviInducedPiece.{u, v, z} σ B μ D →
      T C x - a C D • x ∈ leviInducedFiltration.{u, v, z} σ B μ (D.1.length + 1)) ∧
    (∀ C D, T C * T D ∈ Submodule.span ℂ (Set.range T))

end Pieces

/-- Rogawski (1988), Lemma 8.2 and §9, on the proper induced span of a Levi product of
`GL_n(E)`, for a cyclic extension `E/F` of a nonarchimedean local field of characteristic zero
and Haar measures `μs C` on the Levi products. For every family `CT` of induction transfers
(`IsLeviInductionTransfer`) and every family `L` of relative Jacquet transfers
(`IsLeviJacquetTransfer`), indexed by the proper refinements of `B`, the relations
`HasLeviJacquetMackeyRelations σ B (μs B) CT L` hold, with carriers in `Type z'`. -/
def TwistedLeviJacquetMackeyStatement.{u', v', z'} : Prop :=
  ∀ (F : Type u') [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v') [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hE : IsCyclicAlgebra σ l) →
    haveI : Module.Finite F E := hE.1
    letI : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
    haveI : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
    haveI : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
    haveI : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := fun C =>
      levi_locallyCompactSpace_of_finite F E C
    haveI : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) := fun C =>
      levi_totallyDisconnectedSpace_of_finite F E C
    ∀ (μs : ∀ C : BlockShape n, Measure (C.Levi E)) [∀ C, (μs C).IsHaarMeasure]
      (B : BlockShape n)
      (CT : ∀ C : ProperRefinement E B,
        SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E))
      (L : ∀ C : ProperRefinement E B,
        SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)),
      (∀ C, IsLeviInductionTransfer.{u', v', z'} σ B (μs B) C.1 (μs C.1) (CT C)) →
      (∀ C : ProperRefinement E B,
        IsLeviJacquetTransfer.{u', v', z'} σ (B := B) (C := C.1) C.2.1 (μs B) (μs C.1) (L C)) →
      HasLeviJacquetMackeyRelations.{u', v', z'} σ B (μs B) CT L

end Langlands.BaseChange.TwistedLeviPaleyWiener

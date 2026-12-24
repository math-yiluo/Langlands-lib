import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.Rational.SplitChevalleySystem

/-! # Root homomorphisms of the coroots for pinned dual groups

Every coroot of the split pairing has a nontrivial root homomorphism for the dual torus: the
matrices of the complex points of a root parametrization of the matched root of the pinning,
which exists for every root by the Chevalley system of the pinning. This is the converse half of
`PinnedDualGroup.RootsStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

/-- The complex points `c ↦ x(c)` of a root parametrization `x` of the pinning. -/
def rootParametrizationPoint {α : D.pinning.rootIndex} (x : D.pinning.RootParametrization α) :
    Multiplicative ℂ →* rationalPoints D.group :=
  MonoidHom.mk' (fun c => x.rationalPoint (toAdd c)) fun _ _ => x.rationalPoint_add _ _

/-- The matrices of the complex points of a root parametrization of the root matched with the
coroot `P.coroot k` form a root homomorphism of that coroot for `j(T̂)`. -/
theorem isDualRootHom_rootParametrization (k : I)
    (x : D.pinning.RootParametrization (D.datum.indexEquiv.symm k)) :
    IsDualRootHom L.group D.torusEmbedding (P.coroot k)
      (D.matrix.comp (D.rootParametrizationPoint x)) := by
  refine ⟨fun c => D.matrix_mem_group _, fun t c => ?_⟩
  have key := x.torus_equivariant (Over.mk (𝟙 _)) (D.torusPoint t)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (Multiplicative.toAdd c))
  rw [D.charValue_torusPoint k t, ← map_mul] at key
  simp only [MonoidHom.comp_apply, torusEmbedding, rootParametrizationPoint, MonoidHom.mk'_apply,
    rationalPoints.map_apply, toAdd_ofAdd]
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg D.matrix key

/-- Every coroot of `P` has a nontrivial root homomorphism for the dual torus `j(T̂)`. -/
theorem exists_isDualRootHom_coroot (k : I) :
    ∃ u : Multiplicative ℂ →* ComplexGL L.n, u ≠ 1 ∧
      IsDualRootHom L.group D.torusEmbedding (P.coroot k) u := by
  obtain ⟨x, -, -⟩ :=
    D.pinning.exists_chevalleySystem D.pinning.normalizedSimpleRootParametrizations
  refine ⟨D.matrix.comp (D.rootParametrizationPoint (x _)), fun h => ?_,
    D.isDualRootHom_rootParametrization k (x _)⟩
  have h1 := DFunLike.congr_fun h (ofAdd 1)
  apply (x (D.datum.indexEquiv.symm k)).rationalPoint_ne_one one_ne_zero
  apply D.matrix_injective
  simpa [rootParametrizationPoint] using h1

/-- A coroot of `P` admits a nontrivial root homomorphism for the dual torus. -/
theorem exists_isDualRootHom_of_mem_range_coroot
    {y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hy : y ∈ Set.range P.coroot) :
    ∃ u : Multiplicative ℂ →* ComplexGL L.n, u ≠ 1 ∧
      IsDualRootHom L.group D.torusEmbedding y u := by
  obtain ⟨k, rfl⟩ := hy
  exact D.exists_isDualRootHom_coroot k

end PinnedDualGroup

/-- `PinnedDualGroup.RootsStatement` follows from its forward half: a nonzero `y` with a
nontrivial root homomorphism is a coroot. -/
theorem PinnedDualGroup.roots_of_forward
    (hF : ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
      (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
      (b : P.Base) (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L)
      (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)), y ≠ 0 →
        (∃ u, u ≠ 1 ∧ IsDualRootHom L.group D.torusEmbedding y u) → y ∈ Set.range P.coroot) :
    PinnedDualGroup.RootsStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D y hy
  exact ⟨hF F K T I P b W L D y hy, D.exists_isDualRootHom_of_mem_range_coroot⟩

end Langlands.Endoscopy.Cover

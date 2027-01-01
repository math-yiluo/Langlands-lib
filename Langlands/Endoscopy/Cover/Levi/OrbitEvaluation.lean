import Langlands.Endoscopy.Cover.Levi.StabilizerArtin

/-! # Evaluation on orbits of cocharacters in finite splitting coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped Classical _root_.CategoryTheory.MonObj

universe u w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [IsGalois F K]

namespace SplittingCorrespondence

variable (E : IntermediateField F K)

/-- The actual restriction of scalars for a subfield of the splitting field. -/
abbrev induced := WeilGm.commGroupScheme (CommRingCat.of F) E

omit [FiniteDimensional F K] in
/-- Every embedding of `E` lands in `K` by normality. -/
theorem splits (x : E) : ((minpoly F x).map (algebraMap F K)).Splits := by
  rw [IntermediateField.minpoly_eq]
  exact Normal.splits (inferInstance : Normal F K) (x : K)

/-- The splitting by the embeddings of `E` into `K`. -/
theorem induced_split :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj (induced E)).toGrp :=
  ⟨E →ₐ[F] K, inferInstance, ⟨WeilGm.separableEmbeddingIso F E K (splits E)⟩⟩

/-- The basis cocharacter indexed by the inclusion into `K`. -/
def inclusionCocharacter :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj (induced E)) :=
  (WeilGm.separableEmbeddingCocharacterEquiv F E K (splits E)).symm (Pi.single E.val 1)

/-- The comparison on affine points, in the same units coordinates as for the absolute law. -/
def inducedUnits : Lie.AffinePoints (induced E).toGrp F ≃* Eˣ :=
  (Corepresented.affinePointsEquiv (WeilGm.functor (CommRingCat.of F) E)
    (WeilGm.corepresentableBy (CommRingCat.of F) E) (CommAlgCat.of F F)).trans
  (Units.mapEquiv (Algebra.TensorProduct.rid F F E).toMulEquiv)

end SplittingCorrespondence

open SplittingCorrespondence

/-- Induced normalization on all subextensions of `K`, including the existence
of a unit in `E` representing each reciprocity value. -/
def IsSplittingInduced [TopologicalSpace F] {W : Type w} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ) (L : SplittingCorrespondence q) : Prop :=
  ∀ (E : IntermediateField F K) (v : W), v ∈ E.fixingSubgroup.comap q.toMonoidHom →
    ∃ x : Eˣ, Units.map E.val.toMonoidHom x = art (E.fixingSubgroup.comap q.toMonoidHom) v ∧
      ∀ z, L (induced E) (WeilGm.isTorus_of_finite_separable F E) (induced_split E) z
        ((inducedUnits E).symm x) = AnalyticDual.character _ (z.val v) (.ofAdd (inclusionCocharacter E))

/-- Naturality transports the induced identity evaluation to every fixed cocharacter. -/
def OrbitEvaluationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [TopologicalSpace F] {W : Type w} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ) (L : SplittingCorrespondence q),
    IsSplittingCorrespondence q L → IsSplittingInduced q art L → IsOrbitNormalized q art L

end Langlands.Endoscopy.Cover

import Langlands.AlgebraicGeometry.NormalizationModuli
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-! # Reduced curve families from generically étale covers -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry

variable {Y X A S T D : Scheme.{u}}

/-- On a nonempty pure-dimensional scheme, the ambient dimension agrees with
the common dimension of its irreducible components. -/
theorem SchemeFiberGeometry.HasPureDimension.dim_eq {d : ℕ} [Nonempty X]
    (h : SchemeFiberGeometry.HasPureDimension X d) : topologicalKrullDim X = d := by
  apply le_antisymm
  · rw [topologicalKrullDim, Order.krullDim_eq_iSup_height]
    refine iSup_le fun Z => ?_
    obtain ⟨W, hW, inc⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (Z : Set X) Z.isIrreducible
    let C : IrreducibleCloseds X := ⟨W, hW.1, isClosed_of_mem_irreducibleComponents W hW⟩
    exact (WithBot.coe_le_coe.mpr (Order.height_mono (show Z ≤ C from inc))).trans
      ((height_le_topologicalKrullDim C).trans (h W hW).le)
  · obtain ⟨p⟩ := ‹Nonempty X›
    exact (h _ (irreducibleComponent_mem_irreducibleComponents p)).ge.trans
      (topologicalKrullDim_subspace_le X _)

namespace IsGenericallyEtaleCurveCover

/-- A flat scheme above a reduced Noetherian scheme is reduced if it is
étale above a dense open. -/
theorem reduced_of_dense_etale [AlgebraicGeometry.IsNoetherian X] [IsReduced X]
    (q : Y ⟶ X) [Flat q] (U : X.Opens) (hd : Dense (U : Set X)) (he : Etale (q ∣_ U)) :
    IsReduced Y := by
  have : IsSchemeTheoreticallyDominant U.ι := by
    rw [isSchemeTheoreticallyDominant_iff_isDominant, isDominant_iff, DenseRange, U.range_ι]
    exact hd
  have : IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U).ι :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict q U)
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced (q ⁻¹ᵁ U).toScheme :=
    SmoothReducedBase.isReduced_of_smooth_of_isReduced (q ∣_ U)
  have : QuasiCompact (q ⁻¹ᵁ U).ι := MorphismProperty.of_isPullback
    (isPullback_morphismRestrict q U) (inferInstance : QuasiCompact U.ι)
  exact IsSchemeTheoreticallyDominant.isReduced (q ⁻¹ᵁ U).ι

variable {q : Y ⟶ X} {x : X ⟶ A}

private theorem fiber_cover (h : IsGenericallyEtaleCurveCover q x)
    {r : T ⟶ Y} {g : D ⟶ X} {p : T ⟶ D} (sq : IsPullback r p q g)
    [AlgebraicGeometry.IsNoetherian D] [IsReduced D] (dimD : topologicalKrullDim D = 1)
    (hd : ∀ U : X.Opens, (∀ b : A, Dense (x.fiberι b ⁻¹' (U : Set X))) →
      Dense (g ⁻¹' (U : Set X))) :
    IsReduced T ∧ topologicalKrullDim T = 1 := by
  obtain ⟨_, _, _, hfin, hf, hs, U, he, hu⟩ := h
  have : IsFinite p := MorphismProperty.of_isPullback sq hfin
  have : Flat p := MorphismProperty.of_isPullback sq hf
  have : Surjective p := MorphismProperty.of_isPullback sq hs
  refine ⟨reduced_of_dense_etale p (g ⁻¹ᵁ U) (hd U hu) ?_, ?_⟩
  · have t := (isPullback_morphismRestrict p (g ⁻¹ᵁ U)).paste_vert sq.flip
    rw [← morphismRestrict_ι] at t
    exact MorphismProperty.of_isPullback (t.of_bot' (isPullback_morphismRestrict q U)).flip he
  · rw [← dimD]
    exact le_antisymm (topologicalKrullDim_le_of_isIntegralHom p)
      (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
        p p.continuous p.surjective (.inr (Flat.generalizingMap p)))

/-- The fibre of the base curve extended to the residue field of the new
parameter, mapped back to the original curve. -/
noncomputable def curveFiberToX (x : X ⟶ A) (a : S ⟶ A) (s : S) :
    pullback (x.fiberToSpecResidueField (a s)) (Spec.map (a.residueFieldMap s)) ⟶ X :=
  pullback.fst _ _ ≫ x.fiberι (a s)

/-- A generically étale finite flat cover as in `NormalizationModuliStatement`
is a reduced curve family after any change of parameters. -/
theorem reducedCurveFamily [AlgebraicGeometry.IsNoetherian A]
    (h : IsGenericallyEtaleCurveCover q x) (a : S ⟶ A) :
    IsReducedCurveFamily (pullback.snd (q ≫ x) a) := by
  have : IsFinite q := h.2.2.2.1
  have : Flat q := h.2.2.2.2.1
  have : Smooth x := h.2.1
  refine ⟨StacksIsProjective.of_isPullback (IsPullback.of_hasPullback _ _).flip
    ((Stacks.FiniteMorphismProjective.isProjective_of_isFinite q).comp h.1), inferInstance, ?_⟩
  intro s
  let b := a s
  let i := Spec.map (a.residueFieldMap s)
  let f := x.fiberToSpecResidueField b
  have : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback x (A.fromSpecResidueField b))
      (inferInstance : LocallyOfFiniteType x)
  have : QuasiCompact x := h.1.quasiCompact
  have : QuasiCompact f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback x (A.fromSpecResidueField b))
      (inferInstance : QuasiCompact x)
  have : Smooth f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback x (A.fromSpecResidueField b))
      (inferInstance : Smooth x)
  have : AlgebraicGeometry.IsNoetherian (pullback f i) := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨inferInstance, inferInstance⟩
  have : IsReduced (pullback f i) :=
    SmoothReducedBase.isReduced_of_smooth_of_isReduced (pullback.snd f i)
  have sq := (IsPullback.of_hasPullback (pullback.snd (q ≫ x) a)
    (S.fromSpecResidueField s)).paste_horiz (IsPullback.of_hasPullback (q ≫ x) a)
  rw [← a.SpecMap_residueFieldMap_fromSpecResidueField s] at sq
  have sx := (IsPullback.of_hasPullback f i).paste_horiz
    (IsPullback.of_hasPullback x (A.fromSpecResidueField b))
  change IsPullback (curveFiberToX x a s) (pullback.snd f i) x (i ≫ A.fromSpecResidueField b) at sx
  refine fiber_cover h (sq.of_bot' sx) ?_ ?_
  · let : Algebra (A.residueField b) (S.residueField s) := (a.residueFieldMap s).hom.toAlgebra
    have := (h.2.2.1 b).1
    exact (topologicalKrullDim_baseChange (A.residueField b) (S.residueField s)
      _ _ f (IsPullback.of_hasPullback f i)).trans (by simpa using (h.2.2.1 b).2.2.dim_eq)
  · intro U hu
    exact (hu b).preimage (pullback.fst f i).isOpenMap

end IsGenericallyEtaleCurveCover
end Langlands.AlgebraicGeometry

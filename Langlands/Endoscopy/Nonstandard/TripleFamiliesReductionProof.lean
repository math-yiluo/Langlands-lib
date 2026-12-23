import Langlands.Endoscopy.Nonstandard.TripleFamilies
import Langlands.Endoscopy.Weighted.PairedToralLabelProof

/-! # Matched measure families from transversals, orbit measures and centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

attribute [local instance] lieTopology lieMeasurable

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A B : DiagramPinned F K}

/-- Regularity is preserved by the toral transport of a triple. -/
theorem LeviTriple.toralRegular_lieMap [CharZero K] (T : LeviTriple A B)
    {X : ToralPoint A.datum K} (hX : ToralRegular X) : ToralRegular (T.lieMap X) := by
  obtain ⟨σ, hσ⟩ := Weighted.exists_matching_lines T.j
  intro j h0
  exact hX (σ j) ((Weighted.toralTransport_zero_iff _ X (hσ j)).mpr h0)

section Topology

variable [TopologicalSpace F]

local instance lieModuleTopology (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : IsModuleTopology F (Additive (lieKernel G F)) := ⟨rfl⟩

local instance lieBorel (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    BorelSpace (Additive (lieKernel G F)) := ⟨rfl⟩

local instance lieContinuousAdd (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : ContinuousAdd (Additive (lieKernel G F)) :=
  IsModuleTopology.toContinuousAdd F _

local instance lieContinuousSMul (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : ContinuousSMul F (Additive (lieKernel G F)) :=
  IsModuleTopology.toContinuousSMul F _

local instance lieTopAddGroup (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : IsTopologicalAddGroup (Additive (lieKernel G F)) :=
  IsModuleTopology.isTopologicalAddGroup F _

local instance centralizerTopAddGroup (Y : A.lie) :
    IsTopologicalAddGroup (centralizerLie A Y) :=
  Submodule.isTopologicalAddGroup _

/-- Every linear map between rational centralizers is continuous. -/
theorem continuous_centralizerLie (Y : A.lie) (Z : B.lie)
    (e : centralizerLie A Y →ₗ[F] centralizerLie B Z) : Continuous e := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((centralizerLie B Z).subtype.comp e)
  have hc : Continuous g := IsModuleTopology.continuous_of_linearMap g
  have he : (Subtype.val ∘ e : centralizerLie A Y → B.lie) = g ∘ Subtype.val := by
    funext V
    exact (LinearMap.congr_fun hg V).symm
  exact continuous_induced_rng.2 (he ▸ hc.comp continuous_subtype_val)

/-- Linear isomorphisms of rational centralizers as topological additive isomorphisms. -/
def centralizerHomeomorph {Y : A.lie} {Z : B.lie}
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) :
    centralizerLie A Y ≃ₜ+ centralizerLie B Z where
  toAddEquiv := e.toAddEquiv
  continuous_toFun := continuous_centralizerLie Y Z e.toLinearMap
  continuous_invFun := continuous_centralizerLie Z Y e.symm.toLinearMap

theorem measurable_centralizerLie {Y : A.lie} {Z : B.lie}
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) : Measurable e :=
  (continuous_centralizerLie Y Z e.toLinearMap).measurable

theorem isAddHaarMeasure_map_centralizerLie {Y : A.lie} {Z : B.lie}
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) (ρ : Measure (centralizerLie A Y))
    (hρ : ρ.IsAddHaarMeasure) : (ρ.map e).IsAddHaarMeasure :=
  (centralizerHomeomorph e).isAddHaarMeasure_map ρ

end Topology

/-- Finite transversals, orbit measures for every normalization and identified
centralizers give matched measure families. -/
theorem tripleFamiliesReduction : TripleFamiliesReductionStatement := by
  intro hreps hmeas hid F K _ _ _ _ _ _ _ _ _ A B T dg dh X hX hA hB
  have hXB := T.toLeviTriple.toralRegular_lieMap hX
  obtain ⟨OA⟩ := (hreps A X hX).2 hA
  obtain ⟨OB⟩ := (hreps B (T.toLeviTriple.lieMap X) hXB).2 hB
  choose g hg using fun i => (DiagramLieCoverTorus.mem_iff_vec A.pin X (OA.point i)).1
    (OA.reps.mem i)
  choose h hh using fun j => (DiagramLieCoverTorus.mem_iff_vec B.pin
    (T.toLeviTriple.lieMap X) (OB.point j)).1 (OB.reps.mem j)
  obtain ⟨Y₀, hY₀⟩ := hA
  obtain ⟨i₀, -⟩ := OA.reps.covers Y₀ hY₀
  obtain ⟨Z₀, hZ₀⟩ := hB
  obtain ⟨j₀, -⟩ := OB.reps.covers Z₀ hZ₀
  choose e he using fun i j => hid T.toLeviTriple X hX (OA.point i) (OB.point j) (g i) (h j)
    (hg i) (hh j)
  have hmA := fun i => hmeas A dg X hX (OA.point i) (OA.reps.mem i)
  have hmB := fun j => hmeas B dh (T.toLeviTriple.lieMap X) hXB (OB.point j) (OB.reps.mem j)
  let m₀ := (hmA i₀).1.some
  let ρ := m₀.dV
  have hρ : ρ.IsAddHaarMeasure := m₀.additive
  let κ := ρ.map (e i₀ j₀)
  have hκ : κ.IsAddHaarMeasure := isAddHaarMeasure_map_centralizerLie _ ρ hρ
  choose mA hmA' using fun i => (hmA i).2 (κ.map (e i j₀).symm)
    (isAddHaarMeasure_map_centralizerLie _ κ hκ)
  choose mB hmB' using fun j => (hmB j).2 (ρ.map (e i₀ j))
    (isAddHaarMeasure_map_centralizerLie _ ρ hρ)
  refine ⟨⟨OA.n, OA.point, OA.reps, mA⟩, ⟨OB.n, OB.point, OB.reps, mB⟩, fun i j => ?_⟩
  refine ⟨(e i j₀).trans ((e i₀ j₀).symm.trans (e i₀ j)), ⟨g i, h j, hg i, hh j, fun V => ?_⟩, ?_⟩
  · obtain ⟨U, hU⟩ := (he i j₀).1 V
    refine ⟨U, hU, ?_⟩
    have h₁ := ((he i j₀).2 V U).1 hU
    have h₂ : AtTorus A (g i₀) ((e i₀ j₀).symm (e i j₀ V)).val U :=
      ((he i₀ j₀).2 _ U).2 (by rwa [LinearEquiv.apply_symm_apply])
    exact ((he i₀ j).2 _ U).1 h₂
  · change (mA i).dV.map _ = (mB j).dV
    rw [hmA' i, hmB' j, Measure.map_map (measurable_centralizerLie _)
      (measurable_centralizerLie _), show κ = ρ.map (e i₀ j₀) from rfl,
      Measure.map_map ((measurable_centralizerLie _).comp (measurable_centralizerLie _))
      (measurable_centralizerLie _)]
    congr 1
    funext V
    simp

end Langlands.Endoscopy.Nonstandard

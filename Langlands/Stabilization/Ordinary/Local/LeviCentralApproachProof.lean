import Langlands.Stabilization.Ordinary.Local.LeviCentralApproach
import Langlands.GroupScheme.MultiplicativeRationalTopology
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Mathlib.Topology.Algebra.IsOpenUnits
import Langlands.Stabilization.Ordinary.Local.LeviRegularShiftProof
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-! # Approximation by strong regularity along a central cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Filter Topology Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem unitsNeighborhoodInfinite (F : Type) [Field F] [NumberField F] (v : Place F)
    (U : Set (AtPlace F v)ˣ) (hU : U ∈ 𝓝 1) : U.Infinite := by
  have : IsOpenUnits (AtPlace F v) := by
    cases v with
    | inl w => exact inferInstanceAs (IsOpenUnits w.Completion)
    | inr w => exact inferInstanceAs (IsOpenUnits (FiniteCompletion F w))
  have : PerfectSpace (AtPlace F v) := by
    cases v with
    | inl w =>
      let : NontriviallyNormedField w.Completion :=
        { (inferInstance : NormedField w.Completion) with
          non_trivial := by
            refine ⟨2, ?_⟩
            have h := (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
              (map_zero (NumberField.InfinitePlace.Completion.extensionEmbedding w)) (2 : w.Completion)
            rw [← h]
            norm_num only [map_ofNat, Complex.norm_ofNat] }
      exact inferInstanceAs (PerfectSpace w.Completion)
    | inr w =>
      let := Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
      exact inferInstanceAs (PerfectSpace (FiniteCompletion F w))
  apply Set.Infinite.of_image Units.val
  exact infinite_of_mem_nhds _ (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap.image_mem_nhds hU)

private theorem centralAfterExtension {S S' : Scheme} (b : S' ⟶ S) (G : GroupScheme S)
    (z : Over.mk (𝟙 S) ⟶ G.X) (hz : z ∈ (center G).carrier (Over.mk (𝟙 S))) :
    baseChangeSectionHom b G z ∈ (center ((GroupScheme.baseChange b).obj G)).carrier
      (Over.mk (𝟙 S')) := by
  rw [center_baseChange, SubgroupFunctor.mem_baseChange]
  have h := (center G).comp_mem (Over.homMk b (by simp) :
    (Over.map b).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S)) hz
  convert h using 1
  apply Over.OverMorphism.ext
  exact baseChangeSectionHom_fst b G z

private theorem continuousCentralShift {K : Type} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] (M : Component K)
    (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ M.G) :
    Continuous (fun u : Kˣ => rationalPoints.map ψ
      ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm u)) := by
  let := M.reductive.isAffineHom
  let := isAffine_of_isAffineHom M.G.X.hom
  let : TopologicalSpace (RationalPoint K (Gm (Spec (CommRingCat.of K))).X) :=
    rationalPointTopology K (Gm (Spec (CommRingCat.of K))).X
  exact (continuous_rationalPointMap K ψ.hom.hom).comp
    (Gm.continuous_affinePointsEquiv_symm_rational (k := K))

/-- Scalar units provide central shifts simultaneously controlling the point
and its continuous parameter. -/
theorem leviCentralApproach : LeviCentralApproachStatement.{s} := by
  intro F _ _ v H G j hj Y _ p hp i a U hU V hV
  obtain ⟨χ, hχ⟩ := hj i
  obtain ⟨ψ, _, hc, hr⟩ := leviRegularShift _ (H.C i) (G i) (j i) χ hχ
  obtain ⟨hm, hg⟩ := hr a.val a.property
  let e := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of (AtPlace F v))))).symm
  let z := fun u : (AtPlace F v)ˣ => rationalPoints.map ψ (e u)
  let b : (AtPlace F v)ˣ → H.Reg i := fun u => ⟨z u * a.val, hm (e u)⟩
  have h1 : z 1 = 1 := by simp only [z, map_one]
  have hb : b 1 = a := Subtype.ext (show z 1 * a.val = a.val by rw [h1, one_mul])
  have hz : Continuous z := continuousCentralShift (H.C i) ψ
  let := (H.C i).isTopologicalGroup_points
  have hb' : Continuous b := (hz.mul continuous_const).subtype_mk _
  have h₁ : z ⁻¹' U ∈ 𝓝 1 := (hz.tendsto 1) (by rwa [h1])
  have h₂ : {u | p ⟨i, b u⟩ ∈ V} ∈ 𝓝 1 := ((hp i).comp hb').tendsto 1
    (by simpa only [Function.comp_apply, hb] using hV)
  have hgood := e.injective.tendsto_cofinite.eventually hg
  obtain ⟨u, ⟨hu, hv⟩, h⟩ := (unitsNeighborhoodInfinite F v _ (inter_mem h₁ h₂)).exists_notMem_finite
    (eventually_cofinite.mp hgood)
  have hcen : z u ∈ (center (H.C i).G).carrier (Over.mk (𝟙 _)) := hc _ (e u)
  exact ⟨z u, hu, commute_of_mem_center hcen,
    commute_of_mem_center (centralAfterExtension _ _ _ hcen), b u, rfl, not_not.mp h, hv⟩

end Langlands.Stabilization.Ordinary.Local

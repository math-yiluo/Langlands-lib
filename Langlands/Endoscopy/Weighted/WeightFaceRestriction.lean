import Langlands.Endoscopy.Weighted.WeightFaceIntegral

/-! # Separating the ambient splitting from centralizer descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory GMFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped RealInnerProductSpace ValuativeRel CategoryTheory.MonObj
open Classical

universe u w
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

attribute [local instance] weightFacePointTop weightFacePointGroup weightFacePointMeas
  weightFacePointBorel weightFacePointLocal

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The factor of the ambient face before projection to the centralizer Levis. -/
def restrictedWeight (g' : rationalPoints G') (Q : Finset E) : ℂ :=
  twistedWeight (leviRoots R' Q) b (fun S => C.restrictedHeight g' (Q ∪ S))

section Volume

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Only the ambient arrangement needs to be a root system for this splitting. -/
theorem weight_vertex_eq_sum_restrictedWeight (hS : SplittingAtZeroStatement.{w})
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (g' : rationalPoints G') (y : rationalPoints G)
    (hpos : IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * y)))
    (hH : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g')) :
    (arthurWeight volume (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * y)) : ℂ) =
      ∑ Q ∈ faces R' b, C.restrictedWeight g' Q *
        splittingFunction R' b Q (faceHeight R' b (C.differenceHeight g' y) Q) := by
  have hK : IsOrthogonalHeights R' b (C.differenceHeight g' y) := by
    have h := (isOrthogonalHeights_of_neg hpos).sub (isOrthogonalHeights_of_neg hH)
    rwa [C.ambientHeight_map_mul, add_sub_cancel_left] at h
  rw [C.weight_vertex hR' hb _ hpos, C.ambientHeight_map_mul]
  exact twistedWeight_add_of_splitting hS hR' hb (isOrthogonalHeights_of_neg hH) hK

/-- Integrate the splitting over the original compact, leaving the restricted
weight outside each face integral. -/
theorem integral_weight_vertex_eq_sum_restrictedWeight (hS : SplittingAtZeroStatement.{w})
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (K : Set (rationalPoints G))
    (ho : IsOpen K) (hc : IsCompact K) (g' : rationalPoints G') (s : rationalPoints G)
    (hpos : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s * x))))
    (hH : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g')) :
    ∫ x in K, (arthurWeight volume
        (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ)
        ∂(RationalLie.groupHaar B) =
      ∑ Q ∈ faces R' b, C.restrictedWeight g' Q *
          ∫ x in K, splittingFunction R' b Q
            (faceHeight R' b (C.differenceHeight g' (s * x)) Q) ∂(RationalLie.groupHaar B) := by
  rw [setIntegral_congr_fun ho.measurableSet fun x hx =>
    C.weight_vertex_eq_sum_restrictedWeight hS hR' hb g' (s * x) (hpos x hx) hH]
  rw [integral_finsetSum _ fun Q _ =>
    (C.integrableOn_splittingFunction_faceHeight Q K ho.measurableSet hc g' s).const_mul _]
  simp_rw [integral_const_mul]

end Volume
end CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E}

/-- Restriction to simultaneous faces works for two arrangements by perturbing
against the union of the two sets of roots. -/
theorem HeightsUnder.simultaneous_face (hR' : IsRootSet R') (hR : IsRootSet R)
    (hba : b ≤ a) {H' : Finset E → b} {H : Finset E → a} (hunder : HeightsUnder R' R b a H' H)
    {q : E} (hq : q ∈ b) :
    HeightsUnder (leviRoots R' (posSet R' q)) (leviRoots R (posSet R q)) b a
      (fun S => H' (posSet R' q ∪ S)) (fun S => H (posSet R q ∪ S)) := by
  intro h hh S hS hsub
  obtain ⟨t, ht, hboth⟩ := exists_pos_perturb (R' ∪ R) q h
  have hsign := fun r (hr : r ∈ R') => hboth r (Finset.mem_union_left _ hr)
  have hreg : IsRegular R' b (q + t • h) := by
    refine ⟨b.add_mem hq (b.smul_mem t hh.1), fun r hr hr0 => ?_⟩
    rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
    · exact ((hsign r hr).2 hn).ne
    · rw [inner_add_right, real_inner_smul_right, hz, zero_add]
      exact mul_ne_zero ht.ne' (hh.2 r ((mem_leviRoots_posSet hR').mpr ⟨hr, hz⟩) hr0)
    · exact ((hsign r hr).1 hp).ne'
  have hpos : posSet R' (q + t • h) = posSet R' q ∪ posSet (leviRoots R' (posSet R' q)) h := by
    ext r
    simp only [Finset.mem_union, mem_posSet, mem_leviRoots_posSet hR']
    by_cases hr : r ∈ R'
    · simp only [hr, true_and]
      rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
      · simp [hn.not_gt, hn.ne, ((hsign r hr).2 hn).not_gt]
      · simp [hz, inner_add_right, real_inner_smul_right, ht]
      · simp [hp, (hsign r hr).1 hp]
    · simp [hr]
  have hQ' : posSet R q ∈ faces R a := mem_faces_iff.mpr ⟨q, hba hq, rfl⟩
  have hS' : posSet R q ∪ S ∈ parabolics R a := union_mem_parabolics hR hQ' hS
  have hsub' : posSet R (q + t • h) ⊆ posSet R q ∪ S := by
    intro r hr
    obtain ⟨hrR, hrp⟩ := mem_posSet.mp hr
    rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
    · exact absurd hrp ((hboth r (Finset.mem_union_right _ hrR)).2 hn).not_gt
    · refine Finset.mem_union_right _ (hsub (mem_posSet.mpr ⟨(mem_leviRoots_posSet hR).mpr
        ⟨hrR, hz⟩, ?_⟩))
      rw [inner_add_right, real_inner_smul_right, hz, zero_add] at hrp
      exact pos_of_mul_pos_right hrp ht.le
    · exact Finset.mem_union_left _ (mem_posSet.mpr ⟨hrR, hp⟩)
  have key := hunder (q + t • h) hreg _ hS' hsub'
  rw [hpos] at key
  exact key

/-- On each simultaneous face the ambient factor descends for any centralizer
root system realizing the projected heights and the containment of central spaces. -/
theorem HeightsUnder.descent_on_face (hR' : IsRootSet R') (hb : IsLeviSpace R' b)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hba : b ≤ a)
    {H' : Finset E → b} {H : Finset E → a}
    (hunder : HeightsUnder R' R b a H' H)
    (hH' : IsPositiveOrthogonalSet R' b (-H')) (hH : IsPositiveOrthogonalSet R a (-H))
    {q : E} (hq : q ∈ b)
    (hz : centralSpace (leviRoots R' (posSet R' q)) ≤ centralSpace (leviRoots R (posSet R q)))
    {ξ : E} (hξ : IsTransverseOffset (leviRoots R (posSet R q)) b a ξ) :
    twistedWeight (leviRoots R' (posSet R' q)) b (fun S => H' (posSet R' q ∪ S)) =
      descentWeight (leviRoots R (posSet R q)) b (centralSpace (leviRoots R' (posSet R' q))) a
        ξ (fun S => H (posSet R q ∪ S)) := by
  have hQ : posSet R' q ∈ faces R' b := mem_faces_iff.mpr ⟨q, hq, rfl⟩
  have hQ' : posSet R q ∈ faces R a := mem_faces_iff.mpr ⟨q, hba hq, rfl⟩
  exact twistedWeight_eq_sum_descent weightHull.{w} WeightProjection.weightProjection.{w}
    (isRootSet_leviRoots hR' hQ) (isLeviSpace_leviRoots_of_mem_faces hR' hb hQ)
    (isRootSet_leviRoots hR hQ') (isLeviSpace_leviRoots_of_mem_faces hR ha hQ') hba hz
    (isPositiveOrthogonalSet_face hR' hQ hH') (isPositiveOrthogonalSet_face hR hQ' hH)
    (hunder.simultaneous_face hR' hR hba hq) hξ

end Langlands.Endoscopy.Weighted

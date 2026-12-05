import Langlands.Cohomology.ArtinComparison.BoundedCoveringPointEquiv

/-! # The topology of the algebraization of a bounded covering algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (localValue localValue_openOver)
open Langlands.AlgebraicGeometry.PointManifold.Analytic
  (regularEvaluation continuous_iff_regularEvaluation)

namespace Langlands.Cohomology.ArtinComparison

variable {X Y R : Over (Spec (.of ℂ))}
variable {j : X ⟶ R} [IsOpenImmersion j.left]
variable {T : TopCat} {π : T ⟶ complexPoints X}
variable {q : Y ⟶ X} [IsAffineHom q.left]
variable (hπ : IsCoveringMap π) (hs : Function.Surjective π)
variable (hf : ∀ x, Finite {t : T // π t = x})
variable (comparison : FiniteGAGAComparison (boundedCoveringSheafScalar j π) j q)

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)
local notation "e" => boundedCoveringPointEquiv hπ hs hf comparison

private theorem continuousOn_algebraizationValue {U : X.left.Opens}
    (hU : IsAffineOpen U) (a : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    ContinuousOn (fun t => complexLocalValue Y (q.left ⁻¹ᵁ U) a (e t))
      ((π : T → complexPoints X) ⁻¹' (complexZariskiOpen X U : Set (complexPoints X))) := by
  let V := complexZariskiOpen R (j.left ''ᵁ U)
  let b : boundedCoveringSections j π V := comparison.sectionMap U a
  obtain ⟨f, hfunction, he⟩ := b.2
  apply ContinuousOn.congr (f := f)
  · intro t ht
    let x : complexZariskiOpen X U := ⟨π t, ht⟩
    obtain ⟨g, hg, hfg⟩ := hfunction.1 t (complexZariskiOpen_map_mem_image j x)
    exact ((hg.continuousAt.comp π.hom.continuous.continuousAt).congr hfg.symm).continuousWithinAt
  · intro t ht
    change complexLocalValue Y (q.left ⁻¹ᵁ U) a (e t) = f t
    rw [boundedCoveringPointEquiv_apply_affine hπ hs hf comparison hU t ht,
      boundedCoveringComplexFibreEquiv_eval]
    exact (congrFun (congrFun he _) _).symm

theorem continuous_boundedCoveringPointEquiv : Continuous e := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have htTop : π t ∈ complexZariskiOpen X ⊤ := by
    change ((rationalPointEquiv ℂ X).symm (π t)).left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.left.Opens)
    exact Set.mem_univ _
  obtain ⟨U, hU, ht, _⟩ := exists_isAffineOpen_mem_complexZariskiOpen htTop
  let S := (π : T → complexPoints X) ⁻¹' (complexZariskiOpen X U : Set (complexPoints X))
  have hS : IsOpen S := (complexZariskiOpen X U).isOpen.preimage π.hom.continuous
  apply ContinuousOn.continuousAt (s := S) _ (hS.mem_nhds ht)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let W := q.left ⁻¹ᵁ U
  have hW : IsAffineOpen W := IsAffineHom.isAffine_preimage _ hU
  let : IsAffine (openOver ℂ Y W).left := hW
  let : TopologicalSpace (RingPoint ℂ Y ℂ) := schemePointTopology ℂ Y ℂ
  let z : S → RingPoint ℂ (openOver ℂ Y W) ℂ := fun s =>
    openPointLift ℂ Y ℂ W (e s.1) (by
      apply (range_subset_open_iff_closedPoint ℂ Y ℂ W _).mpr
      have hmem : e s.1 ∈ complexZariskiOpen Y W :=
        (complexZariskiOpen_mem_map q).mp
          ((boundedCoveringPointEquiv_over hπ hs hf comparison s.1).symm ▸ s.2)
      let y : RingPoint ℂ Y ℂ := e s.1
      change ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W at hmem
      rwa [rationalPointEquiv_symm_left ℂ Y y] at hmem)
  have hz (s : S) : openPointMap ℂ Y ℂ W (z s) = e s.1 := openPointMap_lift ℂ Y ℂ W _ _
  have hzc : Continuous z := by
    apply (continuous_iff_regularEvaluation z).mpr
    intro b
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).2 b
    have hv (s : S) :
        regularEvaluation (z s) (W.ι.appLE W ⊤ W.ι_preimage_self.ge a) =
          complexLocalValue Y W a (e s.1) := by
      let r := (rationalPointEquiv ℂ (openOver ℂ Y W)).symm (z s)
      have hv := localValue_openOver W W le_rfl a r
      have hr : rationalPointEquiv ℂ (openOver ℂ Y W) r = z s := Equiv.apply_symm_apply _ _
      rw [hr] at hv
      have hnat := rationalPointEquiv_natural ℂ (openOverι ℂ Y W) r
      rw [hr] at hnat
      change rationalPointEquiv ℂ Y (r ≫ openOverι ℂ Y W) = openPointMap ℂ Y ℂ W (z s) at hnat
      rw [hz] at hnat
      change _ = localValue Y W a ((rationalPointEquiv ℂ Y).symm (e s.1))
      rw [← hnat, Equiv.symm_apply_apply]
      exact hv.symm
    simp only [hv]
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_algebraizationValue hπ hs hf comparison hU a)
  exact ((isOpenEmbedding_schemeAffineChart ℂ ℂ Y ⟨W, hW⟩).continuous.comp hzc).congr hz

/-- The point bijection is a homeomorphism when the complex points of the
algebraization are a local homeomorphism over the base. -/
def boundedCoveringHomeomorph (hq : IsLocalHomeomorph (complexMap q)) :
    T ≃ₜ complexPoints Y := by
  have hcont := continuous_boundedCoveringPointEquiv hπ hs hf comparison
  have hcomp : IsLocalHomeomorph ((complexMap q) ∘ e) := by
    have he : (complexMap q) ∘ e = π := funext (boundedCoveringPointEquiv_over hπ hs hf comparison)
    rw [he]
    exact hπ.isLocalHomeomorph
  exact (e).toHomeomorphOfContinuousOpen hcont (hcomp.of_comp hq hcont).isOpenMap

theorem boundedCoveringHomeomorph_over (hq : IsLocalHomeomorph (complexMap q)) (t : T) :
    complexMap q (boundedCoveringHomeomorph hπ hs hf comparison hq t) = π t :=
  boundedCoveringPointEquiv_over hπ hs hf comparison t

end Langlands.Cohomology.ArtinComparison

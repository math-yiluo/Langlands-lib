import Langlands.AbelianScheme.OmegaMinimalOpenStatement
import Langlands.AbelianScheme.InvariantFrameTransfer
import Langlands.AbelianScheme.WeakNeronClosedFibrePoint
import Langlands.AlgebraicGeometry.SmoothDvrFrameEtale

/-! # The ω-minimal open part of a weak Néron model -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open NeronModelInfra Langlands.Scheme Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
  Langlands.AlgebraicGeometry.SmoothDvrFrameCharts

/-- A weak Néron model `W` of an abelian variety has an open part `U`, containing the generic
fibre and meeting the special fibre, on which every extension of a family of translations is
flat. The proof adapts the order comparison of BLR §4.3, Lemma 1, and the minimum in the proof of
Proposition 2 (i) to one given model and an arbitrary smooth parameter scheme. -/
theorem omegaMinimalOpen : OmegaMinimalOpenStatement.{u} := by
  intro R K _ _ _ _ _ _ B W hsm _ _ hqc e hW
  classical
  have := hsm
  have := hqc
  obtain ⟨κ, _, E', -, hOver⟩ := exists_translationInvariantFrame_of_iso B e
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hne := exists_closedFibre_point_of_weakNeronMappingProperty R K B W e hW
  obtain ⟨N, hN, hwN, eta, U, n₀, hU₁, hU₂, hU₃⟩ := exists_frame_minimal_open K W E' hπ hne
  refine ⟨U, hU₁, hU₂, fun Z z hz a V v hgen => ?_⟩
  have := hz
  let pZ : V.toScheme ⟶ Z := V.ι ≫ pullback.fst z (U.ι ≫ W.hom)
  let x : V.toScheme ⟶ W.left := V.ι ≫ pullback.snd z (U.ι ≫ W.hom) ≫ U.ι
  have hx : x ≫ W.hom = pZ ≫ z := by
    simp only [x, pZ, Category.assoc, pullback.condition]
  have hv : v.1 ≫ W.hom = pZ ≫ z := by
    simp only [pZ, Category.assoc]
    exact v.2
  have hgraph : graphMap W z pZ x hx = V.ι ≫ pullback.map z (U.ι ≫ W.hom) z W.hom (𝟙 Z) U.ι
      (𝟙 _) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp [graphMap, x, pZ]
  have : IsOpenImmersion (graphMap W z pZ x hx) := by
    rw [hgraph]
    infer_instance
  have : Smooth (pullback.fst z (U.ι ≫ W.hom)) :=
    MorphismProperty.pullback_fst (P := @Smooth) _ _ inferInstance
  have : Smooth pZ := by
    simp only [pZ]
    infer_instance
  have : Flat (srcOver z pZ).hom := by
    change Flat (pZ ≫ z)
    infer_instance
  have hp : srcIncl K z pZ ≫ V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z =
      srcHom K z pZ ≫ specGenericFibreInclusion R K := by
    rw [show V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z = (srcOver z pZ).hom from
      (Category.assoc _ _ _).symm]
    exact pullback.condition
  let f : Over.mk (srcHom K z pZ) ⟶
      (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk z) :=
    Over.homMk (pullback.lift (srcIncl K z pZ ≫ V.ι ≫ pullback.fst z (U.ι ≫ W.hom))
      (srcHom K z pZ) (by simpa only [Over.mk_hom, Category.assoc] using hp))
      (pullback.lift_snd _ _ _)
  let ξ : Over.mk (srcHom K z pZ) ⟶ (Over.pullback (specGenericFibreInclusion R K)).obj W :=
    Over.homMk (pullback.lift (srcIncl K z pZ ≫ V.ι ≫ pullback.snd z (U.ι ≫ W.hom) ≫ U.ι)
      (srcHom K z pZ) (by
        simp only [Category.assoc]
        rw [← pullback.condition]
        simpa only [Category.assoc] using hp))
      (pullback.lift_snd _ _ _)
  let vK : srcFibre K z pZ ⟶ genericFibre K W := (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[B.X] ≫ e.hom).left
  have hvK : srcIncl K z pZ ≫ v.1 = vK ≫ genericInclusion K W :=
    hgen (srcFibre K z pZ) (srcHom K z pZ) (srcIncl K z pZ) hp
  have hvK' : vK ≫ genericHom K W = srcHom K z pZ :=
    Over.w (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[B.X] ≫ e.hom)
  have hxU : ∀ y, x y ∈ U := fun y => by
    simp only [x, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact (pullback.snd z (U.ι ≫ W.hom) (V.ι y)).2
  exact mem_and_flat K W N hN eta z pZ x hx v.1 hv E' vK hvK hvK'
    (fun wv wx _ h h' k => hOver f a ξ wv wx h h' k) hπ hwN U n₀ hU₁ hU₃ hxU

end Langlands.AbelianScheme

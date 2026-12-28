import Langlands.Endoscopy.Weighted.ShiftRepresentatives
import Langlands.Endoscopy.Weighted.CentralDiagrams
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.Endoscopy.Weighted.ClassQuotient

/-! # Central diagram restrictions on pinned tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

universe u v
variable {K : Type v} [Field K] {F : Type u} [Field F] {I J : Type} [Fintype I] [Fintype J]
  {G H L : GroupScheme (Spec (CommRingCat.of K))}

variable [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] {X : Type*}
  {Q : TwistedSpace (rationalPoints H) X} {U : PinningClasses H Q}
  {θ : G ≅ G} {C : ShiftCoordinates K I} (W : U.PinnedLevi L C.T θ)

namespace PinningClasses.PinnedLevi

omit [Fintype I] in
/-- The simple-root equations on the central coordinates give scheme centrality. -/
theorem central_point (a : rationalPoints C.T.toGrp) :
    rationalPoints.map (W.k ≫ W.p.inclusion) a ∈ schemeCenterPoints L := by
  have hz : ∀ χ ∈ Submodule.span ℤ (W.p.rootDatum.root '' W.p.base.support),
      characterLattice.comapHom W.k χ = 0 := by
    intro χ hχ
    induction hχ using Submodule.span_induction with
    | mem _ h => obtain ⟨i, hi, rfl⟩ := h; exact W.central ⟨i, hi⟩
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
    | smul n x _ hx => rw [map_zsmul, hx, smul_zero]
  refine (splitRootKernelCenter K L _ W.p.inclusion W.p.isConnectedReductive W.p.isSplitTorus
    W.p.isMaximalTorus _ _).mpr ⟨a ≫ W.k.hom.hom, ?_, ?_⟩
  · simp [rationalPoints.map_apply]
  intro β hβ
  rw [← W.p.isRootDatum.2.1] at hβ
  obtain ⟨b, rfl⟩ := hβ
  rw [characterLattice.pointCharacters_comp_hom, hz _ (W.p.base.root_mem_span_int b)]
  exact map_one _

end PinningClasses.PinnedLevi

namespace Unramified.DiagramCoordinates
variable (B : ShiftCoordinates K J) (j : B.T.toGrp ⟶ U.pin.torus.toGrp) (D : J → I → ℤ)
  (E : DiagramCoordinates W.twist (Iso.refl H))

/-- The restriction of the diagram on the central subtorus is the map
with the prescribed matrix, in the fixed pinning coordinates. -/
structure Restriction where
  a : C.T.toGrp ⟶ E.src.T.toGrp
  src : a ≫ E.src.j = W.k ≫ W.p.inclusion
  tgt : a ≫ E.ξ ≫ E.tgt.j = C.matrixMap B D ≫ j ≫ U.pin.inclusion

private theorem comp_point {A B D : GroupScheme (Spec (CommRingCat.of K))}
    (a : A ⟶ B) (b : B ⟶ D) (x : rationalPoints A) :
    rationalPoints.map (a ≫ b) x = rationalPoints.map b (rationalPoints.map a x) := by
  simp [rationalPoints.map_apply]

theorem Restriction.matches (h : E.Restriction W B j D) (emb : F →+* K) (r : Torus F I) :
    E.Matches (rationalPoints.map (W.k ≫ W.p.inclusion) (C.point emb r))
      (rationalPoints.map U.pin.inclusion (rationalPoints.map j (B.point emb (torusMap D r)))) := by
  refine ⟨rationalPoints.map h.a (C.point emb r), ?_, ?_⟩
  · rw [← comp_point, h.src]
  · rw [← comp_point, h.tgt, comp_point, C.map_point emb B _ D (C.matrixMap_pull B D),
      comp_point]

end Unramified.DiagramCoordinates
end Langlands.Endoscopy.Weighted

import Langlands.AbelianScheme.NodalPicardKernelStatement
import Langlands.AbelianScheme.Pinching.Graph
import Langlands.AbelianScheme.Pinching.LocalUnits
import WeilConjectures.AlgebraicGeometry.Picard.RationalPoint

/-! # The split torus of line bundles trivial on the normalization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme
namespace NodalNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

/-- Every global unit on a base-changed component comes from the test scheme. -/
theorem surjective_componentUnits (T : Over (Spec (.of k))) (i : Fin D.numComponents) :
    Function.Surjective (Units.map (pullback.snd (D.c i) T.hom).appTop.hom.toMonoidHom) := by
  let : (D.C i).Over (Spec (.of k)) := ⟨D.c i⟩
  have : IsProper (D.C i ↘ Spec (.of k)) := (D.isSmoothProperCurve i).2.1
  have : GeometricallyConnected (D.C i ↘ Spec (.of k)) := (D.isSmoothProperCurve i).2.2
  have : SmoothOfRelativeDimension 1 (D.C i ↘ Spec (.of k)) := (D.isSmoothProperCurve i).1
  have : Smooth (D.C i ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyReduced (D.C i ↘ Spec (.of k)) := Smooth.geometricallyReduced _
  have : IsIso (pushforwardUnitMap (pullback.snd (D.c i) T.hom)) :=
    isIso_pushforwardUnitMap_pullback_snd (X := D.C i) T
  exact (Units.map_bijective (bijective_appTop_of_isIso_pushforwardUnitMap _)).surjective

variable [IsSeparated p]

/-- Gluing the trivial bundles on the components with the prescribed ratios at the nodes. -/
def glueUnits (T : Over (Spec (.of k))) : (Fin D.numNodes → Γ(T.left, ⊤)ˣ) →* (pullback p T.hom).Pic :=
  MonoidHom.mk' ((D.pinching T).pic (D.isPinching T) (D.hasLocalUnits T))
    ((D.pinching T).pic_mul (D.isPinching T) (D.hasLocalUnits T))

private abbrev Coordinate {n : ℕ} (F : Finset (Fin n)) :=
  ULift.{u} (Fin (Fintype.card {e : Fin n // e ∉ F}))

private def coordinateEquiv {n : ℕ} (F : Finset (Fin n)) :
    {e : Fin n // e ∉ F} ≃ Coordinate.{u} F := (Fintype.equivFin _).trans Equiv.ulift.symm

private abbrev edgeTorus {n : ℕ} (F : Finset (Fin n)) := splitTorus (Spec (.of k)) (Coordinate.{u} F)

/-- Torus coordinates give branch ratios by assigning the identity to the selected edges. -/
private def torusRatios {n : ℕ} (F : Finset (Fin n)) (T : Over (Spec (.of k))) :
    (T ⟶ (edgeTorus (k := k) F).X) →* (Fin n → Γ(T.left, ⊤)ˣ) :=
  MonoidHom.mk' (fun x e ↦ if h : e ∈ F then 1 else
    splitTorus.pointsEquiv _ T x (coordinateEquiv F ⟨e, h⟩)) fun x y ↦ by
      funext e
      by_cases he : e ∈ F <;> simp [he]

private theorem torusRatios_injective {n : ℕ} (F : Finset (Fin n)) (T : Over (Spec (.of k))) :
    Function.Injective (torusRatios F T) := by
  intro x y h
  apply (splitTorus.pointsEquiv _ T).injective
  funext i
  obtain ⟨⟨e, he⟩, rfl⟩ := (coordinateEquiv F).surjective i
  simpa [torusRatios, he] using congrFun h e

private theorem exists_torusRatios {n : ℕ} (F : Finset (Fin n)) (T : Over (Spec (.of k)))
    (w : Fin n → Γ(T.left, ⊤)ˣ) (hw : ∀ e ∈ F, w e = 1) :
    ∃ x, torusRatios F T x = w := by
  let v (i : Coordinate.{u} F) := w ((coordinateEquiv F).symm i).val
  refine ⟨(splitTorus.pointsEquiv _ T).symm v, funext fun e ↦ ?_⟩
  by_cases he : e ∈ F
  · simp [torusRatios, he, hw e he]
  · simp [torusRatios, he, v]

private def torusFamily (F : Finset (Fin D.numNodes)) :
    (pullback p (edgeTorus (k := k) F).X.hom).Pic :=
  D.glueUnits _ (torusRatios F _ (𝟙 _))

private theorem torusFamily_pullback (F : Finset (Fin D.numNodes)) (T : Over (Spec (.of k)))
    (x : T ⟶ (edgeTorus (k := k) F).X) :
    Scheme.Pic.map (baseChangeMap p x) (D.torusFamily F) = D.glueUnits T (torusRatios F T x) := by
  refine ((D.pinchingMap x).pic_map (torusRatios F _ (𝟙 _)) (D.isPinching _) (D.isPinching T)
    (D.hasLocalUnits _) (D.hasLocalUnits T)).trans ?_
  apply congrArg (D.glueUnits T)
  funext e
  change Units.map x.left.appTop.hom.toMonoidHom (torusRatios F _ (𝟙 _) e) = torusRatios F T x e
  by_cases he : e ∈ F
  · simp [torusRatios, he]
  · have h := congrFun (splitTorus.pointsEquiv_naturality (Coordinate F) x (𝟙 _)) (coordinateEquiv F ⟨e, he⟩)
    simpa [torusRatios, he, splitTorus.unitsRestrict] using h.symm

omit [IsSeparated p] in
/-- The two branches identify the base classes on adjacent components. -/
private theorem exists_common_class [ConnectedSpace X] (T : Over (Spec (.of k)))
    (L : (pullback p T.hom).Pic) (hL : ∀ i, Scheme.Pic.map (D.baseChange i T) L ∈
      (Scheme.Pic.mapHom (pullback.snd (D.c i) T.hom)).range) :
    ∃ M : T.left.Pic, ∀ i, Scheme.Pic.map (D.baseChange i T) L =
      Scheme.Pic.map (pullback.snd (D.c i) T.hom) M := by
  choose a ha using hL
  have hb (b : Bool) (e : Fin D.numNodes) : a (D.branch b e) = Scheme.Pic.map ((D.pinching T).τ e) L := by
    have H := congrArg (Scheme.Pic.map (D.branchSection T b e)) (ha (D.branch b e))
    rw [Scheme.Pic.mapHom_apply, ← Scheme.Pic.map_comp, D.branchSection_snd, Scheme.Pic.map_id,
      ← Scheme.Pic.map_comp] at H
    exact H.trans (congrArg (fun f ↦ Scheme.Pic.map f L) ((D.pinching T).σ_π b e))
  let j := D.nonempty_components.some
  refine ⟨a j, fun i ↦ (ha i).symm.trans (congrArg _ ?_)⟩
  exact SpansComponents.eq D D.spansComponents_univ a (fun e _ ↦ (hb true e).trans (hb false e).symm) i j

private theorem exists_torusFamily_mul [ConnectedSpace X] (F : Finset (Fin D.numNodes))
    (hF : D.RealizesEdgeRatios F) (T : Over (Spec (.of k))) (L : (pullback p T.hom).Pic)
    (hL : ∀ i, Scheme.Pic.map (D.baseChange i T) L ∈ (Scheme.Pic.mapHom (pullback.snd (D.c i) T.hom)).range) :
    ∃ (x : T ⟶ (edgeTorus (k := k) F).X) (M : T.left.Pic), L =
      Scheme.Pic.map (baseChangeMap p x) (D.torusFamily F) * Scheme.Pic.map (pullback.snd p T.hom) M := by
  obtain ⟨M, hM⟩ := D.exists_common_class T L hL
  let B := Scheme.Pic.map (pullback.snd p T.hom) M
  have hcomp (i : Fin D.numComponents) : Scheme.Pic.map (D.baseChange i T) (L / B) = 1 := by
    change Scheme.Pic.mapHom (D.baseChange i T) (L / B) = 1
    rw [map_div, Scheme.Pic.mapHom_apply, Scheme.Pic.mapHom_apply, hM i]
    dsimp only [B]
    rw [← Scheme.Pic.map_comp, D.baseChange_snd, div_self']
  obtain ⟨w, hw⟩ := (D.pinching T).exists_pic_of_component_eq_one (D.isPinching T)
    (D.hasLocalUnits T) (L / B) hcomp
  obtain ⟨a, ha⟩ := hF _ w
  let v (e : Fin D.numNodes) := a (D.branch true e) / a (D.branch false e)
  have hv : D.glueUnits T v = 1 := (D.pinching T).pic_coboundary (D.isPinching T)
    (D.hasLocalUnits T) (fun i ↦ pullback.snd (D.c i) T.hom) (D.branchSection_snd T) a
  obtain ⟨x, hx⟩ := exists_torusRatios F T (w / v) fun e he ↦ by
    change w e / (a (D.branch true e) / a (D.branch false e)) = 1
    rw [ha e he, div_self']
  refine ⟨x, M, ?_⟩
  rw [D.torusFamily_pullback, hx, map_div, hv, div_one]
  exact div_eq_iff_eq_mul.mp hw

private theorem eq_one_of_torusFamily_from_base (F : Finset (Fin D.numNodes))
    (hF : D.SpansComponents F) (T : Over (Spec (.of k))) (x : T ⟶ (edgeTorus (k := k) F).X)
    (hx : Scheme.Pic.map (baseChangeMap p x) (D.torusFamily F) ∈
      (Scheme.Pic.mapHom (pullback.snd p T.hom)).range) : x = 1 := by
  obtain ⟨M, hM⟩ := hx
  rw [Scheme.Pic.mapHom_apply, D.torusFamily_pullback] at hM
  let w := torusRatios F T x
  have hcomp (i : Fin D.numComponents) : Scheme.Pic.map (D.baseChange i T) (D.glueUnits T w) = 1 :=
    (D.pinching T).pic_component (D.isPinching T) (D.hasLocalUnits T) w i
  apply torusRatios_injective F T
  rw [map_one]
  funext e
  have hnode : Scheme.Pic.map ((D.pinching T).τ e) (D.glueUnits T w) = 1 := by
    rw [Pinching.τ, Scheme.Pic.map_comp]
    exact (congrArg (Scheme.Pic.map (D.branchSection T false e)) (hcomp _)).trans (Scheme.Pic.map_one _)
  have hone : M = 1 := by
    rw [← hM, ← Scheme.Pic.map_comp, D.pinching_τ_snd, Scheme.Pic.map_id] at hnode
    exact hnode
  have hw : D.glueUnits T w = 1 := hM.symm.trans (by rw [hone, Scheme.Pic.map_one])
  obtain ⟨a, ha⟩ := (D.pinching T).exists_coboundary_of_pic_eq_one (D.isPinching T)
    (D.hasLocalUnits T) w (fun i ↦ pullback.snd (D.c i) T.hom) (D.branchSection_snd T)
    (D.surjective_componentUnits T) hw
  have hedge (z : Fin D.numNodes) (hz : z ∈ F) : a (D.branch true z) = a (D.branch false z) := by
    apply div_eq_one.mp
    simpa [w, torusRatios, hz] using (ha z).symm
  change w e = 1
  rw [ha e, SpansComponents.eq D hF a hedge (D.branch true e) (D.branch false e), div_self']

end NodalNormalization

/-- The line bundles trivial on the normalization, modulo pullbacks from the test scheme,
are parametrized by the split torus of free branch ratios. -/
theorem nodalPicardKernel : NodalPicardKernelStatement.{u} := by
  intro k _ X p D hp hX
  obtain ⟨F, hrat, hspan⟩ := D.exists_spanningEdges
  refine ⟨Fintype.card {e : Fin D.numNodes // e ∉ F}, D.torusFamily F, ?_, ?_,
    D.exists_torusFamily_mul F hrat, D.eq_one_of_torusFamily_from_base F hspan⟩
  · intro T x y
    rw [D.torusFamily_pullback, D.torusFamily_pullback, D.torusFamily_pullback, map_mul, map_mul]
  · intro T x i
    rw [D.torusFamily_pullback]
    exact (D.pinching T).pic_component (D.isPinching T) (D.hasLocalUnits T) _ i

end Langlands.AbelianScheme

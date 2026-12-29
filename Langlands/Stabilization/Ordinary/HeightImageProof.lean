import Langlands.Stabilization.Ordinary.HeightRows
import Langlands.Stabilization.Geometric.FrameHeights
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks
import Langlands.Global.AdelicLocalModularComparison

/-! # Height domains of corresponding points in ordinary transfer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  (Z : GlobalCentralTorus G) {V : Finset (Place F)}

private theorem componentDomain_of_eq {i j : G.Index}
    {x : G.ComponentPoints V (G.indices V i)} {y : G.ComponentPoints V (G.indices V j)}
    (e : (⟨G.indices V i, x⟩ : G.Points V) = ⟨G.indices V j, y⟩)
    (hy : y ∈ Z.componentDomain V j) : x ∈ Z.componentDomain V i := by
  have hc (a b : G.Points V) (hab : a = b) (v : V) :
      (G.localGroup v.val).toMultipleGroup.GeometricallyConjugate
        (i := a.1 v) (j := b.1 v) (a.2 v) (b.2 v) := by
    subst b
    exact MultipleGroup.GeometricallyConjugate.refl _
  obtain ⟨b, hb⟩ := hy
  change realCharacterDualMap F _ _ (Z.embed j) b = (G.height V j y).toAdd at hb
  refine ⟨b, ?_⟩
  change realCharacterDualMap F _ _ (Z.embed i) b = (G.height V i x).toAdd
  apply DFunLike.ext
  intro χ
  obtain ⟨ψ, hm⟩ := G.toMultipleGroup.exists_match i j χ
  change b (characterRestrict (Z.embed i) χ) = _
  rw [hm.central Z.toCentralTorus, G.height_match i j x y (hc _ _ e) hm, ← hb]
  rfl

/-- For any finite set of places, all lifts of the same local component tuple
    give the same height domain. -/
theorem domain_indices_any (V : Finset (Place F)) (i : G.Index) :
    Z.domain V (G.indices V i) = Z.componentDomain V i := by
  have lift (j : G.Index) (l : G.Indices V) (e : G.indices V j = l)
      (x : G.ComponentPoints V l) :
      ∃ y : G.ComponentPoints V (G.indices V j), (⟨l, x⟩ : G.Points V) = ⟨G.indices V j, y⟩ ∧
        (x ∈ (e ▸ Z.componentDomain V j : Subgroup (G.ComponentPoints V l)) ↔
          y ∈ Z.componentDomain V j) := by
    subst l
    exact ⟨x, rfl, Iff.rfl⟩
  ext x
  let h := G.onto V (G.indices V i)
  obtain ⟨y, he, hy⟩ := lift h.choose (G.indices V i) h.choose_spec x
  exact hy.trans ⟨Z.componentDomain_of_eq he, Z.componentDomain_of_eq he.symm⟩

end Langlands.Stabilization.Geometric.GlobalCentralTorus

namespace Langlands.Stabilization.Ordinary.HeightRows

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} {i : S.G.Index}
  {p : rationalCharacters (S.G.component i).G →+ rationalCharacters R.group.G}

private theorem localHeight_eval (G : GlobalKGroup F) (j : G.Index) (v : Place F)
    (x : G.factorPoints j v) (χ : rationalCharacters (G.component j).G) :
    (G.localHeight j v x).toAdd χ = Real.log ((placeNorm F v
      (characterUnits F (G.component j).G χ.toMul (placeCompletion F v)
        (((G.localization v).component j).toPlacePoints x)) : ℝ≥0) : ℝ) := by
  let _ := (G.component j).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component j).G.X.hom
  exact congrArg (fun a : ℝ≥0ˣ => Real.log ((a : ℝ≥0) : ℝ))
    (characterNorm_ofPlace F (G.component j).G χ.toMul v
      (((G.localization v).component j).toPlacePoints x))

/-- On corresponding tuples, the source height is the projected auxiliary height
    precomposed with the common pullback of rational characters. -/
theorem IsCharacterMap.height_eq (hp : IsCharacterMap T i p) (V : Finset (Place F))
    (y : T.aux.H.ComponentPoints V (T.aux.H.indices V T.aux.index))
    (x : S.G.ComponentPoints V (S.G.indices V i))
    (himg : ∀ v : V, T.aux.IsImage v.val (y v) (S.G.indices V i v) (x v)) :
    (S.G.height V i x).toAdd = (realCharacterDualMap F _ _ T.aux.projection
      (T.aux.H.height V T.aux.index y).toAdd).comp p := by
  apply DFunLike.ext
  intro χ
  change (S.G.height V i x).toAdd χ =
    (T.aux.H.height V T.aux.index y).toAdd (characterRestrict T.aux.projection (p χ))
  rw [S.G.height_eq_sumHeight, T.aux.H.height_eq_sumHeight]
  unfold sumHeight
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [localHeight_eval, localHeight_eval]
  exact congrArg (fun t => Real.log ((placeNorm F v.val t : ℝ≥0) : ℝ))
    (hp.2 v.val (y v) (x v) (himg v) χ)

/-- The two maps from the auxiliary central height space to the source height
    space agree by commutativity of the central square. -/
theorem IsCharacterMap.central_eq (hp : IsCharacterMap T i p)
    (b : RealCharacterDual F T.central.torus.Z.toGrp) :
    realCharacterDualMap F _ _ (Z.embed i)
        (realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.project) b) =
      (realCharacterDualMap F _ _ T.aux.projection
        (realCharacterDualMap F _ _ (T.central.torus.embed T.aux.index) b)).comp p := by
  apply DFunLike.ext
  intro χ
  change b (characterRestrict (CommGroupScheme.groupHom T.central.project)
      (characterRestrict (Z.embed i) χ)) =
    b (characterRestrict (T.central.torus.embed T.aux.index)
      (characterRestrict T.aux.projection (p χ)))
  apply congrArg b
  rw [← hp.1 χ, ← AddMonoidHom.comp_apply, ← characterRestrict_comp,
    ← T.central.preimage.w, characterRestrict_comp, AddMonoidHom.comp_apply]

/-- Images of auxiliary points in the central height domain satisfy the source
    height condition. -/
theorem heightImage : HeightImageStatement := by
  intro F _ _ S d Z R ζ T V hc y hy x himg
  obtain ⟨j, x⟩ := x
  obtain ⟨i, rfl⟩ : ∃ i, S.G.indices V i = j := S.G.onto V j
  obtain ⟨p, hp⟩ := hc i
  change y ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index) at hy
  change x ∈ Z.domain V (S.G.indices V i)
  rw [GlobalCentralTorus.domain_indices_any] at hy ⊢
  obtain ⟨b, hb⟩ := hy
  change realCharacterDualMap F _ _ (T.central.torus.embed T.aux.index) b =
    (T.aux.H.height V T.aux.index y).toAdd at hb
  refine ⟨realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.project) b, ?_⟩
  change realCharacterDualMap F _ _ (Z.embed i)
    (realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.project) b) =
      (S.G.height V i x).toAdd
  rw [hp.height_eq V y x himg, ← hb]
  exact hp.central_eq b

end Langlands.Stabilization.Ordinary.HeightRows

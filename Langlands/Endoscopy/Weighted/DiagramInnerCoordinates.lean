import Langlands.Endoscopy.Weighted.DiagramInnerClassProof

/-! # Writing the Lie diagram in the inner covering torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramInnerData

open GroupScheme LocalDuality Nonstandard CentralProjection
open scoped TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p : DiagramPinned F K} {X : DiagramLieData m a h b g} (I : DiagramInnerData X p)

/-- Replace the intermediate lattice by that of the inner form. -/
def maps : DiagramTorusMaps X.D m.datum p.datum a.datum b.datum where
  θ := X.T.θ
  n := X.T.n
  π := X.T.π
  quotient := X.T.quotient
  f := X.T.f.comp I.inner.symm.toLinearMap.toAddMonoidHom
  fixed _ := X.T.fixed _
  e₁ := X.T.e₁
  e₂ := I.inner.toLinearMap.toAddMonoidHom.comp X.T.e₂
  inj_f := X.T.inj_f.comp I.inner.symm.injective
  inj₁ := X.T.inj₁
  inj₂ := I.inner.injective.comp X.T.inj₂

theorem maps_f (y : X.E.Y) : I.maps.f (I.inner y) = X.T.f y := by
  change X.T.f (I.inner.symm (I.inner y)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The root rows are unchanged by the inner identification. -/
def table : DiagramRootTable I.maps where
  matchRoot := X.P.matchRoot
  based := X.P.based
  ambient := X.P.ambient
  row := X.P.row
  d := X.P.d
  positive := X.P.positive
  divides := X.P.divides
  even := X.P.even
  firstCoroot := X.P.firstCoroot
  secondCoroot i := (I.maps_f _).trans (X.P.secondCoroot i)
  firstRoot := X.P.firstRoot
  secondRoot i y := by
    change _ = _ • X.D.datum.toLinearMap _ (I.maps.f (I.inner (X.T.e₂ y)))
    rw [I.maps_f]
    exact X.P.secondRoot i y

private theorem second_map :
    (X.C.h.trans I.inner).symm.toLinearMap.comp I.maps.e₂.toIntLinearMap =
      X.C.h.symm.toLinearMap.comp X.T.e₂.toIntLinearMap := by
  apply LinearMap.ext
  intro y
  change X.C.h.symm (I.inner.symm (I.inner (X.T.e₂ y))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The embedding into the barred ambient group in inner coordinates. -/
def lattice : DiagramAmbient I.table h.datum g.datum where
  g := X.C.g
  inj_g := X.C.inj_g
  fixed := X.C.fixed
  e := X.C.e.comp I.inner.symm.toLinearMap
  cover := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr I.inner.symm.surjective)]
    exact X.C.cover
  lift y := X.C.lift (I.inner.symm y)
  h := X.C.h.trans I.inner
  firstCover := X.C.firstCover
  secondCover := by rw [I.second_map]; exact X.C.secondCover
  firstIndex := X.C.firstIndex
  secondIndex := X.C.secondIndex
  barredIndex := X.C.barredIndex
  first := X.C.first
  barred := X.C.barred
  second i y := by
    change _ = g.datum.datum.root' _ (X.C.e (I.inner.symm (I.inner (X.C.h y))))
    rw [LinearEquiv.symm_apply_apply]
    exact X.C.second i y

/-- Diagrams over the two lattices can use exactly the same lifts and Weyl elements. -/
def transport {a₁ : a.datum.datum.Aut} {a₂ : b.datum.datum.Aut} {d : m.datum.datum.Aut}
    {u : h.datum.datum.Aut} {v : g.datum.datum.Aut} (r : DiagramTransport X.C a₁ a₂ d u v) :
    DiagramTransport I.lattice a₁ a₂ d u v where
  lift := r.lift
  w₁ := r.w₁
  w₂ := r.w₂
  w' := r.w'
  wH := r.wH
  wG := r.wG
  quotient := r.quotient
  fixed := r.fixed
  endoscopic y := by
    change r.lift (I.maps.f (I.inner (X.C.h y))) = I.maps.f (I.inner (X.C.h _))
    rw [I.maps_f, I.maps_f]
    exact r.endoscopic y
  first := r.first
  second y := by
    change _ = X.C.h.symm (I.inner.symm (I.inner (X.T.e₂ _)))
    change (r.wH.val * u).coweightEquiv.symm
      (X.C.h.symm (I.inner.symm (I.inner (X.T.e₂ y)))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact r.second y

/-- The Lie diagram with the cover written in the pinned inner coordinates. -/
def diagram : DiagramLieData m a h b g where
  D := X.D
  E := p.datum
  T := I.maps
  P := I.table
  C := I.lattice
  firstMap := X.firstMap
  secondMap := X.secondMap
  firstCover := X.firstCover
  secondCover := by
    change IsDiagramLieCover _ _ _ ((X.C.h.trans I.inner).symm.toLinearMap.comp
      I.maps.e₂.toIntLinearMap) _
    rw [I.second_map]
    exact X.secondCover
  first := X.first
  second := X.second
  transport σ := (X.transport σ).map I.transport

/-- The endoscopic Lie coordinate is unchanged. -/
theorem barred_coordinates (L : Type) [Field L] :
    diagramBarredCoordinates L I.lattice = diagramBarredCoordinates L X.C := by
  unfold diagramBarredCoordinates
  rw [show I.lattice.h.symm.toLinearMap.comp I.maps.e₂.toIntLinearMap = _ from I.second_map]

/-- Comparison of the actual toral points on the inner form. -/
theorem inner_point (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) :
    I.point (X.barredPoint u v) = diagramToralPoint p.datum K
      (I.lattice.h.toLinearMap.baseChange K (diagramBarredCoordinates K I.lattice (u, v))) := by
  rw [I.barred_coordinates]
  exact DiagramInnerClassProof.point_diagramToralPoint I _

end Langlands.Endoscopy.Weighted.DiagramInnerData

import Langlands.Endoscopy.Weighted.FacetPairedMove

/-! # Partner moves at all positions and depths -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- If some rational element carries a position of a chart to a position of a
conjugate chart in the first field, then there are such moves in both fields,
between the matching charts, that act in the same way on leading terms in every
depth:
lattice elements of the two conjugate charts with equal leading terms are
carried by the inverses of the two moves to lattice elements of the two
original charts with equal leading terms. The positions may have arbitrary
rational values and the depths arbitrary rational denominators. -/
def FacetPairedMoveAllStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ {M : Chart S P} {M' : Chart S Q} (h : S ⊆ R) (i : M.G ⟶ C.G) (j : M'.G ⟶ E.G),
    C.Restricts M h i → E.Restricts M' h j →
  ∀ (g : GeometricLie.Points (SeparableClosure F) M.G)
    (g' : GeometricLie.Points (SeparableClosure L) M'.G), M.PairedTransporters M' g g' →
  ∀ (s : Transport R k), (C.rechart (g ≫ i.hom.hom)).Realizes s →
    (E.rechart (g' ≫ j.hom.hom)).Realizes s →
  ∀ (f : C.Coordinates) (b : E.Coordinates)
    (f' : (C.rechart (g ≫ i.hom.hom)).Coordinates)
    (b' : (E.rechart (g' ≫ j.hom.hom)).Coordinates)
    (v w : ToralPoint D ℚ), t.Position v → s.Position w →
    (∃ n, C.CarriesTo (g ≫ i.hom.hom) v w n) →
    ∃ (n : rationalPoints C.G) (n' : rationalPoints E.G),
      C.CarriesTo (g ≫ i.hom.hom) v w n ∧ E.CarriesTo (g' ≫ j.hom.hom) v w n' ∧
      ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
        (hX' : n⁻¹ • X ∈ f.lattice v d) (hY' : n'⁻¹ • Y ∈ b.lattice v d),
        f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩ →
        f.leading v d ⟨n⁻¹ • X, hX'⟩ = b.leading v d ⟨n'⁻¹ • Y, hY'⟩

/-- The statement at all positions and depths contains the one at tame points and
depths. -/
theorem pairedMove_of_all (hM : FacetPairedMoveAllStatement.{i,x,y,r,u,u'}) :
    FacetPairedMoveStatement.{i,x,y,r,u,u'} := by
  intro D R S k _ _ N hN hD F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE ht htE
    M M' h i j hi hj g g' hg s hs hsE f b f' b' v w hv _ hw _ hm
  obtain ⟨n, n', hn, hn', hlead⟩ :=
    hM hN hD W t hC hE ht htE h i j hi hj g g' hg s hs hsE f b f' b' v w hv hw hm
  exact ⟨n, n', hn, hn', fun d _ => hlead d⟩

end Langlands.Endoscopy.Weighted.Facet

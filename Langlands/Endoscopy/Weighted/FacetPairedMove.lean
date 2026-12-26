import Langlands.Endoscopy.Weighted.FacetGradeEquiv

/-! # Partner moves in the second field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- If some rational element carries a tame position of a chart to a tame
position of a conjugate chart in the first field, then there are such moves in
both fields, between the matching charts, that act in the same way on leading
terms in every depth whose denominator is prime to the residue characteristic:
lattice elements of the two conjugate charts with equal leading terms are
carried by the inverses of the two moves to lattice elements of the two
original charts with equal leading terms. -/
def FacetPairedMoveStatement : Prop :=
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
    (v w : ToralPoint D ℚ), t.Position v → TamePoint (ringChar k) v →
    s.Position w → TamePoint (ringChar k) w →
    (∃ n, C.CarriesTo (g ≫ i.hom.hom) v w n) →
    ∃ (n : rationalPoints C.G) (n' : rationalPoints E.G),
      C.CarriesTo (g ≫ i.hom.hom) v w n ∧ E.CarriesTo (g' ≫ j.hom.hom) v w n' ∧
      ∀ (d : ℚ), ¬ ringChar k ∣ d.den →
      ∀ (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
        (hX' : n⁻¹ • X ∈ f.lattice v d) (hY' : n'⁻¹ • Y ∈ b.lattice v d),
        f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩ →
        f.leading v d ⟨n⁻¹ • X, hX'⟩ = b.leading v d ⟨n'⁻¹ • Y, hY'⟩

/-- Partner moves in the second field give the rational moves between paired
geometric apartments: the grade isomorphism induced by the move in the first
field also serves for the partner move. -/
theorem facetAcross_of_pairedMove (hM : FacetPairedMoveStatement.{i,x,y,r,u,u'}) :
    FacetAcrossStatement.{i,x,y,r,u,u'} := by
  intro D R S k _ _ N hN hD F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE ht htE
    M M' h i j hi hj g g' hg s hs hsE f b f' b' v w d hv hw hm
  obtain ⟨n, n', hn, hn', hlead⟩ :=
    hM hN hD W t hC hE ht htE h i j hi hj g g' hg s hs hsE f b f' b' v w hv.1 hv.2.1
      hw.1 hw.2.1 hm
  obtain ⟨τ, hτ⟩ := hn.exists_gradeEmbedding ht hs hv.1 hw.1 f f'
  have hidC (Y : RationalLie.Space C.G) : Lie.targetMapLinear (𝟙 C.G) F Y = Y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  have hidE (Y : RationalLie.Space E.G) : Lie.targetMapLinear (𝟙 E.G) L Y = Y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  have hlE (Y : RationalLie.Space E.G) :
      n'⁻¹ • Lie.targetMapLinear (𝟙 E.G) L Y ∈ b.lattice v d ↔ Y ∈ b'.lattice w d := by
    rw [hidE]
    exact hn'.inv_smul_mem_lattice_iff b b' d Y
  refine ⟨τ d, n, n', hn, hn', hτ d, hlE, fun Y a ha => ?_⟩
  have hrange : (f'.leading w d).range = s.grade w d := ((descent hs).2 f' w d hw.1).2
  obtain ⟨Z, hZ⟩ : ∃ Z : f'.lattice w d, f'.leading w d Z = a.val := by
    have ha' : a.val ∈ (f'.leading w d).range := by
      rw [hrange]
      exact a.property
    exact ha'
  have e1 := (hτ d).leading Z a hZ
  have e2 := hlead d hv.2.2 Z.val Y.val Z.property Y.property
    ((hn.inv_smul_mem_lattice_iff f f' d Z.val).mpr Z.property)
    ((hn'.inv_smul_mem_lattice_iff b b' d Y.val).mpr Y.property) (hZ.trans ha.symm)
  refine Eq.trans ?_ (e2.symm.trans (Eq.trans ?_ e1))
  · exact congrArg (b.leading v d) (Subtype.ext (by
      change n'⁻¹ • Lie.targetMapLinear (𝟙 E.G) L Y.val =
        n'⁻¹ • (id Y.val : RationalLie.Space E.G)
      rw [hidE]
      rfl))
  · exact congrArg (f.leading v d) (Subtype.ext (by
      change n⁻¹ • (id Z.val : RationalLie.Space C.G) =
        n⁻¹ • Lie.targetMapLinear (𝟙 C.G) F Z.val
      rw [hidC]
      rfl))

end Langlands.Endoscopy.Weighted.Facet

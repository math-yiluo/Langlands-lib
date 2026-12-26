import Langlands.Endoscopy.Weighted.DiagramRowInvariance

/-! Reading the numerical rows of a placed diagram in signed coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootSymmetry
variable {Λ : Type} [Group Λ] (a : DiagramRootSymmetry C Λ)

/-- Positive representative of the unoriented direction of an orbit. -/
def representative (o : DiagramRootOrbit C) : a.Pos :=
  a.orientation.select ⟨_,o.α,o.indivisible,rfl⟩

variable [Fintype D.I]

private theorem opposite_fibre (r : Roots C) :
    (C.lifts (a.orientation.opp r)).card = (C.lifts r).card ∧
      (C.multiple (a.orientation.opp r) ↔ C.multiple r) := by
  let neg : D.I → D.I := fun i => D.datum.reflectionPerm i i
  have hn : Function.Involutive neg := by
    intro j
    apply D.datum.root.injective
    have he (b : D.I) : D.datum.root (neg b) = -D.datum.root b := by
      unfold neg
      rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]
    rw [he,he,neg_neg]
  let e : Equiv.Perm D.I := hn.toPerm
  have h (i : D.I) : diagramRestriction C (e i) = -diagramRestriction C i :=
    diagramRestriction_opposite (C := C) i
  have eq (i : D.I) : (∀ y, diagramRestriction C (e i) y =
      2 * (a.orientation.opp r).val y) ↔ ∀ y, diagramRestriction C i y = 2 * r.val y := by
    simp only [h,show (a.orientation.opp r).val = -r.val from rfl,LinearMap.neg_apply,
      mul_neg,neg_inj]
  constructor
  · symm
    apply Finset.card_equiv e
    intro i
    rw [C.mem_lifts,C.mem_lifts,h,show (a.orientation.opp r).val = -r.val from rfl,neg_inj]
  · constructor
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,(eq i).mp hj⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,(eq i).mpr hi⟩

theorem representative_fibre (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (o : DiagramRootOrbit C) :
    (C.lifts (a.representative o).val).card = o.length ∧
      (C.multiple (a.representative o).val ↔ o.Multipliable) := by
  let r : Roots C := ⟨_,o.α,o.indivisible,rfl⟩
  have e : diagramRestriction C o.α = r.val := rfl
  have h : (C.lifts r).card = o.length := by rw [C.lifts_eq e,C.card_fibre hb]; rfl
  have hm := C.multiple_iff (o := o) e
  change (C.lifts (a.orientation.select r).val).card = _ ∧
    (C.multiple (a.orientation.select r).val ↔ _)
  unfold RootOrientation.select
  split
  · exact ⟨h,hm⟩
  · obtain ⟨h₁,h₂⟩ := a.opposite_fibre r
    exact ⟨h₁.trans h,h₂.trans hm⟩

end DiagramRootSymmetry

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  (ε : rationalPoints S.toGrp)

private theorem place_back (k : R.Place Ω) : ∃ w : W, a.orientation.select (asRoot Dg.ha k) =
    a.orientation.signs.back (Dg.i w) (a.representative (R.orbit k.1)) := by
  obtain ⟨l,j⟩ := k
  obtain ⟨w,hw⟩ := RootParameter.exists_back hp (R.embedding l Ω 1) j
  refine ⟨w,?_⟩
  rw [RootOrientation.back,DiagramRootSymmetry.representative,RootOrientation.act_select]
  congr 1
  apply Subtype.ext
  change R.placeRoot (Ω := Ω) ⟨l,j⟩ = (diagramRestriction C (R.orbit l).α).comp
    (a.act ((Dg.i w)⁻¹)⁻¹)
  rw [← hw]
  refine LinearMap.ext fun y => (R.placeRoot_move (p w)⁻¹ ⟨l,R.embedding l Ω 1⟩ y).trans ?_
  have he : ((p w)⁻¹).restrictNormal K = ((p w).restrictNormal K)⁻¹ :=
    map_inv (AlgEquiv.restrictNormalHom K) (p w)
  rw [he,inv_inv,inv_inv,Dg.act,R.placeRoot_embedding,DiagramRootChart.translated,inv_one,map_one]
  rfl

theorem idx_back (i : q.Selected b) : ∃ w : W, Dg.idx i = a.orientation.signs.back (Dg.i w)
    (a.representative (R.orbit (q.allPlace b i.val).1)) := by
  obtain ⟨w,hw⟩ := Dg.place_back (q.allPlace b i.val)
  refine ⟨w,?_⟩
  rw [← hw,← a.orientation.select_val (Dg.idx i),idx,q.index_val]
  split
  · exact a.orientation.select_opp _
  · rfl

variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
include hb ha

theorem idx_fibre (i : q.Selected b) :
    (C.lifts (Dg.idx i).val).card = (R.orbit (q.allPlace b i.val).1).length ∧
      (C.multiple (Dg.idx i).val ↔ (R.orbit (q.allPlace b i.val).1).Multipliable) := by
  obtain ⟨w,hw⟩ := Dg.idx_back i
  rw [hw]
  obtain ⟨h₁,h₂⟩ := a.fibre_back ha (Dg.i w) (a.representative (R.orbit (q.allPlace b i.val).1))
  obtain ⟨h₃,h₄⟩ := a.representative_fibre hb (R.orbit (q.allPlace b i.val).1)
  exact ⟨h₁.trans h₃,h₂.trans h₄⟩

theorem rows_multiple (i : a.Pos) : (Dg.rows ε i).multiple ↔ C.multiple i.val := by
  obtain ⟨k,rfl⟩ := Dg.idx.surjective i
  rw [rows,Equiv.symm_apply_apply]
  exact (Dg.idx_fibre hb ha k).2.symm

omit hb ha [Fintype D.I] [Normal F K] [TopologicalSpace U'] in
private theorem test_geom (k : R.Place Ω) : q.positiveNorm b ε k = -1 ↔ R.value ε k.1 = -1 := by
  rw [← Units.val_inj,Units.val_neg,Units.val_one,q.positiveNorm_eq]
  have h : k.2 (R.value ε k.1) = -1 ↔ R.value ε k.1 = -1 := by
    rw [← k.2.injective.eq_iff (a := R.value ε k.1) (b := -1),map_neg,map_one]
    rfl
  split
  · rw [inv_eq_iff_eq_inv,inv_neg,inv_one,h]
  · exact h

omit hb ha [Fintype D.I] [Normal F K] [TopologicalSpace U'] in
private theorem test_dual (k : R.Place Ω) (t : ℂˣ) (ht : t⁻¹ = t) :
    q.onCopy b k ((((R.orbit k.1).dualNorm q.s) ^ R.powers k.1)⁻¹) = t ↔
      (R.orbit k.1).dualNorm q.s = t := by
  unfold onCopy DiagramRootChart.powers PinnedArgument.exponent
  split_ifs <;> simp [inv_eq_iff_eq_inv,ht]

/-- Each placed numerical row uses the multiplicity and the cardinality of
its actual restriction fibre, and the sign tests in both coordinates. -/
theorem reads (v : V) (hv : r.HasValues ε v) (hz : Y.IsCycle z)
    (v' : N') (t : U') (hv' : z.2 = Dg.f.f₁ v' * Y.d t) (i : a.Pos) :
    (Dg.rows ε i).Reads (C.multiple i.val) (C.lifts i.val).card
      (c.coordinates.root i (Dg.g.f₁ v)) (c'.coordinates.root i v') := by
  obtain ⟨k,rfl⟩ := Dg.idx.surjective i
  obtain ⟨hd,hm⟩ := Dg.idx_fibre hb ha k
  rw [Dg.positive_value ε v hv k,Dg.dual_value hz v' t hv' k,rows,Equiv.symm_apply_apply]
  refine ⟨hm.symm,?_,?_⟩
  · by_cases h : R.value ε (q.allPlace b k.val).1 = -1 <;>
      simp [hd,test_geom,numericalRow,DiagramRootOrbit.scale,h]
  · have ho := test_dual (q := q) (b := b) (q.allPlace b k.val) 1 (by simp)
    have hn := test_dual (q := q) (b := b) (q.allPlace b k.val) (-1) (by simp)
    by_cases h : (R.orbit (q.allPlace b k.val).1).Multipliable <;>
      simp [numericalRow,adjustment,DiagramRootOrbit.kind,restrictedRootCase,hm,h,ho,hn]

theorem rows_back (v : V) (hv : r.HasValues ε v) (hz : Y.IsCycle z)
    (v' : N') (t : U') (hv' : z.2 = Dg.f.f₁ v' * Y.d t)
    (h : ∀ g, ∃ u, Z.d u = (Dg.g.f₁ v)⁻¹ * Z.act₁ g (Dg.g.f₁ v))
    (h' : ∀ g, ∃ u, Z'.d u = v'⁻¹ * Z'.act₁ g v')
    (hd : ∀ g, δ g (-1) = -1) (g : Λ) (i : a.Pos) :
    Dg.rows ε (a.orientation.signs.back g i) = Dg.rows ε i :=
  a.rows_back ha c c' (Dg.rows ε) _ _ (Dg.reads ε hb ha v hv hz v' t hv') h h' hd g i

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

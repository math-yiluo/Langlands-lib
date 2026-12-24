import Langlands.Endoscopy.Weighted.DiagramSelectedRoot

/-! # Transport and sign of a selected restricted root -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable [Normal F K]

section
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem backward (σ : Gal(Ω/F)) (k : R.Place Ω) :
    R.placeRoot (Ω := Ω) ⟨k.1,σ.symm.toAlgHom.comp k.2⟩ =
      (R.placeRoot k).comp (R.act (σ.restrictNormal K)) := by
  refine LinearMap.ext fun y => (R.placeRoot_move σ⁻¹ k y).trans ?_
  have he : (σ⁻¹).restrictNormal K = (σ.restrictNormal K)⁻¹ :=
    map_inv (AlgEquiv.restrictNormalHom K) σ
  rw [he,inv_inv]
  rfl

/-- On the complement of the support the copy flag is defined even
before passing to the positive representatives. -/
def outsideRoot (k : q.Outside Ω) :=
  if k.2.2.val then -R.placeRoot (Outside.place k) else R.placeRoot (Outside.place k)

theorem outsideRoot_opp (k : q.Outside Ω) :
    q.outsideRoot (Outside.opp k) = -q.outsideRoot k := by
  by_cases h : R.Symmetric k.1.val
  · rw [Outside.opp_sym k h]
    simp only [outsideRoot, Outside.place, k.2.2.property h, Bool.false_eq_true, ite_false]
    exact R.placeRoot_opp _ h _
  · rw [Outside.opp_asym k h]
    cases hc : k.2.2.val <;> simp [outsideRoot,Outside.place,hc]

theorem outsideRoot_move (σ : Gal(Ω/F)) (k : q.Outside Ω) :
    q.outsideRoot (Outside.move σ⁻¹ k) = (q.outsideRoot k).comp (R.act (σ.restrictNormal K)) := by
  change (if k.2.2.val then -R.placeRoot (Ω := Ω) ⟨k.1.val,σ.symm.toAlgHom.comp k.2.1⟩
    else R.placeRoot (Ω := Ω) ⟨k.1.val,σ.symm.toAlgHom.comp k.2.1⟩) = _
  rw [backward σ (Outside.place k)]
  unfold outsideRoot
  split <;> rfl

end

theorem outsideRoot_pos (k : (q.orientation b).pos) :
    q.signedRoot b (Outside.place k.val) = q.outsideRoot k.val := by
  rw [signedRoot, q.positive_copy]
  rfl

private theorem outsideRoot_back (σ : Gal(Ω/F)) (k : (q.orientation b).pos) :
    (q.signedRoot b (Outside.place k.val)).comp (R.act (σ.restrictNormal K)) =
      if b.Inverts σ (Outside.place k.val) then
        -q.signedRoot b (Outside.place ((q.orientation b).signs.back σ k).val)
      else q.signedRoot b (Outside.place ((q.orientation b).signs.back σ k).val) := by
  rw [q.outsideRoot_pos b k, q.outsideRoot_pos b ((q.orientation b).signs.back σ k),
    ← q.outsideRoot_move, RootOrientation.back]
  have he := (q.outside_inverts b σ k).symm.trans ((q.orientation b).neg σ k)
  by_cases h : (q.orientation b).act σ⁻¹ k.val ∈ (q.orientation b).pos
  · rw [ite_eq_right (fun hn => he.mp hn h), RootOrientation.select, dite_eq_left h]
    rfl
  · rw [ite_eq_left (he.mpr h), RootOrientation.select, dite_eq_right h]
    exact ((congrArg Neg.neg (q.outsideRoot_opp (Outside.move σ⁻¹ k.val))).trans
      (neg_neg _)).symm

private theorem insideRoot_back (σ : Gal(Ω/F)) (k : q.Inside (q.gauges b)) :
    (q.signedRoot b (q.allPlace b (.inl k))).comp (R.act (σ.restrictNormal K)) =
      if b.Inverts σ (q.allPlace b (.inl k)) then
        -q.signedRoot b (q.allPlace b (.inl (insideBack (q.gauges b) σ k)))
      else q.signedRoot b (q.allPlace b (.inl (insideBack (q.gauges b) σ k))) := by
  let j := σ.symm.toAlgHom.comp k.2.val
  have hs := q.symm_of_support k.1
  have he : b.Inverts σ (q.allPlace b (.inl k)) ↔ j ∉ (q.gauges b k.1).pos :=
    (q.inside_inverts b σ k).symm.trans (Iff.of_eq decide_eq_true_eq)
  have hv (l : q.Inside (q.gauges b)) : q.signedRoot b (q.allPlace b (.inl l)) =
      R.placeRoot (Ω := Ω) ⟨l.1.val,l.2.val⟩ := by
    change q.signedRoot b ⟨l.1.val,l.2.val⟩ = _
    simp [signedRoot, copy, q.symm_of_support l.1]
  rw [hv k, hv (insideBack (q.gauges b) σ k)]
  dsimp only [insideBack]
  rw [← backward σ (⟨k.1.val,k.2.val⟩ : R.Place Ω)]
  by_cases h : j ∈ (q.gauges b k.1).pos
  · rw [ite_eq_right (fun hn => he.mp hn h), Gauge.representative, dite_eq_left h]
  · rw [ite_eq_left (he.mpr h), Gauge.representative, dite_eq_right h]
    exact ((congrArg Neg.neg (R.placeRoot_opp k.1.val hs j)).trans (neg_neg _)).symm

/-- The backward permutation and the inversion decision together
compute the contragredient action on restricted roots. -/
theorem selectedRoot_back (σ : Gal(Ω/F)) (i : q.Selected b) :
    (q.selectedRoot b i).comp (R.act (σ.restrictNormal K)) =
      if b.Inverts σ (q.allPlace b i.val) then -q.selectedRoot b (q.selectedBack b σ i)
      else q.selectedRoot b (q.selectedBack b σ i) := by
  rcases i with ⟨k|k,h⟩
  · exact q.insideRoot_back b σ k
  · exact q.outsideRoot_back b σ k

theorem selectedRoot_inverts {pos : Module.Dual ℤ G.Y → Prop}
    (ha : R.PreservesRestrictions) (hb : q.Follows b pos) (σ : Gal(Ω/F)) (i : q.Selected b) :
    b.Inverts σ (q.allPlace b i.val) ↔ ¬pos ((q.selectedRoot b i).comp (R.act (σ.restrictNormal K))) := by
  obtain ⟨hr,hp⟩ := q.selectedRoot_positive b ha hb (q.selectedBack b σ i)
  rw [q.selectedRoot_back b σ i]
  by_cases h : b.Inverts σ (q.allPlace b i.val) <;> simp [h,hb.flip _ hr,hp]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

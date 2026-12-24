import Langlands.Endoscopy.Weighted.DiagramSelection

/-! # Positive indivisible restrictions from the selected coordinates -/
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

/-- Check the gauge only on symmetric rows, since both formal copies of
an asymmetric row lie over the same place. -/
def InGauge (k : R.Place Ω) : Prop := ∀ h, k.2 ∈ (b.symmetric k.1 h).g.pos

theorem inGauge (i : q.AllPositive b) : q.InGauge b (q.allPlace b i) := by
  intro h
  cases i with
  | inl k => exact k.2.property
  | inr k =>
    have hk : q.positiveOutside b k.val := k.property
    change R.Symmetric k.val.1.val at h
    rw [positiveOutside, dite_eq_left h] at hk
    exact hk

theorem exists_allPlace {k : R.Place Ω} (hk : q.InGauge b k) :
    ∃ i : q.AllPositive b, q.allPlace b i = k := by
  by_cases h : k.1 ∈ q.support
  · exact ⟨.inl ⟨⟨k.1,h⟩,k.2,hk (q.symm_of_support ⟨k.1,h⟩)⟩, rfl⟩
  · refine ⟨.inr ⟨q.attachOutside b k h,?_⟩,rfl⟩
    change q.positiveOutside b (q.attachOutside b k h)
    unfold attachOutside
    by_cases hs : R.Symmetric k.1
    · simp only [positiveOutside,dite_eq_left hs,hk hs]
    · simp [positiveOutside,copy,hs]

theorem allPlace_injective : Function.Injective (q.allPlace b) := by
  rintro (⟨⟨i,hi⟩,j,hj⟩|k) (⟨⟨i',hi'⟩,j',hj'⟩|k') he
  · change (⟨i,j⟩ : R.Place Ω) = ⟨i',j'⟩ at he
    cases he
    rfl
  · have hx : i = k'.val.1.val := congrArg Sigma.fst he
    exact (k'.val.1.property (hx ▸ hi)).elim
  · have hx : k.val.1.val = i' := congrArg Sigma.fst he
    exact (k.val.1.property (hx.symm ▸ hi')).elim
  · exact congrArg Sum.inr (q.place_injective b he)

variable [Normal F K]

/-- Use the negative root precisely on the second formal copy. -/
def signedRoot (k : R.Place Ω) : Module.Dual ℤ G.Y :=
  if q.copy b k then -R.placeRoot k else R.placeRoot k

abbrev selectedRoot (i : q.Selected b) := q.signedRoot b (q.allPlace b i.val)

private theorem copy_false_of_neg {k l : R.Place Ω} (hk : R.Retained k.1) (hl : R.Retained l.1)
    (h : R.placeRoot l = -R.placeRoot k) : q.copy b k = false ∧ q.copy b l = false := by
  have he := R.opposite_placeRoot h
  have hs : R.Symmetric k.1 := R.symmetric_of_both hk (he.symm ▸ hl)
  have ht : R.Symmetric l.1 := (he.symm.trans ((R.opposite_fixed _).mpr hs)).symm ▸ hs
  simp [copy,hs,ht]

theorem selectedRoot_injective : Function.Injective (q.selectedRoot b) := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩ h
  apply Subtype.ext
  apply q.allPlace_injective b
  apply R.placeRoot_injective
  change q.signedRoot b (q.allPlace b i) = q.signedRoot b (q.allPlace b j) at h
  unfold signedRoot at h
  split at h <;> split at h
  · exact neg_injective h
  · rename_i h₁ _
    exact (Bool.false_ne_true ((q.copy_false_of_neg b hi hj h.symm).1.symm.trans h₁)).elim
  · rename_i _ h₂
    exact (Bool.false_ne_true ((q.copy_false_of_neg b hj hi h).1.symm.trans h₂)).elim
  · exact h

/-- Agreement of the gauges with a single notion of positivity. -/
structure Follows (pos : Module.Dual ℤ G.Y → Prop) : Prop where
  flip : ∀ r, DiagramIndivisible C r → (pos (-r) ↔ ¬pos r)
  symmetric : ∀ (k : R.Place Ω) h, k.2 ∈ (b.symmetric k.1 h).g.pos ↔ pos (R.placeRoot k)
  asymmetric : ∀ (k : R.Place Ω) h, R.Retained k.1 →
    (k.2 ∈ b.positive k.1 h ↔ pos (R.placeRoot k))

variable {pos : Module.Dual ℤ G.Y → Prop} (ha : R.PreservesRestrictions) (hb : q.Follows b pos)

include hb in
theorem follows_isolate : q.Follows (q.isolate b) pos where
  flip := hb.flip
  symmetric := hb.symmetric
  asymmetric k h hk := by
    simp only [isolate, ite_eq_left hk, hb.asymmetric k h hk]

include ha hb in
theorem selectedRoot_positive (i : q.Selected b) :
    DiagramIndivisible C (q.selectedRoot b i) ∧ pos (q.selectedRoot b i) := by
  let k := q.allPlace b i.val
  have hr := R.placeRoot_indivisible ha k
  change DiagramIndivisible C (q.signedRoot b k) ∧ pos (q.signedRoot b k)
  by_cases h : R.Symmetric k.1
  · simp only [signedRoot,copy,dite_eq_left h,Bool.false_eq_true,ite_false]
    exact ⟨hr, (hb.symmetric k h).mp (q.inGauge b i.val h)⟩
  · by_cases hp : pos (R.placeRoot k)
    · simpa only [signedRoot,copy,dite_eq_right h, hb.asymmetric k h i.property, hp,
        not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] using And.intro hr hp
    · simpa only [signedRoot,copy,dite_eq_right h,hb.asymmetric k h i.property,hp,
        not_false_eq_true,decide_true,ite_true] using And.intro hr.neg ((hb.flip _ hr).mpr hp)

include hb in
theorem exists_selectedRoot {r : Module.Dual ℤ G.Y} (hr : DiagramIndivisible C r) (hp : pos r) :
    ∃ i : q.Selected b, q.selectedRoot b i = r := by
  obtain ⟨k,rfl⟩ := R.exists_placeRoot Ω hr
  by_cases hk : R.Retained k.1
  · obtain ⟨i,hi⟩ := q.exists_allPlace b (k := k) (fun h => (hb.symmetric k h).mpr hp)
    refine ⟨⟨i,by rw [hi]; exact hk⟩,?_⟩
    change q.signedRoot b (q.allPlace b i) = _
    rw [hi]
    by_cases h : R.Symmetric k.1
    · simp [signedRoot,copy,h]
    · simp [signedRoot,copy,h,hb.asymmetric k h hk,hp]
  · obtain ⟨l,hl⟩ := R.exists_negative k
    have he := R.opposite_placeRoot hl
    have ht : R.Retained l.1 := he ▸ (R.retained_or k.1).resolve_left hk
    have hs : ¬R.Symmetric l.1 := by
      intro h
      have hx := congrArg R.opposite he
      rw [R.opposite_twice, (R.opposite_fixed _).mpr h] at hx
      exact hk (hx.symm ▸ ht)
    obtain ⟨i,hi⟩ := q.exists_allPlace b (k := l) (fun h => (hs h).elim)
    refine ⟨⟨i,by rw [hi]; exact ht⟩,?_⟩
    change q.signedRoot b (q.allPlace b i) = _
    rw [hi]
    simp [signedRoot,copy,hs,hb.asymmetric l hs ht,hl,hb.flip _ hr,hp]

def selectedEquiv (ha : R.PreservesRestrictions) (hb : q.Follows b pos) :
    q.Selected b ≃ {r // DiagramIndivisible C r ∧ pos r} :=
  Equiv.ofBijective (fun i => ⟨q.selectedRoot b i, q.selectedRoot_positive b ha hb i⟩) (by
    constructor
    · exact fun _ _ h => q.selectedRoot_injective b (congrArg Subtype.val h)
    · rintro ⟨r,hr,hp⟩
      obtain ⟨i,hi⟩ := q.exists_selectedRoot b hb hr hp
      exact ⟨i,Subtype.ext hi⟩)

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

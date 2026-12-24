import Langlands.Endoscopy.Weighted.DiagramSelectedAction

/-! # Signed permutations on indivisible restrictions -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type*} [Group Λ]

/-- A group acting on the cocharacters and preserving indivisible restrictions,
with a choice of positive half independent of the torus chart. -/
structure DiagramRootSymmetry (C : DiagramAmbient P H G) (Λ : Type*) [Group Λ] where
  act : Representation ℤ Λ G.Y
  stable : ∀ g r, DiagramIndivisible C r → DiagramIndivisible C (r.comp (act g))
  positive : Module.Dual ℤ G.Y → Prop
  flip : ∀ r, DiagramIndivisible C r → (positive (-r) ↔ ¬positive r)

namespace DiagramRootSymmetry

abbrev Roots (C : DiagramAmbient P H G) := {r // DiagramIndivisible C r}

instance : Fintype (Roots C) := by
  have h : Set.Finite {r | DiagramIndivisible C r} := by
    refine (Set.finite_range (diagramRestriction C)).subset ?_
    rintro r ⟨α,_,he⟩
    exact ⟨α,he⟩
  exact h.fintype

variable (a : DiagramRootSymmetry C Λ)

def move (g : Λ) (r : Roots C) : Roots C :=
  ⟨r.val.comp (a.act g⁻¹),a.stable _ _ r.property⟩

@[simp] theorem move_one (r : Roots C) : a.move 1 r = r := by
  apply Subtype.ext
  simp only [move, inv_one, map_one]
  rfl

theorem move_mul (g h : Λ) (r : Roots C) : a.move (g * h) r = a.move g (a.move h r) := by
  apply Subtype.ext
  simp only [move, mul_inv_rev, map_mul]
  rfl

def orientation : RootOrientation Λ (Roots C) where
  act := {
    toFun g := { toFun := a.move g
                 invFun := a.move g⁻¹
                 left_inv := fun r => by simp [← a.move_mul]
                 right_inv := fun r => by simp [← a.move_mul] }
    map_one' := Equiv.ext a.move_one
    map_mul' g h := Equiv.ext (a.move_mul g h) }
  opp r := ⟨-r.val,r.property.neg⟩
  twice r := Subtype.ext (neg_neg _)
  commute _ _ := rfl
  pos := {r | a.positive r.val}
  flip r := a.flip _ r.property

abbrev Pos := a.orientation.pos

def reindex : {r // DiagramIndivisible C r ∧ a.positive r} ≃ a.Pos where
  toFun r := ⟨⟨r.val,r.property.1⟩,r.property.2⟩
  invFun r := ⟨r.val.val,r.val.property,r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem neg (g : Λ) (k : a.Pos) : a.orientation.signs.neg g k = true ↔
    ¬a.positive (k.val.val.comp (a.act g)) := by
  rw [RootOrientation.neg]
  change ¬a.positive (k.val.val.comp (a.act (g⁻¹)⁻¹)) ↔ _
  rw [inv_inv]

theorem back (g : Λ) (k : a.Pos) :
    (a.orientation.signs.back g k).val.val =
      if a.orientation.signs.neg g k then -(k.val.val.comp (a.act g))
      else k.val.val.comp (a.act g) := by
  have he : (a.orientation.act g⁻¹ k.val).val = k.val.val.comp (a.act g) := by
    change k.val.val.comp (a.act (g⁻¹)⁻¹) = _
    rw [inv_inv]
  rw [RootOrientation.back, RootOrientation.select]
  by_cases h : a.orientation.act g⁻¹ k.val ∈ a.orientation.pos
  · rw [dite_eq_left h, ite_eq_right (mt ((a.orientation.neg g k).mp) (not_not.mpr h))]
    exact he
  · rw [dite_eq_right h, ite_eq_left ((a.orientation.neg g k).mpr h)]
    exact congrArg Neg.neg he

end DiagramRootSymmetry

variable  {F K : Type} [Field F] [NormedField K] [Algebra F K]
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

variable [Normal F K] (a : DiagramRootSymmetry C Λ) (ha : R.PreservesRestrictions)
  (hb : q.Follows b a.positive)

def rootIndex (ha : R.PreservesRestrictions) (hb : q.Follows b a.positive) :
    q.Selected b ≃ a.Pos := (q.selectedEquiv b ha hb).trans a.reindex

theorem rootIndex_neg (σ : Gal(Ω/F)) (g : Λ) (he : R.act (σ.restrictNormal K) = a.act g)
    (i : q.Selected b) : a.orientation.signs.neg g (q.rootIndex b a ha hb i) = true ↔
      b.Inverts σ (q.allPlace b i.val) := by
  rw [a.neg, q.selectedRoot_inverts b ha hb, he]
  rfl

theorem rootIndex_back (σ : Gal(Ω/F)) (g : Λ) (he : R.act (σ.restrictNormal K) = a.act g)
    (i : q.Selected b) : q.rootIndex b a ha hb (q.selectedBack b σ i) =
      a.orientation.signs.back g (q.rootIndex b a ha hb i) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [a.back, ← he]
  change q.selectedRoot b (q.selectedBack b σ i) = if a.orientation.signs.neg g (q.rootIndex b a ha hb i)
    then -((q.selectedRoot b i).comp (R.act (σ.restrictNormal K)))
    else (q.selectedRoot b i).comp (R.act (σ.restrictNormal K))
  rw [q.selectedRoot_back]
  by_cases h : b.Inverts σ (q.allPlace b i.val) <;> simp [q.rootIndex_neg b a ha hb σ g he i,h]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

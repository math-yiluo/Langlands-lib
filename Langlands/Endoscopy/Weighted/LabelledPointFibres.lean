import Langlands.Endoscopy.Weighted.PositiveCellLabels
import Langlands.Ngo.Nonstandard.StableMass

/-! # Point fibres from compact labels and a residual groupoid -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory GroupoidCardinality GMFamily Langlands.Ngo.Nonstandard
open scoped Classical
universe x y v t u w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

namespace PointFibres
variable {I : Type t} (X : I → Type x) {C D : Type x} [Category.{y} C] [Category.{v} D]
  (e : C ≌ Discrete (Σ i, X i) × D)

private def chooseRep (i : I) (z : X i × Skeleton D) : C :=
  e.inverse.obj (Discrete.mk ⟨i, z.1⟩, (fromSkeleton D).obj z.2)

private theorem chooseRep_bijective :
    Function.Bijective fun p : Σ i, X i × Skeleton D => toSkeleton (chooseRep X e p.1 p.2) := by
  constructor
  · rintro ⟨i, x, s⟩ ⟨j, y, t⟩ h
    let a := (Discrete.mk (⟨i, x⟩ : Σ i, X i), (fromSkeleton D).obj s)
    let b := (Discrete.mk (⟨j, y⟩ : Σ i, X i), (fromSkeleton D).obj t)
    let f : a ≅ b := (e.counitIso.app a).symm ≪≫ e.functor.mapIso (Skeleton.isoOfEq h) ≪≫
      e.counitIso.app b
    have hxy : (⟨i, x⟩ : Σ i, X i) = ⟨j, y⟩ := Discrete.eq_of_hom f.hom.1
    have hst : s = t := by
      simpa only [a, b, CategoryTheory.Prod.snd_obj, toSkeleton_fromSkeleton_obj] using
        congr_toSkeleton_of_iso ((CategoryTheory.Prod.snd _ _).mapIso f)
    cases hxy
    cases hst
    rfl
  · intro s
    let c := (fromSkeleton C).obj s
    let p := e.functor.obj c
    refine ⟨⟨p.1.as.1, p.1.as.2, toSkeleton p.2⟩, ?_⟩
    exact (congr_toSkeleton_of_iso ((e.inverse.mapIso ((Iso.refl p.1).prod
      (fromSkeletonToSkeletonIso p.2))) ≪≫ (e.unitIso.app c).symm)).trans
        (toSkeleton_fromSkeleton_obj s)

variable [Finite I] [∀ i, Finite (X i)] (hD : GroupoidCardinality.IsFinite D)

include e hD in
theorem finite_of_labels : GroupoidCardinality.IsFinite C where
  groupoid := by
    let := hD.groupoid
    exact isGroupoid_of_reflects_iso e.functor
  classes := by
    let := hD.classes
    exact Finite.of_surjective _ (chooseRep_bijective X e).surjective
  automorphisms c := by
    let := hD.automorphisms (e.functor.obj c).2
    let a := (e.functor.obj c).1
    let b := (e.functor.obj c).2
    have : Nonempty (a ⟶ a) := ⟨𝟙 _⟩
    have : Finite (e.functor.obj c ⟶ e.functor.obj c) :=
      inferInstanceAs (Finite ((a ⟶ a) × (b ⟶ b)))
    exact Finite.of_equiv _ e.fullyFaithfulFunctor.homEquiv.symm

/-- Group the representatives of a product decomposition by the coarse index. -/
def ofLabels : PointFibres.{x,y} I := by
  let := hD.classes
  let := Fintype.ofFinite (Skeleton D)
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  exact {
    C := C
    finite := finite_of_labels X e hD
    J := fun i => X i × Skeleton D
    fintype := fun _ => inferInstance
    rep := chooseRep X e
    complete := chooseRep_bijective X e }

omit [Finite I] [∀ i, Finite (X i)] in
private theorem rep_order (i : I) (z : X i × Skeleton D) :
    Nat.card (chooseRep X e i z ⟶ chooseRep X e i z) =
      Nat.card ((fromSkeleton D).obj z.2 ⟶ (fromSkeleton D).obj z.2) := by
  let a := Discrete.mk (⟨i, z.1⟩ : Σ i, X i)
  let b := (fromSkeleton D).obj z.2
  have : Nonempty (a ⟶ a) := ⟨𝟙 _⟩
  refine (Nat.card_congr (e.fullyFaithfulInverse.homEquiv (X := (a, b)) (Y := (a, b))).symm).trans ?_
  change Nat.card ((a ⟶ a) × (b ⟶ b)) = _
  rw [Nat.card_prod, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, one_mul]

theorem mass_ofLabels (i : I) :
    (ofLabels X e hD).mass i = (Nat.card (X i) : ℂ) * stableCard hD := by
  let := hD.classes
  let := Fintype.ofFinite (Skeleton D)
  let := Fintype.ofFinite (X i)
  unfold mass
  change (∑ z : X i × Skeleton D, (1 : ℂ) / Nat.card (chooseRep X e i z ⟶ chooseRep X e i z)) = _
  simp only [rep_order, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rfl

end PointFibres

namespace HeightBlock.ChamberCells.UnitCoeffLabels
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} a} {A : B.ChamberCells R}
  (H : A.UnitCoeffLabels) (P : parabolics R a) (L : Submodule ℝ E) (Q : Finset E)
  (Γ : AddSubgroup ↥(a ⊓ Lᗮ)) {S : Type*} [AddCommGroup S] (i : B.C → S)
  (ξ : ↥(a ⊓ Lᗮ)) (l : S)

/-- Retain a compact orbit label for each surviving cell and translate. -/
abbrev hitLabels (p : (A.based P).Index L Q Γ i ξ l) := H.X p.1.val p.2.1

variable [Fintype S] [DiscreteTopology Γ] {P L Q Γ i ξ}

/-- A geometric decomposition at each twist gives the point fibres with
the common density and trivial class character. -/
def twistedPoints (b : ℂ) (q r : ℕ) (D : Type x) [Category.{v} D]
    (hD : GroupoidCardinality.IsFinite D)
    (hd : stableCard hD = b * (q : ℂ) ^ r * H.factor)
    (C : S → Type x) [∀ l, Category.{y} (C l)]
    (e : ∀ l, C l ≌ Discrete (Σ p, H.hitLabels P L Q Γ i ξ l p) × D)
    (T : AddChar S ℂ → ℂ)
    (ht : ∀ l, ∑ ψ : AddChar S ℂ, ψ l * T ψ =
      stableCard (PointFibres.finite_of_labels _ (e l) hD)) :
    (A.based P).TwistedPoints L Q Γ i 1 b q r ξ where
  trace := T
  fibres l := PointFibres.ofLabels _ (e l) hD
  count l := ht l
  mass l p := by
    rw [PointFibres.mass_ofLabels, hd, H.residual, mul_comm]

end HeightBlock.ChamberCells.UnitCoeffLabels
end Langlands.Endoscopy.Weighted

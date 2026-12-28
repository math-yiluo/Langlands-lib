import Langlands.Endoscopy.Weighted.TwistClassMass

/-! # Based point counts from the whole quotient by the degree group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open Langlands.GroupoidCardinality GMFamily
open scoped CategoryTheory.MonObj Classical
universe u v w x y t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 15000

variable {S : Type*} [AddCommGroup S]
  (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] (idx : Classes k G ≃* Multiplicative S)
  {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
  {D : Type x} [Category.{v} D]

/-- A decomposition of the entire quotient, recording the twist index on objects. -/
def Decomposes (U : S → Type*) (D : Type x) [Category.{v} D] : Prop :=
  ∃ e : SchemeTwists k G a ≌ Discrete (Σ l, U l) × D,
    ∀ c, (indexWeight k G idx a).val c = (e.functor.obj c).1.as.1

/-- Extra discrete copies accounting for the order of the neutral group
and the number of twists. -/
abbrev copies (n : ℕ) (D : Type x) := Discrete (Fin n) × D

theorem finite_copies (n : ℕ) (hD : IsFinite D) : IsFinite (copies n D) :=
  (finiteDiscrete _).prod hD

theorem stableCard_copies (n : ℕ) (hD : IsFinite D) :
    stableCard (finite_copies n hD) = (n : ℂ) * stableCard hD := by
  refine (stableCard_product (finiteDiscrete (Fin n)) hD).trans ?_
  rw [stableCard_discrete, Nat.card_fin]

private def copiesEquiv (I : Type*) [Finite I] (D : Type x) [Category.{v} D] :
    copies (Nat.card I) D ≌ Discrete I × D := by
  letI := Fintype.ofFinite I
  let e : I ≃ Fin (Nat.card I) := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  exact (Discrete.equivalence e.symm).prod CategoryTheory.Equivalence.refl

variable [Fintype S] [QuasiCompact G.X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

theorem counts_of_decomposition (U : S → Type*) [∀ l, Finite (U l)]
    (hD : IsFinite D) (h : Decomposes k G idx a U D)
    (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G)) :
    FixedCounts (fun l => (Nat.card (U l) : ℂ) *
      stableCard (finite_copies (Nat.card S * neutralOrder k G k) hD)) k G a
      (idx.toMonoidHom.comp (classMap k G)) s := by
  let := geometricAction k G a
  obtain ⟨e,he⟩ := h
  intro b
  have hb : Langlands.GroupTheory.twistClass (geometricFrobeniusOnPoints k G.toGrp) (s b) =
      classMap k G b := congrArg (classMap k G) (hs b)
  rw [fixed_card k G idx a, classMass_of_labels k G idx a U hD e he, stableCard_copies _ hD,
    Nat.cast_mul, hb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  ring

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [IsSeparated X.hom] (j : PadicAlgCl ℓ ≃+* ℂ)
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} {A : B.ChamberCells R}
  (H : A.UnitCoeffLabels) (P : parabolics R V) (L : Submodule ℝ E) (Q : Finset E)
  (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) [DiscreteTopology Γ] (i : B.C → S) (ξ : ↥(V ⊓ Lᗮ))

/-- Keep all hits and all their compact orbit labels for a given twist. -/
abbrev tags (l : S) := Σ p, H.hitLabels P L Q Γ i ξ l p

/-- The discrete labels and a common residual groupoid on the whole quotient
suffice for the individual counts and their stable trace. -/
theorem points_of_decomposition (b : ℂ) (q r : ℕ) (hD : IsFinite D)
    (hd : (Nat.card S : ℂ) * neutralOrder k G k * stableCard hD = b * (q : ℂ) ^ r * H.factor)
    (h : Decomposes k G idx a (tags H P L Q Γ i ξ) D) :
    ∃ Y : (A.based P).TwistedPoints.{x,v} L Q Γ i 1 b q r ξ, Y.trace 1 = j (stableTrace ℓ k G a) := by
  let U := tags H P L Q Γ i ξ
  let n := Nat.card S * neutralOrder k G k
  let D' := copies n D
  let hD' : IsFinite D' := finite_copies n hD
  let C := fun l => copies (Nat.card (U l)) D'
  let e := fun l => copiesEquiv (U l) D'
  obtain ⟨s, hs⟩ := (pointComponents k G).1.hasRightInverse
  have ht := counts_of_decomposition k G idx a U hD h s hs
  refine points ℓ k G a j (idx.toMonoidHom.comp (classMap k G))
    (idx.surjective.comp (classMap_surjective k G)) s hs H P L Q Γ i ξ b q r D' hD' ?_ C e ?_
  · rw [stableCard_copies (Nat.card S * neutralOrder k G k) hD, Nat.cast_mul]
    exact hd
  · have he (l) : stableCard (PointFibres.finite_of_labels _ (e l) hD') =
        (Nat.card (U l) : ℂ) * stableCard hD' := stableCard_copies _ hD'
    simp_rw [he]
    exact ht

end Langlands.Endoscopy.Weighted.TwistAverage

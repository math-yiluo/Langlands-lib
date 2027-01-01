import Langlands.Representation.RealReductive.CayleySignReduction
import Langlands.Representation.RealReductive.CayleyVanishingFamily

/-! # Counting only sign characters supported on roots of the required parity -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
set_option maxHeartbeats 2000000

namespace RelativeCorootFamily
variable (F : S.RelativeCorootFamily n) (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)

/-- The parity test of a single member of the family. -/
def HasParityAt (i : Fin n) : Prop :=
  ∃ c : S.zeroLeviSubgroup, (c : G) = (F.C i).corootSign ∧
    ∃ z : ρ.Space, z ≠ 0 ∧ ρ.action c z = F.relativeParitySign i • z

/-- Characters of the sign quotient supported on the roots satisfying the parity test. -/
def parityDual : Subspace (ZMod 2) (Module.Dual (ZMod 2) (Fin n → ZMod 2)) where
  carrier := {L | L ∈ F.signDual ∧ ∀ i, ¬ F.HasParityAt ρ i → L (Pi.single i 1) = 0}
  zero_mem' := ⟨F.signDual.zero_mem,fun _ _ => rfl⟩
  add_mem' hx hy := ⟨F.signDual.add_mem hx.1 hy.1,fun i hi => by
    rw [LinearMap.add_apply,hx.2 i hi,hy.2 i hi,add_zero]⟩
  smul_mem' c _ hx := ⟨F.signDual.smul_mem c hx.1,fun i hi => by
    rw [LinearMap.smul_apply,hx.2 i hi,smul_zero]⟩

instance : Finite (F.parityDual ρ) :=
  Finite.of_injective (fun L : F.parityDual ρ => (L.val : (Fin n → ZMod 2) → ZMod 2))
    (fun _ _ e => Subtype.ext (LinearMap.ext (congrFun e)))

theorem parityDual_eq_signDual (hv : F.HasRelativeParity ρ) : F.parityDual ρ = F.signDual := by
  exact le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun i hi => (hi (hv i)).elim⟩)

section Erase
variable (E : S.RelativeCorootFamily (n+1)) (i : Fin (n+1))

theorem hasParityAt_eraseRoot_iff (j : Fin n) :
    (E.eraseRoot i).HasParityAt ρ j ↔ E.HasParityAt ρ (i.succAbove j) := by
  unfold HasParityAt
  rw [E.relativeParitySign_eraseRoot i]
  rfl

private def insertZero : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n+1) → ZMod 2) where
  toFun x := i.insertNth 0 x
  map_add' x y := by
    funext k
    induction k using i.succAboveCases <;> simp
  map_smul' c x := by
    funext k
    induction k using i.succAboveCases <;> simp

private theorem insertZero_single (j : Fin n) :
    insertZero i (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  funext k
  induction k using i.succAboveCases with
  | x => simp [insertZero]
  | p k => simp [insertZero,Pi.single_apply]

private theorem apply_insertZero (hi : ¬ E.HasParityAt ρ i) (L : E.parityDual ρ)
    (x : Fin (n+1) → ZMod 2) : L.val (insertZero i (x ∘ i.succAbove)) = L.val x := by
  have he : insertZero i (x ∘ i.succAbove) = x - x i • Pi.single i 1 := by
    funext k
    induction k using i.succAboveCases with
    | x => simp [insertZero]
    | p k => simp [insertZero]
  rw [he,map_sub,map_smul,L.property.2 i hi,smul_zero,sub_zero]

/-- A character supported on the good roots descends past a failed test. -/
def restrictParityDual (hi : ¬ E.HasParityAt ρ i) (L : E.parityDual ρ) :
    (E.eraseRoot i).parityDual ρ := by
  refine ⟨L.val.comp (insertZero i), ((E.eraseRoot i).mem_signDual_iff _).mpr ?_, ?_⟩
  · intro b
    exact (E.apply_insertZero ρ i hi L (E.compactSigns b).toAdd).trans
      ((E.mem_signDual_iff L.val).mp L.property.1 b)
  · intro j hj
    rw [LinearMap.comp_apply,insertZero_single]
    exact L.property.2 _ (mt (E.hasParityAt_eraseRoot_iff ρ i j).mpr hj)

theorem restrictParityDual_injective (hi : ¬ E.HasParityAt ρ i) :
    Function.Injective (E.restrictParityDual ρ i hi) := by
  intro L M he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (E.apply_insertZero ρ i hi L x).symm.trans
    ((congrArg (fun f => f.val (x ∘ i.succAbove)) he).trans (E.apply_insertZero ρ i hi M x))

end Erase

/-- A numerical criterion which makes no separate parity assumption on the family. -/
theorem hasCayleyDecomposition_of_parityDual (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤ Nat.card (F.parityDual ρ)) :
    S.HasCayleyDecomposition ρ ν := by
  induction n with
  | zero =>
    have hv : F.HasRelativeParity ρ := fun i => Fin.elim0 i
    rw [F.parityDual_eq_signDual ρ hv] at hb
    exact F.hasCayleyDecomposition_of_signDual ρ ν hR hd hν hv hx hn hb
  | succ n ih =>
    by_cases hv : ∀ i, F.HasParityAt ρ i
    · rw [F.parityDual_eq_signDual ρ hv] at hb
      exact F.hasCayleyDecomposition_of_signDual ρ ν hR hd hν hv hx hn hb
    obtain ⟨i,hi⟩ := not_forall.mp hv
    exact ih (F.eraseRoot i) hx (fun j => hn (i.succAbove j))
      (hb.trans (Nat.card_le_card_of_injective _ (F.restrictParityDual_injective ρ i hi)))

end RelativeCorootFamily

/-- On a series Cartan the choice of split test vectors and a single count suffice. -/
theorem SeriesCartan.hasCayleyDecomposition_of_vanishingFamily
    {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (T : S.SeriesCartan ρ)
    (ν : S.ComplexDual) (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (U : Set S.splitPart) (hm : S.imaginaryTraceDual ν ∈ U)
    (hu : R.HasEvenRealPairingsOn (T.testVectors U))
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤
      Nat.card ((T.vanishingFamily U hu).parityDual ρ)) : S.HasCayleyDecomposition ρ ν :=
  (T.vanishingFamily U hu).hasCayleyDecomposition_of_parityDual ρ ν hR hd hν T.hs
    (T.vanishingFamily_parameter U hu ν hν hm) hb

end Langlands.RealReductive.ParabolicPair

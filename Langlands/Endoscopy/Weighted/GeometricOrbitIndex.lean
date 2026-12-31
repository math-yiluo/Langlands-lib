import Langlands.Endoscopy.Weighted.GeometricPrincipalImage
import Langlands.Endoscopy.Weighted.CyclicOrbitIndex

/-! # Matching ordinary indices against a geometric Picard obstruction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.IndexedOrbits
open Filter GroupTheory OrbitFamily OrbitFamily.GeometricQuotient
open _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj Classical
universe u t w r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
    (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))
    {A : FrobeniusCentralizer (family O).center} {P : (family O).LocalAction A}
    (h : ∀ i, P.F i = (O i).action.toMonoidHom)
    {k : Type r} [Field k] [Finite k] {H : CommGroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType H.X.hom] (D : GeometricQuotient P k H)

/-- Read the coinvariants for a transported Frobenius in the ordinary index group. -/
def readIndex (i : V) : P.Local i ≃+ Y i :=
  (QuotientGroup.quotientMulEquivOfEq (show (P.boundary i).range = (O i).localBoundary.range by
    rw [OrbitFamily.LocalAction.boundary,h])).toAdditive.trans (O i).localIndex

theorem readIndex_component (i : V) (a : J i) :
    readIndex O h i (P.component i a) = ((O i).compare (twistClass (O i).action a)).toAdd := rfl

theorem readIndex_value (i : V) (c : I i) :
    readIndex O h i (P.component i (((family O).place i).twist c)) = -(O i).value c :=
  (O i).translated_value (O i).orbits.adjust c

/-- The component contribution of one local ordinary index. -/
def indexClass (i : V) : Y i →+ Additive (ComponentClasses k H) :=
  (D.localClass i).comp (readIndex O h i).symm.toAddMonoidHom

theorem indexClass_apply (i : V) (a : J i) :
    indexClass O h D i (((O i).compare (twistClass (O i).action a)).toAdd) =
      Additive.ofMul (D.obstruction ((family O).single i a)) := by
  rw [← readIndex_component O h,indexClass,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,D.localClass_component]

theorem indexClass_value (i : V) (c : I i) :
    D.localClass i (P.component i (((family O).place i).twist c)) =
      -indexClass O h D i ((O i).value c) := by
  rw [← map_neg,← readIndex_value O h,indexClass,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]

/-- The sign of the local invariant cancels the inverse in the geometric twist. -/
theorem geometric_matching (c : (family O).Members) (Z : Finset V)
    (hout : ∀ i, i ∉ Z → (O i).value (c.val i) = 0) (j : (family O).center) :
    (family O).parameter c / (A.frob j)⁻¹ ∈ A.principal ⊔ A.boundary.range ↔
      ∑ i ∈ Z, indexClass O h D i ((O i).value (c.val i)) = Additive.ofMul (D.obstruction j) := by
  have hz (i : V) (hi : i ∉ Z) : P.component i (((family O).place i).twist (c.val i)) = 0 := by
    apply (readIndex O h i).injective
    rw [readIndex_value,hout i hi,neg_zero,map_zero]
  rw [D.matching c Z hz j]
  simp only [indexClass_value O h D,Finset.sum_neg_distrib,neg_inj]

theorem geometric_solvable (c : (family O).Members) (j : (family O).center) :
    (family O).parameter c / (A.frob j)⁻¹ ∈ A.principal ⊔ A.boundary.range ↔
      ∃ Z : Finset V, (∀ i, i ∉ Z → (O i).value (c.val i) = 0) ∧
        ∑ i ∈ Z, indexClass O h D i ((O i).value (c.val i)) = Additive.ofMul (D.obstruction j) := by
  constructor
  · intro hm
    have hz : ∀ᶠ i in cofinite, (O i).value (c.val i) = 0 := by
      filter_upwards [P.almost_zero ((family O).parameter c)] with i hi
      rw [← neg_eq_zero, ← readIndex_value O h]
      exact (congrArg (readIndex O h i) hi).trans (map_zero _)
    let t := eventually_cofinite.mp hz
    have ht (i : V) (hi : i ∉ t.toFinset) : (O i).value (c.val i) = 0 := by
      by_contra he
      exact hi (t.mem_toFinset.mpr he)
    exact ⟨t.toFinset,ht,(geometric_matching O h D c _ ht j).mp hm⟩
  · rintro ⟨Z,hZ,he⟩
    exact (geometric_matching O h D c Z hZ j).mpr he

section Cycle
open CyclicTwists
variable (n : V → ℕ)
  {C : FrobeniusCentralizer (family (fun i => (O i).cycle (n i))).center}
  {L : (family (fun i => (O i).cycle (n i))).LocalAction C}

/-- A representative at just the first branch computes the entire local index map. -/
theorem indexClass_first
    (hL : ∀ i, L.F i = ((O i).cycle (n i)).action.toMonoidHom)
    (Q : GeometricQuotient L k H) (i : V) (a : J i) :
    indexClass (fun m => (O m).cycle (n m)) hL Q i
      (((O i).compare (twistClass (O i).action a)).toAdd) =
        Additive.ofMul (Q.obstruction ((family (fun m => (O m).cycle (n m))).single i
          (first (n i) a))) := by
  rw [← indexClass_apply _ hL Q]
  exact congrArg (fun b => indexClass (fun m => (O m).cycle (n m)) hL Q i
    (((O i).compare b).toAdd)) (cycleProduct_first (n i) (O i).action a).symm

end Cycle
end Langlands.Endoscopy.Weighted.LangSubgroup.IndexedOrbits

import Langlands.Ngo.ToralGrading
import Langlands.Ngo.ToralCoverFree
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.Ngo.ToralWeylFreeProof
import Langlands.CommutativeAlgebra.DividedDifferenceFlatProof
import Langlands.CommutativeAlgebra.GradedFiniteFlatFreeProof
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Invariant.Basic

/-! # A basis for the toral algebra over the Weyl invariants -/

set_option autoImplicit false
noncomputable section

open MvPolynomial RootPairing Langlands.CommutativeAlgebra
universe u v w z
namespace Langlands.Ngo
namespace ToralWeyl

variable (k : Type u) [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

scoped instance action : MulSemiringAction P.weylGroup (toralAlgebra k X) where
  smul g x := toralAction k P g x
  one_smul x := by change toralAction k P 1 x = x; rw [map_one]; rfl
  mul_smul g h x := by
    change toralAction k P (g * h) x = toralAction k P g (toralAction k P h x)
    rw [map_mul]; rfl
  smul_zero g := map_zero (toralAction k P g)
  smul_add g := map_add (toralAction k P g)
  smul_one g := map_one (toralAction k P g)
  smul_mul g := map_mul (toralAction k P g)

scoped instance commutes : SMulCommClass P.weylGroup (toralInvariants k P) (toralAlgebra k X) where
  smul_comm g a x := by
    change toralAction k P g (a.val * x) = a.val * toralAction k P g x
    rw [map_mul, a.property g]

scoped instance invariant : Algebra.IsInvariant (toralInvariants k P) (toralAlgebra k X) P.weylGroup where
  isInvariant x h := ⟨⟨x, h⟩, rfl⟩

lemma closure : Subgroup.closure (Set.range (weylGroup.ofIdx P)) = ⊤ := by
  apply top_unique
  intro g _
  let H := Subgroup.closure (Set.range (weylGroup.ofIdx P))
  exact weylGroup.induction P (pred := fun w hw => (⟨w, hw⟩ : P.weylGroup) ∈ H)
    (fun i => Subgroup.subset_closure (Set.mem_range_self i)) H.one_mem
    (fun _ _ _ _ hx hy => H.mul_mem hx hy) g.property

lemma root_dvd (i : ι) (x : toralAlgebra k X) :
    toralLinear k (P.root i) ∣ x - toralAction k P (weylGroup.ofIdx P i) x := by
  let I : Ideal (toralAlgebra k X) := Ideal.span {toralLinear k (P.root i)}
  let q := Ideal.Quotient.mkₐ k I
  have hq : q (toralLinearMap k X (P.root i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : q = q.comp (toralAction k P (weylGroup.ofIdx P i)) := by
    apply toralAlgHom_ext
    intro y
    rw [AlgHom.comp_apply, toralAction_linear]
    change q (toralLinearMap k X y) = q (toralLinearMap k X
      ((RootPairing.Equiv.reflection P i).weightEquiv y))
    rw [RootPairing.Equiv.reflection_weightEquiv, reflection_apply, map_sub, map_zsmul,
      map_sub, map_zsmul, hq, smul_zero, sub_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq (I := I) |>.mp (DFunLike.congr_fun he x))

lemma divided (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) (i : ι)
    (hn : toralLinear k (P.root i) ≠ 0) (x : toralAlgebra k X) :
    ∃ y, x - weylGroup.ofIdx P i • x = toralLinear k (P.root i) * y ∧
      (y = 0 ∨ (toralCoordinates k B y).totalDegree < (toralCoordinates k B x).totalDegree) := by
  obtain ⟨y, hy⟩ := root_dvd k P i x
  refine ⟨y, hy, or_iff_not_imp_left.mpr fun h => ?_⟩
  let e := toralCoordinates k B
  have ha : e (toralLinear k (P.root i)) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hn
  have hd := (toralLinear_homogeneous B (P.root i)).totalDegree ha
  have hle : (e (toralLinear k (P.root i)) * e y).totalDegree ≤ (e x).totalDegree := by
    rw [← map_mul, ← hy, map_sub]
    exact (totalDegree_sub _ _).trans (max_le le_rfl (toralAction_degree B P _ _))
  rw [totalDegree_mul_of_isDomain ha ((map_ne_zero_iff e e.injective).mpr h), hd,
    add_comm] at hle
  exact hle

variable [Module.Free ℤ X] [Module.Finite ℤ X]

lemma finite [Finite P.weylGroup] : Module.Finite (toralInvariants k P) (toralAlgebra k X) := by
  let e := toralCoordinates k (Module.finBasis ℤ X)
  let : Algebra.FiniteType k (toralAlgebra k X) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  let := Algebra.FiniteType.of_restrictScalars_finiteType k (toralInvariants k P) (toralAlgebra k X)
  let := Algebra.IsInvariant.isIntegral (toralInvariants k P) (toralAlgebra k X) P.weylGroup
  exact Algebra.IsIntegral.finite

lemma flat [Finite P.weylGroup] (unit : IsUnit (Nat.card P.weylGroup : k))
    (hn : ∀ i, toralLinear k (P.root i) ≠ 0) :
    Module.Flat (toralInvariants k P) (toralAlgebra k X) := by
  have hu : IsUnit (Nat.card P.weylGroup : toralAlgebra k X) := by
    simpa only [map_natCast] using unit.map (algebraMap k (toralAlgebra k X))
  let B := Module.finBasis ℤ X
  apply dividedDifferenceFlat (toralInvariants k P) (toralAlgebra k X) P.weylGroup hu _
    (closure P) (fun x => (toralCoordinates k B x).totalDegree)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hn i, divided k P B i (hn i)⟩

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma faithful (hn : ∀ i, toralLinear k (P.root i) ≠ 0)
    (h : ∀ g : P.weylGroup, g ≠ 1 → ∃ i : ι,
        toralLinear k (P.root i) ∈ Ideal.span
          (Set.range fun a : toralAlgebra k X => toralAction k P g a - a)) :
    FaithfulSMul P.weylGroup (toralAlgebra k X) := by
  rw [faithfulSMul_iff]
  intro g hg
  by_contra hne
  obtain ⟨i, hi⟩ := h g hne
  apply hn i
  change ∀ a, toralAction k P g a = a at hg
  simpa only [hg, sub_self, Set.range_const, Ideal.mem_span_singleton, zero_dvd_iff] using hi

end ToralWeyl

open ToralWeyl

theorem toralCoverFree_of (order : WeylOrderUnitStatement.{u,v,w,z})
    (prime : ToralRootPrimeStatement.{u,v,w,z}) (free : ToralWeylFreeStatement.{u,v,w,z}) :
    ToralCoverFreeStatement.{u,v,w,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b h
  obtain ⟨hf, hu⟩ := order k ι X Y P b h
  have hn := fun i => ((prime k ι X Y P b h).1 i).ne_zero
  let : IsGaloisGroup P.weylGroup (toralInvariants k P) (toralAlgebra k X) :=
    ⟨faithful k P hn (free k ι X Y P b h), inferInstance, inferInstance⟩
  let B := Module.finBasis ℤ X
  obtain ⟨n, basis, _⟩ := gradedFiniteFlatFree k _ _ (toralCoordinates k B) (toralInvariants k P)
    (toralInvariants_component B P) (ToralWeyl.finite k P) (flat k P hu hn)
  have e := IsGaloisGroup.card_eq_finrank' P.weylGroup (toralInvariants k P) (toralAlgebra k X)
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin] at e
  rw [e]
  exact ⟨basis⟩

/-- The full toral algebra has a basis over the invariants of cardinality `|W|`. -/
theorem toralCoverFree : ToralCoverFreeStatement.{u,v,w,z} :=
  toralCoverFree_of weylOrderUnit toralRootPrime toralWeylFree

end Langlands.Ngo

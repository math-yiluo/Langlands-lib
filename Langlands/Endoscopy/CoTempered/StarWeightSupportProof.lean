import Langlands.Endoscopy.CoTempered.StarWeightSupport
import Langlands.Endoscopy.Parameter.ArthurBlocksProof

/-! # Extracting the underlying class of a string from one weight -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical Matrix
universe u

namespace StarWeightString
section
variable {G : Type u} [Group G] [TopologicalSpace G]

private def obj (b : IrreducibleBasis.{u,0} G) : ContinuousObjects.{u,0} G :=
  ⟨representative b,b.2.val.out.property.1⟩

private theorem singleton (b : IrreducibleBasis.{u,0} G) : weilConstituents (obj b) = {b} := by
  rw [weilConstituents_irreducible _ b.2.val.out.property.2,Multiset.singleton_inj]
  exact (basisOf_eq_iff _ _ _).mpr ⟨Representation.Equiv.refl _⟩

private theorem twist (χ : G →ₜ* ℂˣ) (b : IrreducibleBasis.{u,0} G) (w : G) :
    (obj (twistBasisEquiv χ b)).val.representation.character w =
      (χ w : ℂ) * traceFunction (representative b) w := by
  have h (a : IrreducibleBasis.{u,0} G) : Weil.underlyingClass G a = classOf (representative a) := by
    unfold Weil.underlyingClass
    rw [← Quotient.out_eq a.2.val]
    rfl
  have ht := h (twistBasisEquiv χ b)
  rw [underlyingClass_twistBasisEquiv, h, twistClass_classOf] at ht
  obtain ⟨e⟩ := (classOf_eq_iff _ _).mp ht
  change traceFunction (representative _) w = _
  rw [← traceFunction_eq_of_equiv e]
  change LinearMap.trace ℂ _ ((χ w : ℂ) • (representative b).representation w) = _
  rw [map_smul,smul_eq_mul]
  rfl

private theorem count (s : Multiset (ContinuousObjects.{u,0} G)) (b : IrreducibleBasis.{u,0} G) :
    ((s.bind weilConstituents).count b : ℤ) = (s.map coefficients).sum b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons X s ih =>
    rw [Multiset.cons_bind,Multiset.count_add,Nat.cast_add,weilConstituents_count,ih,
      Multiset.map_cons,Multiset.sum_cons,Finsupp.add_apply]

private theorem contained (s t v : Multiset (ContinuousObjects.{u,0} G))
    (h : ∀ w : G, (s.map fun X => X.val.representation.character w).sum =
      (t.map fun X => X.val.representation.character w).sum +
      (v.map fun X => X.val.representation.character w).sum) :
    t.bind weilConstituents ≤ s.bind weilConstituents := by
  have hc : (s.map coefficients).sum = (t.map coefficients).sum + (v.map coefficients).sum := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro w
    simp only [map_sub,map_add,map_multiset_sum,Multiset.map_map,Function.comp_apply,
      weilExactTrace_coefficients,sub_eq_zero]
    exact h w
  have eq : s.bind weilConstituents = t.bind weilConstituents + v.bind weilConstituents := by
    ext b
    apply Nat.cast_injective (R := ℤ)
    rw [Multiset.count_add,Nat.cast_add,count,count,count,hc,Finsupp.add_apply]
  rw [eq]
  exact Multiset.le_add_right _ _

variable [IsTopologicalGroup G]

private def glObject (ν : WeilNorm G) {n : ℕ} (φ : LRep nonarchimedean G n) :
    ContinuousObjects.{u,0} G :=
  ⟨matrixObject (wdWeil ν φ), by
    let V := Fin n → ℂ
    let := moduleTopology ℂ (Module.End ℂ V)
    let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
    let : IsModuleTopology ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      inferInstanceAs (IsModuleTopology ℂ (Fin n → Fin n → ℂ))
    exact (IsModuleTopology.continuous_of_linearMap
      (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toLinearMap).comp (wdWeil_continuous ν φ)⟩

end

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
local notation "ν" => artinNorm F E

private def weight (b : StarWeightString F E) (j : Fin b.len) :=
  twistBasisEquiv ((ν).halfCharacter ^ (b.mid + (b.len.val - 1 - 2 * (j.val : ℤ)))) b.base

private def expand (b : StarWeightString F E) : Multiset (ContinuousObjects.{u,0} (weilSubgroup F E)) :=
  Finset.univ.val.map fun j => obj (weight b j)

private theorem read (b : StarWeightString F E) (w : weilSubgroup F E) :
    ((expand b).map fun x => x.val.representation.character w).sum = b.value w := by
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he (z : ℤ) : (((ν).halfCharacter ^ z) w : ℂ) = ((ν).half w : ℂ) ^ z := by
    change (ev ((ν).halfCharacter ^ z) : ℂ) = _
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
    rfl
  have hn : ((ν).half w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((ν).positive w)).ne'
  simp only [expand,Multiset.map_map,Function.comp_apply,weight,twist,he,zpow_add₀ hn,value,
    Matrix.trace,Matrix.diag_apply,GlobalGL.arthurHom_apply,ArthurBlocks.arthurEntry_diagonal,
    ↓reduceIte,Finset.mul_sum]
  change ∑ j : Fin b.len, _ = _
  apply Finset.sum_congr rfl
  intros
  ring

private theorem eval (s : Multiset (StarWeightString F E)) (w : weilSubgroup F E) :
    ((s.bind expand).map fun x => x.val.representation.character w).sum =
      (s.map fun b => b.value w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind,Multiset.map_add,Multiset.sum_add,read,ih,
      Multiset.map_cons,Multiset.sum_cons]

end StarWeightString
open StarWeightString

theorem starWeightSupport : StarWeightSupportStatement.{u} := by
  intro rigid p _ F E s t v hs ht h b hb
  have hc := contained (s.bind expand) (t.bind expand) (v.map fun y => glObject (artinNorm F E) y.2)
    (by
      intro w
      rw [eval,eval,h,Multiset.map_map]
      congr 2
      apply Multiset.map_congr rfl
      intro d _
      unfold character
      rw [← Matrix.trace_toLin'_eq]
      rfl)
  have ha : weight b 0 ∈ (t.bind expand).bind weilConstituents := by
    refine Multiset.mem_bind.mpr ⟨obj (weight b 0),Multiset.mem_bind.mpr ⟨b,hb,?_⟩,?_⟩
    · exact Multiset.mem_map.mpr ⟨0,by simp,rfl⟩
    · rw [StarWeightString.singleton]; exact Multiset.mem_singleton_self _
  obtain ⟨x,hx,hx'⟩ := Multiset.mem_bind.mp (Multiset.mem_of_le hc ha)
  obtain ⟨a,ha',hax⟩ := Multiset.mem_bind.mp hx
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hax
  rw [StarWeightString.singleton,Multiset.mem_singleton] at hx'
  exact ⟨a,ha',(rigid _ _ (hs _ ha') (ht _ hb) _ _ hx'.symm).1⟩

end Langlands.Endoscopy.CoTempered

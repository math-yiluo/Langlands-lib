import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLifts
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentPairs

/-! # Parabolic pairs defined by a self-adjoint grading element -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- A self-adjoint Lie algebra element giving the grading of a parabolic. -/
structure Grading (R : RealReductiveGroup A G) where
  elem : A
  lie : elem ∈ R.lieAlgebra
  fixed : R.dagger elem = elem

namespace Grading

variable (D : Grading R)

/-- The self-adjoint centre of the Lie centralizer. -/
def split : Submodule ℝ A where
  carrier := {X | X ∈ R.lieAlgebra ∧ R.dagger X = X ∧
    ∀ Y ∈ R.lieAlgebra, Commute D.elem Y → Commute X Y}
  zero_mem' := ⟨R.lieAlgebra.zero_mem, map_zero _, fun _ _ _ => Commute.zero_left _⟩
  add_mem' hx hy := ⟨R.lieAlgebra.add_mem hx.1 hy.1,
    by rw [map_add, hx.2.1, hy.2.1], fun Y hY h => (hx.2.2 Y hY h).add_left (hy.2.2 Y hY h)⟩
  smul_mem' r _ hx := ⟨R.lieAlgebra.smul_mem r hx.1, by rw [map_smul, hx.2.1],
    fun Y hY h => (hx.2.2 Y hY h).smul_left r⟩

theorem elem_mem : D.elem ∈ D.split := ⟨D.lie, D.fixed, fun _ _ h => h⟩

/-- Complete the grading element to a pair using the full split centre. -/
def pair : ParabolicPair R where
  splitPart := D.split
  splitPart_le _ h := h.1
  dagger_eq _ h := h.2.1
  commute _ hx Y hy := hx.2.2 Y hy.1 (hy.2.2 _ D.lie (Commute.refl _)).symm
  mem_splitPart _ hx hd hc :=
    ⟨hx, hd, fun Y hY h => hc Y hY fun _ hZ => hZ.2.2 Y hY h⟩
  regular := D.elem
  regular_mem := D.elem_mem
  regular_spec Y hY h _ hZ := hZ.2.2 Y hY h

/-- The grading element of an existing pair. -/
def ofPair (P : ParabolicPair R) : Grading R :=
  ⟨P.regular, P.splitPart_le P.regular_mem, P.dagger_eq _ P.regular_mem⟩

theorem mem_split_iff (P : ParabolicPair R) {X : A} : X ∈ P.splitPart ↔
    X ∈ R.lieAlgebra ∧ R.dagger X = X ∧
      ∀ Y ∈ R.lieAlgebra, Commute P.regular Y → Commute X Y := by
  constructor
  · exact fun h => ⟨P.splitPart_le h, P.dagger_eq _ h, fun Y hY hc => P.regular_spec Y hY hc X h⟩
  · exact fun h => P.mem_splitPart X h.1 h.2.1 fun Y hY hc => h.2.2 Y hY (hc _ P.regular_mem)

@[simp] theorem ofPair_pair (P : ParabolicPair R) : (ofPair P).pair = P := by
  have he : (ofPair P).split = P.splitPart := Submodule.ext fun _ => (mem_split_iff P).symm
  cases P
  simp only [pair, he]
  rfl

private theorem dagger_ad_iff (g : G) {X : A} (hx : R.dagger X = X) :
    R.dagger (R.ad g X) = R.ad g X ↔
      Commute X (R.dagger (R.toUnits g : A) * (R.toUnits g : A)) := by
  let a := R.toUnits g
  let b := R.dagger.units a
  have hi : Function.Injective (fun Y : A => (b : A) * Y * (a : A)) := by
    intro Y Z h
    have e := congrArg (fun V : A => (↑b⁻¹ : A) * V * (↑a⁻¹ : A)) h
    simp only [← mul_assoc, Units.inv_mul, one_mul] at e
    simpa only [mul_assoc, Units.mul_inv, mul_one] using e
  rw [← hi.eq_iff, R.ad_apply, R.dagger.apply_mul, R.dagger.apply_mul, hx]
  change (b : A) * ((↑b⁻¹ : A) * (X * (b : A))) * (a : A) =
    (b : A) * ((a : A) * X * (↑a⁻¹ : A)) * (a : A) ↔ Commute X ((b : A) * (a : A))
  rw [← mul_assoc (b : A) (↑b⁻¹ : A), Units.mul_inv, one_mul, mul_assoc X,
    mul_assoc (b : A) _ (a : A), mul_assoc _ (↑a⁻¹ : A), Units.inv_mul, mul_one, ← mul_assoc (b : A) (a : A) X]
  rfl

variable {P Q : ParabolicPair R} {g : G}

private theorem ad_mem_split (h : R.ad g P.regular = Q.regular) {X : A} (hx : X ∈ P.splitPart) :
    R.ad g X ∈ Q.splitPart := by
  rw [mem_split_iff]
  refine ⟨R.ad_mem_lieAlgebra_of_mem g (P.splitPart_le hx), ?_, ?_⟩
  · rw [dagger_ad_iff g (P.dagger_eq X hx)]
    have hc := (dagger_ad_iff g (P.dagger_eq _ P.regular_mem)).mp
      (by rw [h]; exact Q.dagger_eq _ Q.regular_mem)
    have hl := (mem_split_iff P).mp hx |>.2.2 _ (R.logGram_mem_lieAlgebra g)
      (ParabolicPair.commute_logGram hc)
    have he := hl.exp_right
    rw [R.exp_logGram] at he
    exact he
  · intro Y hy hc
    have h' : Commute P.regular (R.ad g⁻¹ Y) := by
      have hh := congrArg (R.ad g⁻¹) hc.eq
      rw [R.ad_map_mul, R.ad_map_mul, ← h, ← R.ad_mul, inv_mul_cancel, R.ad_one] at hh
      exact hh
    have hm := (mem_split_iff P).mp hx |>.2.2 _ (R.ad_mem_lieAlgebra_of_mem _ hy) h'
    have he := congrArg (R.ad g) hm.eq
    rw [R.ad_map_mul, R.ad_map_mul, R.ad_ad_inv] at he
    exact he

/-- Matching grading elements suffices even for a noncompact representative. -/
theorem map_split (h : R.ad g P.regular = Q.regular) : P.splitPart.map (R.ad g) = Q.splitPart := by
  have hi : R.ad g⁻¹ Q.regular = P.regular := by
    rw [← h, ← R.ad_mul, inv_mul_cancel, R.ad_one]
  refine le_antisymm (by rintro _ ⟨X,hX,rfl⟩; exact ad_mem_split h hX) ?_
  exact fun Y hY => ⟨_, ad_mem_split hi hY, R.ad_ad_inv _ _⟩

/-- A Weyl lift specified by the image of one grading element. -/
def lift (h : R.ad g P.regular = Q.regular) : WeylLift P Q :=
  WeylLift.ofSplit g (map_split h)

private theorem nilradical_eq (P : ParabolicPair R) :
    P.nilradical = ⨆ (α : Module.Dual ℝ P.splitPart) (_ : 0 < α P.regularElement), P.rootSpace α := by
  refine le_antisymm (iSup₂_le fun α hα => le_iSup₂_of_le α hα.2 le_rfl) ?_
  refine iSup₂_le fun α hα => ?_
  by_cases he : P.rootSpace α = ⊥
  · rw [he]; exact bot_le
  have ha : α ≠ 0 := by rintro rfl; exact (lt_irrefl (0 : ℝ)) hα
  exact le_iSup₂_of_le α ⟨⟨ha, he⟩, hα⟩ le_rfl

theorem map_parabolicSubalgebra (h : R.ad g P.regular = Q.regular) :
    P.parabolicSubalgebra.map (R.ad g) = Q.parabolicSubalgebra := by
  let e := (lift h).split.dualMap
  have he : (lift h).split Q.regularElement = P.regularElement := by
    apply Subtype.ext
    change R.ad g⁻¹ Q.regular = P.regular
    rw [← h, ← R.ad_mul, inv_mul_cancel, R.ad_one]
  have hev (α : Module.Dual ℝ P.splitPart) : e α Q.regularElement = α P.regularElement :=
    congrArg α he
  have hr (α : Module.Dual ℝ P.splitPart) : (P.rootSpace α).map (R.ad g) = Q.rootSpace (e α) :=
    WeylLift.rootSpace_map g (map_split h) α
  rw [ParabolicPair.parabolicSubalgebra, ParabolicPair.parabolicSubalgebra,
    Submodule.map_sup, hr, map_zero, nilradical_eq, nilradical_eq]
  congr 1
  simp only [Submodule.map_iSup, hr]
  refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun β hβ => ?_)
  · exact le_iSup₂_of_le (e α) (by rw [hev]; exact hα) le_rfl
  · obtain ⟨α, rfl⟩ := e.surjective β
    exact le_iSup₂_of_le α (by rwa [← hev]) le_rfl

theorem map_parabolic (h : R.ad g P.regular = Q.regular) :
    Q.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Q.mem_parabolicSubgroup, Subgroup.mem_map_equiv, P.mem_parabolicSubgroup]
  have inj : Function.Injective (R.ad g) := Function.LeftInverse.injective
    (g := R.ad g⁻¹) (fun X => by rw [← R.ad_mul, inv_mul_cancel, R.ad_one])
  have e : R.ad g ∘ₗ R.ad ((MulAut.conj g).symm x) = R.ad x ∘ₗ R.ad g := by
    apply LinearMap.ext
    intro X
    change R.ad g (R.ad (g⁻¹ * x * g) X) = R.ad x (R.ad g X)
    rw [← R.ad_mul, ← mul_assoc, mul_inv_cancel_left, R.ad_mul]
  rw [← (Submodule.map_injective_of_injective inj).eq_iff (b := P.parabolicSubalgebra),
    ← Submodule.map_comp, e, Submodule.map_comp, map_parabolicSubalgebra h]

theorem lift_carries (h : R.ad g P.regular = Q.regular) : (lift h).Carries :=
  WeylLift.carries_ofSplit g (map_split h) (map_parabolic h)

end Grading
end Langlands.Endoscopy.GenericIntertwining.SmoothModel

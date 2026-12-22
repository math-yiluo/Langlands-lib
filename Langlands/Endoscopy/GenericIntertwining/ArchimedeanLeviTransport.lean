import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradings
import Langlands.Representation.RealReductive.LeviInnerType

/-! # Smooth Weyl lifts from transport of Levi subgroups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.Shimura
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w
variable {G : Type v} [Group G]

/-- The transporter in the ambient group, with conjugation from source to target. -/
def Transports (L M : Subgroup G) (g : G) : Prop := ∀ x, g * x * g⁻¹ ∈ M ↔ x ∈ L

namespace Transports
variable {L M N : Subgroup G} {g f : G}

theorem symm (h : Transports L M g) : Transports M L g⁻¹ := by
  intro x
  rw [← h]
  simp [← mul_assoc]

theorem comp (hf : Transports M N f) (hg : Transports L M g) : Transports L N (f*g) := by
  intro x
  rw [mul_inv_rev, mul_assoc f g, ← mul_assoc _ _ f⁻¹, mul_assoc f, hf, hg]

theorem iff_map : Transports L M g ↔ M = L.map (MulAut.conj g).toMonoidHom := by
  constructor
  · intro h
    ext x
    rw [Subgroup.mem_map_equiv]
    exact (h.symm x).symm.trans (by simp [MulAut.conj_symm_apply])
  · intro h x
    rw [h, Subgroup.mem_map_equiv]
    simp [MulAut.conj_symm_apply, ← mul_assoc]

end Transports

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {P Q : ParabolicPair R} {g : G}

namespace WeylLift

/-- A normal conjugate of a self-adjoint element is self-adjoint. -/
private theorem selfAdjoint_of_normal {X : A} (hx : R.dagger X = X)
    (hn : Commute (R.ad g X) (R.dagger (R.ad g X))) : R.dagger (R.ad g X) = R.ad g X := by
  let Y := R.ad g X
  let a := R.toUnits g
  have ha : Y * (a : A) = (a : A) * X := by
    unfold Y a
    rw [R.ad_apply, mul_assoc _ (↑(R.toUnits g)⁻¹ : A), Units.inv_mul, mul_one]
  let z := R.dagger Y * (a : A) - (a : A) * X
  have hz : Y * z = z * X := by
    change Commute Y (R.dagger Y) at hn
    unfold z
    rw [mul_sub, sub_mul, ← mul_assoc Y (R.dagger Y), hn.eq, mul_assoc (R.dagger Y),
      ha, ← mul_assoc Y (a : A), ha, mul_assoc (R.dagger Y)]
  have he : z = 0 := by
    by_contra h
    have hp := involutionTraceForm_self_pos R.dagger_isPositive h
    change 0 < involutionTraceForm R.dagger (R.dagger Y * (a : A) - (a : A) * X) z at hp
    rw [map_sub (involutionTraceForm R.dagger), LinearMap.sub_apply, involutionTraceForm_mul_left,
      involutionTraceForm_mul_right, R.dagger.apply_apply, hx, hz, sub_self] at hp
    exact (lt_irrefl _ hp)
  exact a.isUnit.mul_right_cancel (show R.dagger Y * (a : A) = Y * (a : A) from
    (sub_eq_zero.mp he).trans ha.symm)

private theorem split_of_exp (h : ∀ V : Q.leviLie,
    g⁻¹ * (Q.leviExp V : G) * g ∈ P.leviSubgroup) {X : A} (hx : X ∈ P.splitPart) :
    R.ad g X ∈ Q.splitPart := by
  have hc (V : Q.leviLie) : Commute (R.toUnits (Q.leviExp V : G) : A) (R.ad g X) := by
    have he := (P.mem_leviSubgroup.mp (h V)) X hx
    rw [R.ad_mul, R.ad_mul] at he
    have he' := congrArg (R.ad g) he
    rw [R.ad_ad_inv, R.ad_apply (Q.leviExp V : G)] at he'
    have e := congrArg (fun W : A => W * (R.toUnits (Q.leviExp V : G) : A)) he'
    simp only [mul_assoc, Units.inv_mul, mul_one] at e
    exact e
  have hy (Y : A) (hY : Y ∈ Q.leviLie) : Commute (R.ad g X) Y := by
    apply Commute.symm
    apply commute_of_forall_exp_smul
    intro t
    have ht := hc ⟨t • Y, Q.leviLie.smul_mem t hY⟩
    rw [Q.toUnits_leviExp] at ht
    exact ht
  have hm : R.ad g X ∈ Q.leviLie := ⟨R.ad_mem_lieAlgebra_of_mem g (P.splitPart_le hx),
    fun Z hz => hy Z (Q.splitPart_le_leviLie hz)⟩
  exact Q.mem_splitPart _ hm.1
    (selfAdjoint_of_normal (P.dagger_eq X hx) (hy _ (Q.dagger_mem_leviLie hm)))
    (fun Y hY h => hy Y ⟨hY,fun Z hz => (h Z hz).symm⟩)

theorem map_split_of_exp (hf : ∀ V : P.leviLie, g * (P.leviExp V : G) * g⁻¹ ∈ Q.leviSubgroup)
    (hb : ∀ V : Q.leviLie, g⁻¹ * (Q.leviExp V : G) * g ∈ P.leviSubgroup) :
    P.splitPart.map (R.ad g) = Q.splitPart := by
  refine le_antisymm (by rintro _ ⟨X,hX,rfl⟩; exact split_of_exp hb hX) ?_
  intro Y hY
  refine ⟨R.ad g⁻¹ Y, split_of_exp (g := g⁻¹) ?_ hY, R.ad_ad_inv g Y⟩
  simpa only [inv_inv] using hf

theorem map_split_of_levi (h : Transports P.leviSubgroup Q.leviSubgroup g) :
    P.splitPart.map (R.ad g) = Q.splitPart := by
  apply map_split_of_exp
  · exact fun V => (h _).mpr (P.leviExp V).property
  · intro V
    simpa only [inv_inv] using (h.symm _).mpr (Q.leviExp V).property

theorem transports_iff_split : Transports P.leviSubgroup Q.leviSubgroup g ↔
    P.splitPart.map (R.ad g) = Q.splitPart :=
  ⟨map_split_of_levi, fun h => conj_mem_levi_iff g h⟩

/-- Use the representative itself, including when it lies outside the maximal compact. -/
def ofLevi (h : Transports P.leviSubgroup Q.leviSubgroup g) : WeylLift P Q :=
  ofSplit g (map_split_of_levi h)

@[simp] theorem ofLevi_rep (h : Transports P.leviSubgroup Q.leviSubgroup g) :
    (ofLevi h).rep = g := rfl

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} (i : OpenRealization S R) {D E : ParabolicPair S}

private theorem exp_mem_image (D : ParabolicPair S) (V : (i.ambient D).leviLie) :
    ((i.ambient D).leviExp V : G) ∈ D.leviSubgroup.map i.inc := by
  obtain ⟨x,hx⟩ := i.exp_mem_range ⟨V,V.property.1⟩
  change i.inc x = ((i.ambient D).leviExp V : G) at hx
  exact ⟨x,(i.mem_levi D x).mp (hx.symm ▸ ((i.ambient D).leviExp V).property),hx⟩

private theorem image_le_ambient (D : ParabolicPair S) :
    D.leviSubgroup.map i.inc ≤ (i.ambient D).leviSubgroup := by
  rintro _ ⟨x,hx,rfl⟩
  exact (i.mem_levi D x).mpr hx

theorem map_split_of_open_levi
    (h : Transports (D.leviSubgroup.map i.inc) (E.leviSubgroup.map i.inc) g) :
    (i.ambient D).splitPart.map (R.ad g) = (i.ambient E).splitPart := by
  apply map_split_of_exp
  · exact fun V => image_le_ambient i E ((h _).mpr (exp_mem_image i D V))
  · intro V
    apply image_le_ambient i D
    simpa only [inv_inv] using (h.symm _).mpr (exp_mem_image i E V)

/-- An ambient Weyl lift from the transporter of the two open-subgroup Levis. -/
def ofOpenLevi (h : Transports (D.leviSubgroup.map i.inc) (E.leviSubgroup.map i.inc) g) :
    WeylLift (i.ambient D) (i.ambient E) := ofSplit g (map_split_of_open_levi i h)

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel

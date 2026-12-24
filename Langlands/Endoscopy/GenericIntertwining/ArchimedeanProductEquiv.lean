import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeProduct
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationProof

/-! # Factorization of the quotient for a length-additive product -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} (w : WeylLift P Q)

theorem class_eq_iff (x y : radical Q) :
    (Quotient.mk _ x : w.domain) = Quotient.mk _ y ↔
      w.rep⁻¹ * ((y : G) * (x : G)⁻¹) * w.rep ∈ radical P := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply]
  change w.rep⁻¹ * ((y : G) * (x : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P ↔ _
  rw [inv_inv]

theorem radical_factor (hw : w.HasOppositeRepresentatives) (n : radical Q) :
    ∃ (m : radical P) (u : w.complement), (n : G) =
      w.rep * (m : G) * w.rep⁻¹ * (u.val : G) := by
  obtain ⟨u, hu⟩ := (w.complement_bijective hw).2 (Quotient.mk _ n)
  refine ⟨⟨_, (w.class_eq_iff _ _).mp hu⟩, u, ?_⟩
  dsimp
  group

variable {a : WeylLift P Q} {b : WeylLift Q S} {c : WeylLift P S}

namespace NoCancellation

theorem move_opposite (h : a.NoCancellation b) {v : radical S} (hv : v ∈ b.complement) :
    a.rep⁻¹ * (b.rep⁻¹ * (v : G) * b.rep) * a.rep ∈ P.coverNbar (MonoidHom.id G) := by
  have h₁ := (b.mem_complement _).mp hv
  rw [Q.coverNbar_id] at h₁
  have h₂ := b.tendsto_splitFlow_conj (-S.regularElement)
    (S.tendsto_splitFlow_neg_regular (S.coverN_id.le v.property))
  have h₃ : Tendsto (Q.splitFlow (a.split.symm P.regularElement)
      (b.rep⁻¹ * (v : G) * b.rep)) atTop (𝓝 1) := by
    apply Q.oppositePair.tendsto_splitFlow_mono h₁ h₂
    intro α hα ha
    rw [Q.positiveRoots_oppositePair] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    simp only [LinearMap.neg_apply, map_neg, neg_neg] at ha
    exact neg_lt_zero.mpr (h β ⟨hβ, ha⟩)
  rw [← P.tendsto_splitFlow_regular_iff]
  simpa only [LinearEquiv.apply_symm_apply] using a.tendsto_splitFlow_conj _ h₃

variable (h : a.NoCancellation b) (ha : a.HasOppositeRepresentatives)
  (hb : b.HasOppositeRepresentatives) (z : P.zeroLeviSubgroup)
  (hz : c.rep = b.rep * a.rep * (z : G))

/-- Multiplication before passing to the quotient. -/
def representative (t : a.domain × b.domain) : radical S :=
  ⟨_, (h.product ha hb z hz).mem t.1 t.2⟩

theorem representative_mem (t : a.domain × b.domain) :
    h.representative ha hb z hz t ∈ c.complement := by
  let u := (a.complementEquiv ha).symm t.1
  let v := (b.complementEquiv hb).symm t.2
  have hm := (P.coverNbar (MonoidHom.id G)).mul_mem
    ((a.mem_complement _).mp u.property) (h.move_opposite v.property)
  rw [P.coverNbar_id] at hm
  have hl := P.leviSubgroup.inv_mem z.property.1
  have h₁ := P.oppositePair.conj_mem_nilradicalSubgroup hl hm
  rw [c.mem_complement, P.coverNbar_id]
  change c.rep⁻¹ * (b.rep * (u.val : G) * b.rep⁻¹ * (v.val : G)) * c.rep ∈ _
  rw [hz]
  convert h₁ using 1
  group

theorem representative_class (t : a.domain × b.domain) :
    (Quotient.mk _ (h.representative ha hb z hz t) : b.domain) = t.2 := by
  let p := h.product ha hb z hz
  refine Eq.trans ?_ (p.section_v t.2)
  apply (b.class_eq_iff _ _).mpr
  change b.rep⁻¹ * ((p.v t.2 : G) * (b.rep * (p.u t.1 : G) * b.rep⁻¹ * (p.v t.2 : G))⁻¹) *
    b.rep ∈ radical Q
  convert (radical Q).inv_mem (p.u t.1).property using 1
  group

theorem chart_injective : Function.Injective (h.product ha hb z hz).chart := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ he
  let p := h.product ha hb z hz
  let f := h.representative ha hb z hz
  have hm : f (x', y') * (f (x, y))⁻¹ ∈ c.intersection :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have eq : f (x', y') = f (x, y) :=
    mul_inv_eq_one.mp (Subgroup.disjoint_def.mp c.disjoint_complement hm
      (c.complement.mul_mem (h.representative_mem ha hb z hz _)
        (c.complement.inv_mem (h.representative_mem ha hb z hz _))))
  have ey : y' = y := (h.representative_class ha hb z hz (x', y')).symm.trans
    ((congrArg (fun n => (Quotient.mk _ n : b.domain)) eq).trans
      (h.representative_class ha hb z hz (x, y)))
  subst y'
  have e := congrArg (fun n : radical S => (n : G)) eq
  change b.rep * (p.u x' : G) * b.rep⁻¹ * (p.v y : G) =
    b.rep * (p.u x : G) * b.rep⁻¹ * (p.v y : G) at e
  have eu : p.u x' = p.u x :=
    Subtype.ext (mul_left_cancel (mul_right_cancel (mul_right_cancel e)))
  have ex : x' = x := by rw [← p.section_u x', eu, p.section_u]
  rw [ex]

theorem chart_surjective : Function.Surjective (h.product ha hb z hz).chart := by
  intro x
  induction x using Quotient.inductionOn with
  | _ n =>
    obtain ⟨q, v, hn⟩ := b.radical_factor hb n
    obtain ⟨m, u, hq⟩ := a.radical_factor ha q
    refine ⟨(a.complementEquiv ha u, b.complementEquiv hb v), ?_⟩
    apply (c.class_eq_iff _ _).mpr
    simp only [product, Equiv.symm_apply_apply, hz, hn, hq]
    have hl := P.leviSubgroup.inv_mem z.property.1
    apply P.coverN_id.ge
    convert P.conj_mem_nilradicalSubgroup hl (P.coverN_id.le m.property) using 1
    group

include h ha hb z hz in
theorem hasOppositeRepresentatives : c.HasOppositeRepresentatives := by
  intro x
  obtain ⟨t, rfl⟩ := h.chart_surjective ha hb z hz x
  exact ⟨h.representative ha hb z hz t, rfl, (c.mem_complement _).mp
    (c.complement.inv_mem (h.representative_mem ha hb z hz t))⟩

/-- The length-additive chart with its inverse determined by the two factorizations. -/
def productEquiv : a.domain × b.domain ≃ c.domain :=
  Equiv.ofBijective (h.product ha hb z hz).chart
    ⟨h.chart_injective ha hb z hz, h.chart_surjective ha hb z hz⟩

end NoCancellation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

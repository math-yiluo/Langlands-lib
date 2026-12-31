import Langlands.Representation.CuspidalInduction.CoverStart


/-! Convert the uniform overlap identity of KS into Definition A.2
on the conjugates of the smaller compact open subgroup. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {q : E →* G}
  {B H : Subgroup G} {s : H →* E}

def unconj (h : B ≤ H) (x : G) : conjugates B x →* H :=
  ((MulAut.conj x⁻¹).toMonoidHom.comp (conjugates B x).subtype).codRestrict H (by
    rintro ⟨a,⟨b,hb,rfl⟩⟩
    change x⁻¹ * (x*b*x⁻¹) * (x⁻¹)⁻¹ ∈ H
    simpa [mul_assoc] using h hb)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem unconj_mem (h : B ≤ H) (x : G) (a : conjugates B x) :
    (unconj h x a).val ∈ B := by
  obtain ⟨a,b,hb,rfl⟩ := a
  change x⁻¹ * (x*b*x⁻¹) * (x⁻¹)⁻¹ ∈ B
  simpa [mul_assoc] using hb

theorem local_section (onto : Function.Surjective q) (lift : Continuous s ∧ ∀ x : H, q (s x) = x.val)
    (sub : B ≤ H) (comp : ∀ a : E,
      ∀ x y : H, x.val ∈ B → y.val ∈ B → y.val = q a * x.val * (q a)⁻¹ →
      s y = a * s x * a⁻¹) :
    Nonempty (SectionAt q (conjugates B)) := by
  choose l hl using onto
  refine ⟨⟨fun x => (MulAut.conj (l x)).toMonoidHom.comp (s.comp (unconj sub x)),?_,?_,?_⟩⟩
  · intro x
    have hc : Continuous (unconj sub x) :=
      (show Continuous (fun a : conjugates B x => x⁻¹ * a.val * (x⁻¹)⁻¹) by
        fun_prop).subtype_mk _
    exact (continuous_const.mul (lift.1.comp hc)).mul continuous_const
  · intro x a
    change q (l x * s (unconj sub x a) * (l x)⁻¹) = _
    rw [map_mul,map_mul,map_inv,hl,lift.2]
    change x * (x⁻¹*a.val*(x⁻¹)⁻¹) * x⁻¹ = _
    simp [mul_assoc]
  · intro e x y a b eq
    have hab := comp ((l y)⁻¹ * e * l x) (unconj sub x a) (unconj sub y b)
      (unconj_mem sub x a) (unconj_mem sub y b) (by
        change y⁻¹ * b.val * (y⁻¹)⁻¹ = _ * (x⁻¹ * a.val * (x⁻¹)⁻¹) * _
        simp [eq,hl,mul_assoc])
    change l y * s (unconj sub y b) * (l y)⁻¹ =
      e * (l x * s (unconj sub x a) * (l x)⁻¹) * e⁻¹
    rw [hab]
    simp [mul_assoc]

end CuspidalInduction.Cover

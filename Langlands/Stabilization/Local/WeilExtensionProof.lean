import Langlands.Stabilization.Local.WeilExtension
import Langlands.Stabilization.Local.WeilLocalizationProof
import Langlands.Stabilization.Local.WeilAbelianizationProof

/-! # Gluing continuous Weil cocycles along the splitting kernel -/

noncomputable section
namespace Langlands.Stabilization.Local.WeilExtension

open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization

universe u v w

section Gluing

variable {Γ W L : Type*} [Group Γ] [Group W] [Group L]
  [TopologicalSpace W] [TopologicalSpace L]
  {A : Type v} [CommGroup A] [TopologicalSpace A] {B : Type w} [CommGroup B]
  {D : Terms Γ A B} {q : W →* Γ} (j : L →ₜ* W)

private def conjugate (g : W) (k : q.ker) : q.ker :=
  ⟨g * k.val * g⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp k.property,
      mul_one, mul_inv_cancel]⟩

private theorem restrict_conjugate (x : Cocycle D q) (g : W) (k : q.ker) :
    x.restrict (conjugate g k) = D.first (q g) (x.restrict k) := by
  have h : (conjugate g k).val * g = g * k.val := inv_mul_cancel_right _ _
  change x.f (conjugate g k).val = D.first (q g) (x.f k.val)
  apply mul_right_cancel (b := x.f g)
  rw [← show x.f ((conjugate g k).val * g) = x.f (conjugate g k).val * x.f g by
        rw [x.law, MonoidHom.mem_ker.mp (conjugate g k).property, map_one, MulAut.one_apply],
    h, x.law, mul_comm]

private theorem restrict_d (x : Cocycle D q) (k : q.ker) : D.d (x.restrict k) = 1 := by
  have h := x.compat k.val
  rw [MonoidHom.mem_ker.mp k.property, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (a := x.b) (by rw [mul_one]; exact h.symm)

private theorem glue [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup W]
    [IsTopologicalGroup A] (hq : Continuous q) (surj : Function.Surjective (q.comp j.toMonoidHom))
    (x : Cocycle D (q.comp j.toMonoidHom)) (χ : q.ker →ₜ* A)
    (equiv : ∀ g k, χ (conjugate g k) = D.first (q g) (χ k))
    (hd : ∀ k, D.d (χ k) = 1) (hloc : χ.comp (onKernel q j) = x.restrict) :
    ∃ y : Cocycle D q, y.pull j = x ∧ y.restrict = χ := by
  obtain ⟨s, hs⟩ := surj.hasRightInverse
  have sec (a : Γ) : q (j (s a)) = a := hs a
  let l : W → L := s ∘ q
  have cl : Continuous l := (continuous_of_discreteTopology (f := s)).comp hq
  have ql (g : W) : q (j (l g)) = q g := sec _
  let k : W → q.ker := fun g => ⟨g * (j (l g))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ql, mul_inv_cancel]⟩
  have ck : Continuous k :=
    (continuous_id.mul (j.continuous.comp cl).inv).subtype_mk _
  have dec (g : W) : (k g).val * j (l g) = g := inv_mul_cancel_right _ _
  let f : W → A := fun g => χ (k g) * x.f (l g)
  have formula (a : q.ker) (b : L) : f (a.val * j b) = χ a * x.f b := by
    let t := l (a.val * j b)
    have ht : q (j t) = q (j b) := by
      rw [show q (j t) = q (a.val * j b) from ql _, map_mul,
        MonoidHom.mem_ker.mp a.property, one_mul]
    let z : (q.comp j.toMonoidHom).ker := ⟨b * t⁻¹, by
      change q (j (b * t⁻¹)) = 1
      rw [map_mul, map_inv, map_mul, map_inv, ht, mul_inv_cancel]⟩
    have hk : k (a.val * j b) = a * onKernel q j z := by
      apply Subtype.ext
      change a.val * j b * (j t)⁻¹ = a.val * j (b * t⁻¹)
      rw [map_mul, map_inv, mul_assoc]
    have hz : χ (onKernel q j z) = x.f z.val := DFunLike.congr_fun hloc z
    have hx := x.law z.val t
    rw [MonoidHom.mem_ker.mp z.property, map_one, MulAut.one_apply,
      show z.val * t = b from inv_mul_cancel_right _ _] at hx
    change χ (k (a.val * j b)) * x.f t = _
    rw [hk, map_mul, hz, mul_assoc, ← hx]
  have law (a a' : q.ker) (b b' : L) :
      f (a.val * j b * (a'.val * j b')) =
        f (a.val * j b) * D.first (q (a.val * j b)) (f (a'.val * j b')) := by
    have prod : a.val * j b * (a'.val * j b') =
        (a * conjugate (j b) a').val * j (b * b') := by
      change _ = a.val * (j b * a'.val * (j b)⁻¹) * j (b * b')
      rw [map_mul]
      group
    rw [prod, formula, formula, formula, map_mul χ, equiv, x.law,
      map_mul q, MonoidHom.mem_ker.mp a.property, one_mul, map_mul (D.first _)]
    change χ a * D.first (q (j b)) (χ a') * (x.f b * D.first (q (j b)) (x.f b')) = _
    ac_rfl
  have compat (a : q.ker) (b : L) :
      D.second (q (a.val * j b)) x.b = x.b * D.d (f (a.val * j b)) := by
    rw [map_mul q, MonoidHom.mem_ker.mp a.property, one_mul, formula, map_mul, hd, one_mul]
    exact x.compat b
  let y : Cocycle D q := {
    f := f
    continuous := (χ.continuous.comp ck).mul (x.continuous.comp cl)
    law := fun g h => by simpa only [dec] using law (k g) (k h) (l g) (l h)
    b := x.b
    compat := fun g => by simpa only [dec] using compat (k g) (l g) }
  refine ⟨y, ?_, ?_⟩
  · have he : f ∘ j = x.f := by
      funext b
      simpa only [Subgroup.coe_one, one_mul, map_one, Function.comp_apply] using formula 1 b
    unfold y Cocycle.pull
    simp only [he]
  · ext a
    have hx : x.f 1 = 1 := map_one x.restrict
    change f a.val = χ a
    simpa only [map_one, hx, mul_one] using formula a 1

end Gluing

attribute [local instance] FiniteGaloisLayer.galoisTopology

private theorem classes_conjugate {c : FundamentalClass.ClassFamily.{u}}
    {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
    {h : FundamentalClass.Restriction c} (S : WeilMapSystem c F Ω h)
    (E : FiniteGaloisIntermediateField F Ω) (g : S.WeilGroup) (k : (projection S E).ker) :
    toClasses S E (conjugate g k) =
      ideleClassEquiv (projection S E g).toRingEquiv (toClasses S E k) := by
  apply RelativeWeilGroup.inclusion_injective c F E
  rw [inclusion_toClasses]
  change S.toLevel E (g * k.val * g⁻¹) =
    RelativeWeilGroup.inclusion c F E
      (ideleClassEquiv (RelativeWeilGroup.projection c F E (S.toLevel E g)).toRingEquiv
        (toClasses S E k))
  rw [map_mul, map_mul, map_inv, ← RelativeWeilGroup.conjugation, inclusion_toClasses]

/-- The extension criterion at a finite place of full local degree. -/
theorem extend : Statement.{u,v,w} := by
  intro c F _ _ Ω _ _ _ h S E p unique j hj A _ _ _ B _ D x ψ
  have surj := projection_onto S E p unique j hj
  constructor
  · rintro ⟨he, hd, hl⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      have hq : Continuous (projection S E) :=
        (RelativeWeilGroup.continuousProjection c F E).continuous.comp (S.toLevel E).continuous
      let _ : DiscreteTopology (E ≃ₐ[F] E) := ⟨rfl⟩
      obtain ⟨y, hy, hχ⟩ := glue j hq surj x (ψ.comp (toClasses S E))
        (fun g k => by
          change ψ (toClasses S E (conjugate g k)) = D.first _ (ψ (toClasses S E k))
          rw [classes_conjugate, he])
        (fun k => hd (toClasses S E k)) hl
      refine ⟨Quotient.mk _ y, ⟨congrArg (Quotient.mk _) hy, hχ⟩, ?_⟩
      rintro z ⟨hz, hχz⟩
      apply localization_injective j D surj
      exact Prod.ext (hz.trans (congrArg (Quotient.mk _) hy.symm)) (hχz.trans hχ.symm)
  · rintro ⟨z, ⟨hl, hc⟩, _⟩
    subst x
    induction z using Quotient.inductionOn with
    | _ y =>
      change y.restrict = ψ.comp (toClasses S E) at hc
      have onto := (classes_open S E).surjective
      refine ⟨?_, ?_, ?_⟩
      · intro σ a
        obtain ⟨b, rfl⟩ := surj σ
        obtain ⟨k, rfl⟩ := onto a
        have he := restrict_conjugate y (j b) k
        rw [hc] at he
        change ψ (toClasses S E (conjugate (j b) k)) =
          D.first (projection S E (j b)) (ψ (toClasses S E k)) at he
        rw [classes_conjugate] at he
        exact he
      · intro a
        obtain ⟨k, rfl⟩ := onto a
        have hd := restrict_d y k
        rw [hc] at hd
        exact hd
      · rw [← hc]
        rfl

end Langlands.Stabilization.Local.WeilExtension

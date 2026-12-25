import Langlands.Stabilization.Local.WeilLocalization
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferReduction

/-! # Detecting continuous two-term classes by one localization and restriction -/

noncomputable section
namespace Langlands.Stabilization.Local.WeilLocalization

open NumberField ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u v w t

section Classes

variable {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A] [TopologicalSpace A]
  {B : Type w} [CommGroup B] {D : Terms Γ A B}
  {W : Type t} [Group W] [TopologicalSpace W] {q : W →* Γ}
  {L : Type*} [Group L] [TopologicalSpace L] (j : L →ₜ* W)

/-- A single coboundary witnessing local equivalence works on the entire group
as soon as the two restrictions agree. -/
theorem equivalent_of_local (surj : Function.Surjective (q.comp j.toMonoidHom))
    (x y : Cocycle D q) (loc : Equivalent (x.pull j) (y.pull j))
    (eq : x.restrict = y.restrict) : Equivalent x y := by
  obtain ⟨a, hb, ha⟩ := loc
  refine ⟨a, hb, fun g => ?_⟩
  obtain ⟨l, hl⟩ := surj (q g)
  change q (j l) = q g at hl
  let k := g * (j l)⁻¹
  have hk : q k = 1 := by rw [map_mul, map_inv, hl, mul_inv_cancel]
  have hxy : x.f k = y.f k := congrArg (fun r : q.ker →ₜ* A => r ⟨k, hk⟩) eq
  have hloc : y.f (j l) = a⁻¹ * x.f (j l) * D.first (q (j l)) a := ha l
  have hkl : k * j l = g := inv_mul_cancel_right _ _
  rw [← hkl, y.law, x.law, map_mul q k (j l), hk, one_mul, map_one, MulAut.one_apply,
    MulAut.one_apply, hxy, hloc]
  ac_rfl

theorem localization_injective (D : Terms Γ A B)
    (surj : Function.Surjective (q.comp j.toMonoidHom)) :
    Function.Injective (fun x : H10 D q => (localize j x, character x)) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ x y =>
    intro eq
    apply Quotient.sound
    apply equivalent_of_local j surj x y _ (congrArg Prod.snd eq)
    exact Quotient.exact (congrArg Prod.fst eq)

theorem finite_iff_images (surj : Function.Surjective (q.comp j.toMonoidHom))
    (X : Set (H10 D q)) : X.Finite ↔ (localize j '' X).Finite ∧ (character '' X).Finite := by
  refine ⟨fun h => ⟨h.image _, h.image _⟩, ?_⟩
  rintro ⟨hl, hc⟩
  apply Set.Finite.of_finite_image _ (localization_injective j D surj).injOn
  apply (hl.prod hc).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

end Classes

/-- With a unique place above `p`, the decomposition group is all of the Galois group. -/
theorem projection_onto {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F]
    [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (p : Langlands.Global.FinitePlace F) (unique : Subsingleton (FinitePlacesAbove E p))
    (j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup) (hj : S.IsLocalWeilMap p j) :
    Function.Surjective ((projection S E).comp j.toMonoidHom) := by
  obtain ⟨w, e, x, i, hi, he⟩ := hj.exists_level E
  let π := RelativeWeilGroup.projection c F E
  have onto : Function.Surjective (π.comp i.toMonoidHom) := by
    intro σ
    change σ ∈ (π.comp i.toMonoidHom).range
    rw [RelativeWeilGroup.range_projection_comp_eq hi, mem_range_decompositionHom_iff]
    exact congrArg Subtype.val (unique.elim
      ⟨finitePlaceEquiv σ.toRingEquiv w.val, liesOver_finitePlaceEquiv p w.val σ⟩ w)
  intro σ
  obtain ⟨g, hg⟩ := onto (π x * σ * (π x)⁻¹)
  change π (i g) = _ at hg
  refine ⟨g, ?_⟩
  change π (S.toLevel E (j g)) = σ
  rw [he, map_mul, map_mul, map_inv, hg]
  group

theorem localization : Statement.{u,v,w} := by
  intro c F _ _ Ω _ _ _ h S E p unique j hj
  have onto := projection_onto S E p unique j hj
  exact ⟨onto, fun D => ⟨localization_injective j D onto, finite_iff_images j onto⟩⟩

end Langlands.Stabilization.Local.WeilLocalization

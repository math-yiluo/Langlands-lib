import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentLevi
import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! Extracting the split exponent of a special Levi constituent. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {P : ParabolicPair S}
  (π : HilbertRepresentation.{v,d} P.leviSubgroup)

/-- The character of the split part acting on a special Levi representation. -/
def SplitAction (ξ : P.ComplexDual) : Prop :=
  ∀ X v, π.action (P.splitPartExp X) v = Complex.exp (ξ X) • v

theorem exists_splitAction (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    ∃ ξ : P.ComplexDual, SplitAction π ξ ∧ ∀ X, (ξ X).re = 0 := by
  have : Nontrivial π.Space := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : π.Space)
  have hs (X : P.splitPart) := exists_eq_scalar_of_unitary_commute π.action hu hi
    (π.action (P.splitPartExp X)) fun g => (P.commute_splitPartExp g X).symm.map π.action
  choose f hf using hs
  have act (X : P.splitPart) (x : π.Space) : π.action (P.splitPartExp X) x = f X • x := by
    rw [hf]; rfl
  have hc : Continuous f := by
    have hn : ⟪v,v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    have eq : f = fun X => ⟪v,π.action (P.splitPartExp X) v⟫_ℂ / ⟪v,v⟫_ℂ := by
      funext X
      rw [act, inner_smul_right, mul_div_cancel_right₀ _ hn]
    rw [eq]
    exact (continuous_const.inner (π.continuous_action.comp
      (P.continuous_splitPartExp.prodMk continuous_const))).div_const _
  have hz : f 0 = 1 := by
    apply smul_left_injective ℂ hv
    change f 0 • v = (1 : ℂ) • v
    rw [← act, P.splitPartExp_zero, map_one, one_smul]; rfl
  have ha (X Y : P.splitPart) : f (X + Y) = f X * f Y := by
    apply smul_left_injective ℂ hv
    change f (X + Y) • v = (f X * f Y) • v
    rw [← act, P.splitPartExp_add, map_mul, mul_smul]
    change π.action (P.splitPartExp X) (π.action (P.splitPartExp Y) v) = _
    rw [act, act]
  obtain ⟨l,hl⟩ := RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add hc hz ha
  refine ⟨l, fun X x => (act X x).trans (by rw [hl]; rfl), fun X => ?_⟩
  have hn : ‖π.action (P.splitPartExp X) v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [act, hl, norm_smul, Complex.norm_exp] at hn
  have hn' := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (hn.trans (one_mul ‖v‖).symm)
  rw [Real.exp_eq_one_iff] at hn'
  exact hn'

/-- Restriction from the special Levi to its zero Levi. -/
abbrev onZero := π.comap (Subgroup.inclusion (show P.zeroLeviSubgroup ≤ P.leviSubgroup from
  fun _ hx => hx.1)) (continuous_subtype_val.subtype_mk _)

variable {π} {ξ : P.ComplexDual}

theorem SplitAction.action (hl : SplitAction π ξ) (m : P.leviSubgroup) (x : π.Space) :
    π.action m x = Complex.exp (ξ (P.splitCoord m)) •
      (onZero π).action (P.zeroLeviPart m) x := by
  let z : P.leviSubgroup := ⟨P.zeroLeviPart m,(P.zeroLeviPart m).property.1⟩
  have he : z * P.splitPartExp (P.splitCoord m) = m := Subtype.ext (P.zeroLeviPart_mul_splitPartExp m)
  calc
    _ = π.action (z * P.splitPartExp (P.splitCoord m)) x := by rw [he]
    _ = π.action z (π.action (P.splitPartExp (P.splitCoord m)) x) := by rw [map_mul]; rfl
    _ = _ := by rw [hl, map_smul]; rfl

theorem SplitAction.irreducible (hl : SplitAction π ξ) (hi : π.IsIrreducible) :
    (onZero π).IsIrreducible := by
  refine ⟨hi.1, fun W hc hw => hi.2 W hc ?_⟩
  intro m x hx
  rw [hl.action]
  exact W.smul_mem _ (hw _ _ hx)

theorem SplitAction.inducing (hl : SplitAction π ξ) (ν : P.ComplexDual)
    (s : P.inducingSubgroup) (x : π.Space) :
    P.inducingRep (onZero π) (ν + ξ) s x =
      Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
        (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) • π.action (P.inducingLevi s) x := by
  rw [P.inducingRep_apply, smul_apply, hl.action, smul_smul, ← Complex.exp_add]
  congr 2
  change ν _ + ξ _ + _ = _
  ring

/-- The zero group of the special Levi is the zero Levi, whose own zero group is itself. -/
def zeroEquiv (P : ParabolicPair S) : P.leviGroup.zeroGroup ≃ₜ* P.zeroLevi.zeroGroup :=
  let e : P.leviGroup.zeroGroup ≃ₜ* P.zeroLeviSubgroup :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  e.trans P.zeroLeviZeroGroupEquiv.symm

variable [MeasurableSpace P.leviGroup.zeroGroup] [BorelSpace P.leviGroup.zeroGroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  {μ : Measure P.leviGroup.zeroGroup}

theorem tempered_onZero (h : IsTempered P.leviGroup π μ) :
    IsTempered P.zeroLevi (onZero π) (μ.map (zeroEquiv P)) := by
  have inc {x : π.Space} (hx : x ∈ kFiniteVectors (linearRepresentation (onZero π).action)
      P.zeroLevi.maximalCompact) :
      x ∈ kFiniteVectors (linearRepresentation π.action) P.leviGroup.maximalCompact := by
    rw [mem_kFiniteVectors_iff] at hx ⊢
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : P.zeroLevi.maximalCompact =>
      (onZero π).action k x)) := hx
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun k : P.zeroLevi.maximalCompact => (onZero π).action k x))
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    let m : P.zeroLeviSubgroup := ⟨k.val.val,k.val.property,
      P.leviGroup.maximalCompact_le_zeroGroup k.property⟩
    have hm : m ∈ P.zeroLevi.maximalCompact := by
      rw [P.zeroLevi_maximalCompact]
      exact (SetLike.ext_iff.mp P.leviGroup_maximalCompact k.val).mp k.property
    exact ⟨⟨m,hm⟩,rfl⟩
  refine ⟨fun g => h.1 ((zeroEquiv P).symm g), ?_⟩
  intro p hp x hx y hy
  have hc : Continuous (fun g : P.zeroLevi.zeroGroup => ⟪x, (onZero π).action g y⟫_ℂ) :=
    continuous_const.inner ((onZero π).continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  apply (memLp_map_measure_iff hc.aestronglyMeasurable
    (zeroEquiv P).continuous.measurable.aemeasurable).mpr
  exact h.2 p hp x (inc hx) y (inc hy)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

import Langlands.Endoscopy.Tempered.TraceWeilDataStatement
import Langlands.Endoscopy.Tempered.MinimalKottwitzProof
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines Theta.WeilIndex.Internal

namespace TraceDecomposition
variable {F S R V : Type} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup R] [Module F R] [AddCommGroup V] [Module F V]

private theorem regular {β : LinearMap.BilinForm F V} {C : CartanLines F} [CharZero F]
    (h : MatrixTrace β C) : β.IsSymm ∧ β.SeparatingLeft := by
  cases h.realizes with
  | blocks _ _ _ _ _ _ hs hn _ _ _ => exact ⟨hs, hn⟩

private theorem complement [FiniteDimensional F V] (β : LinearMap.BilinForm F V)
    (hs : β.IsSymm) (ι : S →ₗ[F] V) (h : (β.comp ι ι).SeparatingLeft) :
    ∃ d : (S × β.orthogonal (LinearMap.range ι)) ≃ₗ[F] V,
      (∀ t, d (t,0) = ι t) ∧ (∀ t x, β (ι t) (d (0,x)) = 0) := by
  have hi : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    apply h t
    intro y
    simp [LinearMap.BilinForm.comp_apply, ht]
  have hc : IsCompl (LinearMap.range ι) (β.orthogonal (LinearMap.range ι)) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hs.isRefl, Submodule.disjoint_def]
    rintro _ ⟨t,rfl⟩ hx
    have ht : t = 0 := h t fun y => (hs.eq (ι t) (ι y)).trans (hx _ ⟨y, rfl⟩)
    rw [ht, map_zero]
  let d := ((LinearEquiv.ofInjective ι hi).prodCongr (LinearEquiv.refl F _)).trans
    (Submodule.prodEquivOfIsCompl _ _ hc)
  refine ⟨d, fun t => ?_, fun t x => ?_⟩
  · change ι t + 0 = ι t
    rw [add_zero]
  · change β (ι t) (ι 0 + x.val) = 0
    rw [map_zero, zero_add]
    exact x.property _ ⟨t,rfl⟩

private def halfQ (β : LinearMap.BilinForm F V) : QuadraticForm F V :=
  LinearMap.BilinMap.toQuadraticMap ((2 : F)⁻¹ • β)

private theorem halfQ_apply (β : LinearMap.BilinForm F V) (x : V) : halfQ β x = β x x / 2 := by
  simp [halfQ, div_eq_mul_inv, mul_comm]

private theorem polar_halfQ [CharZero F] (β : LinearMap.BilinForm F V) (hs : β.IsSymm) :
    (halfQ β).polarBilin = β := by
  unfold halfQ
  rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
  ext x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
  rw [hs.eq y x]
  ring

private def right (β : LinearMap.BilinForm F V) (d : (S × R) ≃ₗ[F] V) :
    LinearMap.BilinForm F R :=
  let j := d.toLinearMap.comp (LinearMap.inr F S R)
  β.comp j j

private theorem right_sep (β : LinearMap.BilinForm F V) (d : (S × R) ≃ₗ[F] V)
    (hs : β.IsSymm) (hn : β.SeparatingLeft) (ho : ∀ s r, β (d (s,0)) (d (0,r)) = 0) :
    (right β d).SeparatingLeft := by
  intro x hx
  have he : d (0,x) = 0 := by
    apply hn
    intro v
    obtain ⟨⟨s,r⟩,rfl⟩ := d.surjective v
    have hp : (s,r) = (s,0) + (0,r) := by simp
    rw [hp, map_add, map_add, hs.eq _ (d (s,0)), ho, zero_add]
    exact hx r
  exact congrArg Prod.snd (d.injective (he.trans (map_zero d).symm))

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private def eps (C : CartanLines F) (ψ : UnitaryAdditiveCharacter F) : ℂˣ :=
  Units.mk0 (epsilonProduct ψ C) (epsilonProduct_ne ψ C)

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem split_half [FiniteDimensional F S] [TopologicalSpace S] [IsModuleTopology F S]
    [FiniteDimensional F R] [TopologicalSpace R] [IsModuleTopology F R]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    (β : LinearMap.BilinForm F V) (b : LinearMap.BilinForm F S) (d : (S × R) ≃ₗ[F] V)
    (hs : β.IsSymm) (hb : ∀ s t, β (d (s,0)) (d (t,0)) = b s t)
    (ho : ∀ s r, β (d (s,0)) (d (0,r)) = 0) (x : V) :
    β x x / 2 = halfQ b (linearEquivToContinuousAddEquiv d.symm x).1 +
      halfQ (right β d) (linearEquivToContinuousAddEquiv d.symm x).2 := by
  obtain ⟨⟨s,r⟩,rfl⟩ := d.surjective x
  rw [linearEquivToContinuousAddEquiv_apply, LinearEquiv.symm_apply_apply, halfQ_apply, halfQ_apply]
  change β (d (s,r)) (d (s,r)) / 2 = b s s / 2 + β (d (0,r)) (d (0,r)) / 2
  have hp : (s,r) = (s,0) + (0,r) := by simp
  rw [hp, map_add, map_add β, LinearMap.add_apply, map_add, map_add, hb,
    hs.eq (d (0,r)) (d (s,0)), ho, add_zero, zero_add, add_div]

private theorem right_degree [FiniteDimensional F R] [TopologicalSpace R] [IsModuleTopology F R]
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F V) (d : (S × R) ≃ₗ[F] V)
    (hs : β.IsSymm) (hn : β.SeparatingLeft) (ho : ∀ s r, β (d (s,0)) (d (0,r)) = 0) :
    IsCharacterOfSecondDegree (fun x => ψ.complex (halfQ (right β d) x)) := by
  simp_rw [halfQ_apply]
  exact Triangular.secondDegree ψ _ ⟨fun x y => hs.eq (d (0,x)) (d (0,y))⟩
    (right_sep β d hs hn ho)

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem product_regular {A B : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (β : LinearMap.BilinForm F V)
    (a : LinearMap.BilinForm F A) (b : LinearMap.BilinForm F B)
    (ha : a.IsSymm ∧ a.SeparatingLeft) (hb : b.IsSymm ∧ b.SeparatingLeft)
    (e : V ≃ₗ[F] A × B) (he : ∀ x y, β x y = a (e x).1 (e y).1 + b (e x).2 (e y).2) :
    β.IsSymm ∧ β.SeparatingLeft := by
  constructor
  · exact ⟨fun x y => by rw [he, he y, ha.1.eq, hb.1.eq]⟩
  · intro x hx
    apply e.injective
    rw [map_zero]
    refine Prod.ext (ha.2 _ fun y => ?_) (hb.2 _ fun y => ?_)
    · simpa [he] using hx (e.symm (y,0))
    · simpa [he] using hx (e.symm (0,y))

end TraceDecomposition
open TraceDecomposition

set_option maxHeartbeats 800000 in
theorem traceWeilData : TraceWeilDataStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂ e he S U W _ _ _ _ _ _ _ _ _ z ι hu hw hι Δw Δspl hΔ hwh
  let := moduleTopology F.Carrier S
  let := moduleTopology F.Carrier (U × W)
  obtain ⟨hs, hn⟩ := regular hC
  obtain ⟨hs', hn'⟩ := product_regular β' β₁ β₂ (regular h₁) (regular h₂) e he
  let b := Triangular.toralPart β' z
  have hb : b.SeparatingLeft := (triangularWeil ψ β' z hs' hn' hu hw).2.1
  have heq : β.comp ι ι = b := by ext x y; exact hι x y
  obtain ⟨d, hd, ho⟩ := complement β hs ι (heq.symm ▸ hb)
  let R := β.orthogonal (LinearMap.range ι)
  let := moduleTopology F.Carrier R
  have hleft (s t : S) : β (d (s,0)) (d (t,0)) = b s t := by
    rw [hd, hd]; exact hι s t
  have horth (s : S) (x : R) : β (d (s,0)) (d (0,x)) = 0 := by rw [hd, ho]
  have horth' (s : S) (x : U × W) : β' (z (s,0)) (z (0,x)) = 0 := by
    obtain ⟨u,w⟩ := x
    have hp : ((0 : S),u,w) = (0,u,0) + (0,0,w) := by simp
    rw [hs'.eq, hp, map_add, map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hu u s 0) (hw w s 0)).trans (add_zero _)
  have ht : (eps C ψ : ℂ) = tateProduct T ψ μ C := ((classicalTate T ψ μ).1 C).symm
  have ht' : (↑(eps C₁ ψ * eps C₂ ψ) : ℂ) = tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂ := by
    rw [Units.val_mul, (classicalTate T ψ μ).1, (classicalTate T ψ μ).1]; rfl
  let D : WeilData ψ β β' := {
    S := S, R := R, R' := U × W
    qS := halfQ b, q := halfQ (right β d), q' := halfQ (right β' z)
    Q := halfQ (right β d), Q' := halfQ (right β' z)
    e := linearEquivToContinuousAddEquiv d.symm
    e' := linearEquivToContinuousAddEquiv z.symm
    common := 1, extra := 1
    εT := eps C, εT' := fun χ => eps C₁ χ * eps C₂ χ, εS := fun χ => eps C₁ χ * eps C₂ χ
    Δw := Δw, Δs := Δspl, Δopp := Δspl
    nonsingular := by
      rw [polar_halfQ b ⟨fun x y => hs'.eq (z (x,0)) (z (y,0))⟩]
      exact hb
    decomp := split_half β b d hs hleft horth
    decomp' := split_half β' b z hs' (fun _ _ => rfl) horth'
    rescale := by rw [mul_one]; exact .same (right_degree ψ β d hs hn horth)
    rescale' := .same (right_degree ψ β' z hs' hn' horth')
    related := hΔ
    whittaker := by rw [ht, ht']; exact hwh
    opposite := by simp }
  have hp : OppositeIsotropic D.Q' := by
    refine .mk (LinearEquiv.refl F.Carrier (U × W)) (fun u => ?_) (fun w => ?_)
    · change halfQ (right β' z) (u,0) = 0
      rw [halfQ_apply]
      exact (congrArg (· / 2) (hu u 0 u)).trans (zero_div _)
    · change halfQ (right β' z) (0,w) = 0
      rw [halfQ_apply]
      exact (congrArg (· / 2) (hw w 0 w)).trans (zero_div _)
  have hk := (minimalKottwitz T ψ μ β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂
    (linearEquivToContinuousAddEquiv e) (fun x => he x x) D ht ht' rfl).2.2 rfl hp
  refine ⟨D, hk, rfl, rfl, rfl, ht, ht', rfl, rfl, rfl, hp, fun t => ?_⟩
  change (d.symm (ι t)).1 = (z.symm (z (t,0,0))).1 ∧
    (d.symm (ι t)).2 = 0 ∧ (z.symm (z (t,0,0))).2 = 0
  rw [← hd, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact ⟨rfl,rfl,rfl⟩

end Langlands.Endoscopy.Tempered

import Langlands.Stabilization.Descent.DescentAnnihilator
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Proof of finite index and the opposite annihilator -/

namespace Langlands.Stabilization.Descent

open scoped RestrictedProduct

universe u v

variable {Q : Type u} [CommGroup Q] (H : Subgroup Q)

private theorem open_from_levels {V : Type v} [DecidableEq V] {T : V → Type u}
    [∀ i, CommGroup (T i)] [∀ i, TopologicalSpace (T i)] [∀ i, IsTopologicalGroup (T i)]
    (O K : ∀ i, Subgroup (T i)) (S : Finset V) (τ : (Πʳ i, [T i, O i]) →* Q)
    (hO : ∀ i, IsOpen (O i : Set (T i))) (hK : ∀ i ∈ S, IsOpen (K i : Set (T i)))
    (hS : ∀ i ∈ S, ∀ t ∈ K i, τ (RestrictedProduct.mulSingle O i t) ∈ H)
    (hout : ∀ x : Πʳ i, [T i, O i], (∀ i ∈ S, x i = 1) → (∀ i ∉ S, x i ∈ O i) → τ x ∈ H) :
    IsOpen (H.comap τ : Set (Πʳ i, [T i, O i])) := by
  let _ : Fact (∀ i, IsOpen (O i : Set (T i))) := ⟨hO⟩
  let U := {x : Πʳ i, [T i, O i] | ∀ i ∈ S, x i ∈ K i}
  let U' := {x : Πʳ i, [T i, O i] | ∀ i ∉ S, x i ∈ O i}
  have ho : IsOpen U := by
    have he : U = ⋂ i ∈ S, {x : Πʳ i, [T i, O i] | x i ∈ K i} := by
      ext x
      simp [U]
    rw [he]
    exact isOpen_biInter_finset fun i hi => (hK i hi).preimage (RestrictedProduct.continuous_eval i)
  have ho' : IsOpen U' := RestrictedProduct.isOpen_forall_imp_mem hO (p := fun i => i ∉ S)
  have h1 : (1 : Πʳ i, [T i, O i]) ∈ U ∩ U' :=
    ⟨fun i _ => (K i).one_mem, fun i _ => (O i).one_mem⟩
  apply (H.comap τ).isOpen_of_mem_nhds
  refine Filter.mem_of_superset ((ho.inter ho').mem_nhds h1) ?_
  rintro x ⟨hx, hx'⟩
  -- Split off the exceptional coordinates so that the remainder belongs to the integral product.
  let y := ∏ j ∈ S, RestrictedProduct.mulSingle O j (x j)
  have hy : τ y ∈ H := by
    unfold y
    rw [map_prod]
    exact H.prod_mem fun i hi => hS i hi _ (hx i hi)
  have hval (i) : y i = ∏ j ∈ S, Pi.mulSingle j (x j) i :=
    map_prod (RestrictedProduct.evalMonoidHom T (B := O) i) _ S
  have hrest : τ (x / y) ∈ H := by
    apply hout
    · intro i hi
      change x i / y i = 1
      rw [hval, Finset.prod_eq_single_of_mem i hi, Pi.mulSingle_eq_same, div_self']
      exact fun j _ hj => Pi.mulSingle_eq_of_ne hj.symm _
    · intro i hi
      change x i / y i ∈ O i
      rw [hval, Finset.prod_eq_one, div_one]
      · exact hx' i hi
      · exact fun j hj => Pi.mulSingle_eq_of_ne (show i ≠ j from fun he => hi (he.symm ▸ hj)) _
  rw [map_div, div_eq_mul_inv, H.mul_mem_cancel_right (H.inv_mem hy)] at hrest
  exact hrest

variable [TopologicalSpace Q]

private theorem finite_of_compact_representatives [DiscreteTopology (Q ⧸ H)]
    (C : Set Q) (hC : IsCompact C) (hrep : ∀ x : Q, ∃ y ∈ C, x / y ∈ H) : Finite (Q ⧸ H) := by
  have he : QuotientGroup.mk (s := H) '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨y, hy, hxy⟩ := hrep x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr hxy).symm⟩
  have hc := (hC.image (QuotientGroup.continuous_mk (N := H))).finite_of_discrete
  rwa [he, Set.finite_univ_iff] at hc

private theorem quotient_characters [DiscreteTopology (Q ⧸ H)] {P : Type u} [CommGroup P]
    (dual : P ≃* (Q →ₜ* ℂˣ)) (P₀ : Subgroup P) (hann : ∀ z, z ∈ P₀ ↔ H ≤ (dual z).toMonoidHom.ker) :
    ∃! e : P₀ ≃* ((Q ⧸ H) →* ℂˣ), ∀ z (x : Q), e z ↑x = dual z.val x := by
  let f : P₀ →* ((Q ⧸ H) →* ℂˣ) := {
    toFun z := QuotientGroup.lift H (dual z.val).toMonoidHom ((hann z).mp z.property)
    map_one' := by
      refine QuotientGroup.monoidHom_ext H (MonoidHom.ext fun x => ?_)
      change dual 1 x = 1
      rw [map_one]
      rfl
    map_mul' := by
      intro z t
      refine QuotientGroup.monoidHom_ext H (MonoidHom.ext fun x => ?_)
      change dual (z.val * t.val) x = dual z.val x * dual t.val x
      rw [map_mul]
      rfl }
  have hi : Function.Injective f := by
    intro z t he
    apply Subtype.ext
    apply dual.injective
    exact ContinuousMonoidHom.ext fun x => DFunLike.congr_fun he (QuotientGroup.mk x)
  have hs : Function.Surjective f := by
    intro χ
    let ψ : Q →ₜ* ℂˣ := {
      toMonoidHom := χ.comp (QuotientGroup.mk' H)
      continuous_toFun := (continuous_of_discreteTopology (f := χ)).comp QuotientGroup.continuous_mk }
    obtain ⟨z, hz⟩ := dual.surjective ψ
    have h : z ∈ P₀ := by
      rw [hann, hz]
      intro x hx
      change χ ↑x = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
    exact ⟨⟨z, h⟩, QuotientGroup.monoidHom_ext H (MonoidHom.ext fun x => DFunLike.congr_fun hz x)⟩
  refine ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, fun _ _ => rfl, ?_⟩
  intro e he
  exact MulEquiv.ext fun z => QuotientGroup.monoidHom_ext H (MonoidHom.ext (he z))

/-- Finite index and the opposite annihilator in MW VII.6.6. -/
theorem descentAnnihilator : DescentAnnihilatorStatement.{u,v} := by
  intro Q _ _ _ H V _ T _ _ _ O K S τ hO hK hτ hS hout hcompact
  have ho := hτ H (open_from_levels H O K S τ hO hK hS hout)
  let _ := QuotientGroup.discreteTopology ho
  obtain ⟨C, hC, hrep⟩ := hcompact
  let _ := finite_of_compact_representatives H C hC hrep
  refine ⟨ho, H.isClosed_of_isOpen ho, Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  intro P _ dual P₀ hann
  have hp := quotient_characters H dual P₀ hann
  refine ⟨hp, ?_⟩
  obtain ⟨e, he, _⟩ := hp
  constructor
  · rw [H.index_eq_card]
    exact (Nat.card_congr e.toEquiv).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ)
  intro x
  refine ⟨fun hx z hz => (hann z).mp hz hx, ?_⟩
  intro hall
  by_contra hn
  have hne : (x : Q ⧸ H) ≠ 1 := mt (QuotientGroup.eq_one_iff x).mp hn
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hne
  obtain ⟨z, rfl⟩ := e.surjective χ
  exact hχ ((he z x).trans (hall z z.property))

end Langlands.Stabilization.Descent

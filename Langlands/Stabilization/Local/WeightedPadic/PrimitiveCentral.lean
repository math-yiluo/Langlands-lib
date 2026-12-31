import Langlands.Stabilization.Local.WeightedPadic.PrimitiveOrbit
import Mathlib.Algebra.Polynomial.Roots

/-! # Central character values from finitely many transport equations -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CommGroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation

universe u v
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "𝕊" => Spec (CommRingCat.of F)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {M : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))} {J : Type*}

private theorem sum_fixed [Fintype J] (a : T.toGrp ⟶ M) (f : J → cocharacterLattice T)
    (β : M ≅ M) (e : Equiv.Perm J)
    (h : ∀ i, groupHom (f i) ≫ a ≫ β.hom = groupHom (f (e i)) ≫ a) :
    groupHom (∑ i, f i) ≫ a ≫ β.hom = groupHom (∑ i, f i) ≫ a := by
  suffices ∀ s : Finset J, groupHom (∑ i ∈ s, f i) ≫ a ≫ β.hom =
      groupHom (∑ i ∈ s, f (e i)) ≫ a by
    rw [this Finset.univ, Equiv.sum_comp e f]
  intro s
  apply GroupScheme.hom_ext_points
  intro U x
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_zero, MonObj.one_comp]
  | @insert i s hi ih =>
    have hh := congrArg (fun g : 𝕋 ⟶ M => x ≫ g.hom.hom) (h i)
    simp only [Finset.sum_insert hi, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_add, MonObj.mul_comp] at hh ih ⊢
    rw [ih, hh]

private theorem sum_eval {D : Type*} [CommMonoid D] (a : T.toGrp ⟶ M)
    (f : J → cocharacterLattice T) (s : Finset J) (x : rationalPoints 𝕋)
    (ψ : rationalPoints M →* D) :
    ψ (rationalPoints.map (groupHom (∑ i ∈ s, f i) ≫ a) x) =
      ∏ i ∈ s, ψ (rationalPoints.map (groupHom (f i) ≫ a) x) := by
  change (ψ.comp (rationalPoints.map a)) (x ≫ (groupHom (∑ i ∈ s, f i)).hom.hom) = _
  rw [comp_groupHom_sum, map_prod]
  rfl

private theorem sum_mem (a : T.toGrp ⟶ M) (f : J → cocharacterLattice T)
    (x : rationalPoints 𝕋) (U : Subgroup (rationalPoints M))
    (h : ∀ i, rationalPoints.map (groupHom (f i) ≫ a) x ∈ U) (s : Finset J) :
    rationalPoints.map (groupHom (∑ i ∈ s, f i) ≫ a) x ∈ U := by
  change x ≫ (groupHom (∑ i ∈ s, f i) ≫ a).hom.hom ∈ U
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_zero, MonObj.one_comp, U.one_mem]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_add, MonObj.mul_comp] at ih ⊢
    exact U.mul_mem (h i) ih

/-- On central cocharacters fixed by the chosen automorphisms, evaluation
at `x` has trivial intersection with the subgroup `U`. -/
def FixedKernel (U : Subgroup (rationalPoints M)) (x : rationalPoints 𝕋)
    (B : Set (M ≅ M)) : Prop :=
  ∀ ν : 𝕋 ⟶ M, IsCentral ν → (∀ β ∈ B, ν ≫ β.hom = ν) →
    rationalPoints.map ν x ∈ U → rationalPoints.map ν x = 1

private theorem fixed_power (hM : IsConnectedReductive M) {U : Subgroup (rationalPoints M)}
    {x : rationalPoints 𝕋} {B : Set (M ≅ M)} (h : FixedKernel U x B)
    [Fintype J] (v : J → (𝕋 ⟶ M)) (hv : Function.Injective v) (hc : ∀ i, IsCentral (v i))
    (hs : ∀ β ∈ B, ∀ i, ∃ j, v i ≫ β.hom = v j)
    (hU : ∀ i, rationalPoints.map (v i) x ∈ U)
    (ψ : rationalPoints M →* ℂˣ) (z : ℂˣ) (hz : ∀ i, ψ (rationalPoints.map (v i) x) = z) :
    z ^ Fintype.card J = 1 := by
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F M hM).1
  have := hM.isAffineHom
  have lift (i : J) : ∃ c : cocharacterLattice T, groupHom c ≫ a = v i := by
    obtain ⟨g, hg⟩ := ha.exists_factor isSplitTorus_gm (hc i)
    exact ⟨Additive.ofMul g, hg⟩
  choose f hf using lift
  have fix (β : M ≅ M) (hβ : β ∈ B) :
      (groupHom (∑ i, f i) ≫ a) ≫ β.hom = groupHom (∑ i, f i) ≫ a := by
    choose p hp using hs β hβ
    have hi : Function.Injective p := by
      intro i j hij
      apply hv
      rw [← cancel_mono β.hom, hp, hp, hij]
    let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
    rw [Category.assoc]
    apply sum_fixed a f β e
    intro i
    rw [← Category.assoc, hf, hf]
    exact hp i
  have hu := sum_mem a f x U (by intro i; rw [hf]; exact hU i) Finset.univ
  have he := h _ (ha.1.2.comp _) fix hu
  have H := sum_eval a f Finset.univ x ψ
  simpa only [he, map_one, hf, hz, Finset.prod_const, Finset.card_univ] using H.symm

/-- Fibres of a positive power on complex units are finite. -/
theorem finite_power_fiber {n : ℕ} (hn : 0 < n) (a : ℂˣ) :
    {z : ℂˣ | z ^ n = a}.Finite := by
  apply Set.Finite.of_finite_image (f := fun z : ℂˣ => (z : ℂ)) _ Units.val_injective.injOn
  apply (Polynomial.nthRootsFinset n (a : ℂ)).finite_toSet.subset
  rintro _ ⟨z, hz, rfl⟩
  exact (Polynomial.mem_nthRootsFinset hn _).mpr (by
    simpa using congrArg Units.val (show z ^ n = a from hz))

private theorem finite_of_tests {I : Type*} {L : Type*} [Finite L] (d : I → L)
    (z : I → ℂˣ) (n : ℕ)
    (h : ∀ i j, d i = d j → ∃ k ∈ Set.Ioc 0 n, (z i / z j) ^ k = 1) :
    (Set.range z).Finite := by
  have aux (l : Set.range d) : (z '' {i | d i = l.val}).Finite := by
    obtain ⟨j, hj⟩ := l.property
    apply ((Set.finite_Ioc 0 n).biUnion (fun k hk =>
      finite_power_fiber hk.1 (z j ^ k))).subset
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨k, hk, hpow⟩ := h i j ((show d i = l.val from hi).trans hj.symm)
    rw [div_pow, div_eq_one] at hpow
    exact Set.mem_iUnion₂.mpr ⟨k, hk, hpow⟩
  apply (Set.finite_iUnion aux).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨d i, i, rfl⟩, i, rfl, rfl⟩

/-- With finite ordinary and twisted alternatives for the central action,
triviality on the fixed kernel forces finitely many values at a cocharacter. -/
theorem finite_central_values (A : MW.ParabolicPair G) {θ : G ≅ G}
    (hθ : FiniteGeometricOuterOrder θ) {I : Type v} (ξ : I → (rationalPoints A.M →* ℂˣ))
    (c ω : rationalPoints A.M → ℂˣ) (U : Subgroup (rationalPoints A.M))
    (x : rationalPoints 𝕋) (B : I → Set (A.M ≅ A.M))
    (ht : ∀ i β, β ∈ B i → Transport A θ β)
    (hu : ∀ i β, β ∈ B i → ∀ m ∈ U, rationalPoints.map β.hom m ∈ U)
    (hc : ∀ i β, β ∈ B i → ∀ m ∈ Subgroup.center (rationalPoints A.M),
      let y := rationalPoints.map β.hom m
      c y * ξ i y = c m * ξ i m ∨ c y * ξ i y = ω m * (c m * ξ i m))
    (hf : ∀ i, FixedKernel U x (B i)) {χ : 𝕋 ⟶ A.M} (hχ : IsCentral χ)
    (hx : rationalPoints.map χ x ∈ U) :
    (Set.range (fun i => ξ i (rationalPoints.map χ x))).Finite := by
  obtain ⟨S, hS, hin, hcentral, hstable⟩ := finiteTransport A hθ hχ
  let := hS.fintype
  let m (p : S) := rationalPoints.map p.val x
  let d (i : I) (p q : S) (b : Bool) : Prop :=
    c (m q) * ξ i (m q) = (if b then ω (m p) else 1) * (c (m p) * ξ i (m p))
  apply finite_of_tests d _ (Fintype.card S)
  intro i j hij
  let ψ := ξ i / ξ j
  let z := ψ (rationalPoints.map χ x)
  let V := {p : S | m p ∈ U ∧ ψ (m p) = z}
  have : Nonempty V := ⟨⟨⟨χ, hin⟩, hx, rfl⟩⟩
  have hs (β : A.M ≅ A.M) (hβ : β ∈ B i) (p : V) :
      ∃ q : V, p.val.val ≫ β.hom = q.val.val := by
    let q : S := ⟨p.val.val ≫ β.hom, hstable β (ht i β hβ) _ p.val.property⟩
    have hq : m q = rationalPoints.map β.hom (m p.val) := rfl
    have he : ∃ b, d i p.val q b := by
      rcases hc i β hβ (m p.val) ((hcentral _ p.val.property).map_mem_center x) with h | h
      · exact ⟨false, by simpa only [d, hq, Bool.false_eq_true, ite_false, one_mul] using h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := he
    have hb' : d j p.val q b := hij ▸ hb
    have heq : ψ (m q) = ψ (m p.val) := by
      have eq := congrArg₂ (· / ·) hb hb'
      simp only [mul_div_mul_left_eq_div] at eq
      exact eq
    exact ⟨⟨q, hq.symm ▸ hu i β hβ _ p.property.1, heq.trans p.property.2⟩, rfl⟩
  refine ⟨Fintype.card V, ⟨Fintype.card_pos,
    Fintype.card_le_of_injective (fun p : V => p.val) Subtype.val_injective⟩, ?_⟩
  exact fixed_power A.levi.isConnectedReductive (hf i) (fun p : V => p.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) (fun p => hcentral _ p.val.property)
    hs (fun p => p.property.1) ψ z (fun p => p.property.2)

#check FixedKernel

end Langlands.Stabilization.Local.WeightedPadic.Generation

import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Langlands.Cohomology.Tate.CupTransfer
import Langlands.Cohomology.Tate.OrdinaryTateComparison

/-! # The finite tensor calculation for torus isocrystals -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.KottwitzFinite

open CategoryTheory Tate groupCohomology Representation LocalDuality
open scoped MonoidalCategory TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] [Fintype G]
  (A D : Rep.{u} IntegralScalar.{u} G) (a : cocycles₂ A)

/-- The defect of the usual tensor cochain, without assuming norm zero. -/
theorem differential (x : D) (g h : G) :
    (A ⊗ D).ρ g (normZeroCochain A D a x h) - normZeroCochain A D a x (g * h) +
      normZeroCochain A D a x g = a (g,h) ⊗ₜ[IntegralScalar.{u}] D.ρ.norm x := by
  have hmul (k : G) (f : G → A ⊗[IntegralScalar.{u}] D) :
      (∑ t : G, f (k * t)) = ∑ t : G, f t := Equiv.sum_comp (Equiv.mulLeft k) f
  have he (t : G) : A.ρ g (a (h, t)) - a (g * h, t) + a (g, h * t) = a (g, h) :=
    sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property g h t)
  unfold normZeroCochain
  rw [map_sum, ← hmul h (fun t => a (g, t) ⊗ₜ[IntegralScalar.{u}] D.ρ (g * t) x),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hn : D.ρ.norm x = ∑ t : G, D.ρ ((g * h) * t) x := by
    simp only [Representation.norm, LinearMap.sum_apply]
    exact (Equiv.sum_comp (Equiv.mulLeft (g * h)) (fun t => D.ρ t x)).symm
  rw [hn, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hh : (A ⊗ D).ρ g (a (h, t) ⊗ₜ[IntegralScalar.{u}] D.ρ (h * t) x) =
      A.ρ g (a (h, t)) ⊗ₜ[IntegralScalar.{u}] D.ρ (g * (h * t)) x := by
    rw [Rep.ρ_mul (A := D) g (h * t), LinearMap.comp_apply]
    exact TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _
  rw [hh, mul_assoc, ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul, he]

theorem cochain_sub (x y : D) (g : G) :
    normZeroCochain A D a (x - y) g = normZeroCochain A D a x g - normZeroCochain A D a y g := by
  simp only [normZeroCochain, map_sub, TensorProduct.tmul_sub, Finset.sum_sub_distrib]

variable [Module.Free IntegralScalar.{u} D] (ha : IsTateClass A (H2π A a))

include ha in
/-- If the pushforward of the fundamental class along an invariant vector is a
boundary, that vector is a norm. -/
theorem norm_of_boundary (m : D.ρ.invariants) (b : G → A ⊗[IntegralScalar.{u}] D)
    (hb : ∀ g h, (A ⊗ D).ρ g (b h) - b (g * h) + b g = a (g,h) ⊗ₜ[IntegralScalar.{u}] m.val) :
    ∃ x : D, D.ρ.norm x = m.val := by
  let f := tensorInvariantRight A D m
  have hv : groupCohomology.map (MonoidHom.id G) f 2 (H2π A a) = 0 := by
    rw [H2π_comp_map_apply, H2π_eq_zero_iff]
    exact ⟨b, funext fun ⟨g,h⟩ => hb g h⟩
  have ht : (tateCohomologyFunctor 2).map f (ordinaryToTate A 2 (H2π A a)) = 0 := by
    have hl := ConcreteCategory.congr_hom (ordinaryToTate_naturality f 2) (H2π A a)
    change ordinaryToTate _ 2 (groupCohomology.map (MonoidHom.id G) f 2 (H2π A a)) = _ at hl
    rw [hv, map_zero] at hl
    exact hl.symm
  have hz : zeroClass D m = 0 := by
    apply (freeTensorCup G A D _ ha 0).1
    rw [map_zero, tensorH2Cup, tensorCup_invariantRight]
    exact (congrArg (fun z => (tateDegreeIso (A ⊗ D) (show (2 : ℤ) = 2 + 0 by decide)).hom z)
      ht).trans (map_zero _)
  obtain ⟨x, hx⟩ := (zeroClass_eq_zero_iff m).mp hz
  exact ⟨x, congrArg Subtype.val hx⟩

variable [Module.Finite IntegralScalar.{u} D]

include ha in
/-- Every section cochain of invariant parameter `m` is a standard tensor cochain
of a lift, up to a principal cocycle. -/
theorem section_surj (m : D.ρ.invariants) (b : G → A ⊗[IntegralScalar.{u}] D)
    (hb : ∀ g h, (A ⊗ D).ρ g (b h) - b (g * h) + b g = a (g,h) ⊗ₜ[IntegralScalar.{u}] m.val) :
    ∃ (y : D) (v : A ⊗[IntegralScalar.{u}] D), D.ρ.norm y = m.val ∧
      ∀ g, b g - normZeroCochain A D a y g = (A ⊗ D).ρ g v - v := by
  obtain ⟨x,hx⟩ := norm_of_boundary A D a ha m b hb
  let c : cocycles₁ (A ⊗ D) := ⟨fun g => normZeroCochain A D a x g - b g, by
    apply (mem_cocycles₁_def _).mpr
    intro g h
    rw [map_sub]
    have he := differential A D a x g h
    rw [hx, ← hb] at he
    refine Eq.trans ?_ (sub_eq_zero.mpr he)
    abel⟩
  obtain ⟨_, e, he, _⟩ := finiteTensor freeTensorCup normZeroCocycle G A D _ ha
  let ξ := e.symm (H1π _ c)
  obtain ⟨w,hw⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨hn, z, hz, hπ⟩ := he a rfl ξ w hw
  have heq : H1π _ z = H1π _ c := hπ.trans (e.apply_symm_apply _)
  obtain ⟨v,hv⟩ := (H1π_eq_iff _ _).mp heq
  refine ⟨x - w, v, ?_, fun g => ?_⟩
  · have hn' : D.ρ.norm w = 0 := by simpa only [Representation.norm, LinearMap.sum_apply] using hn
    rw [map_sub, hn', sub_zero, hx]
  · have hv' : (A ⊗ D : Rep.{u} IntegralScalar.{u} G).ρ g v - v = z.val g - (normZeroCochain A D a x g - b g) := congrFun hv g
    rw [hv', hz, cochain_sub]
    abel

include ha in
/-- A standard cochain has zero norm parameter and is principal precisely on
    the augmentation submodule. -/
theorem principal_iff (x : D) :
    (D.ρ.norm x = 0 ∧ ∃ v : A ⊗[IntegralScalar.{u}] D,
      ∀ g, (A ⊗ D).ρ g v - v = normZeroCochain A D a x g) ↔
      Coinvariants.mk (integralAction D) x = 0 := by
  obtain ⟨_, e, he, _⟩ := finiteTensor freeTensorCup normZeroCocycle G A D _ ha
  constructor
  · rintro ⟨hn, v, hv⟩
    have htor : Coinvariants.mk (integralAction D) x ∈ Submodule.torsion ℤ _ := by
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨⟨(Fintype.card G : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
      change (Fintype.card G : ℤ) • Coinvariants.mk (integralAction D) x = 0
      have h := congrArg (Coinvariants.mk (integralAction D)) hn
      have he' (g : G) : Coinvariants.mk (integralAction D) (D.ρ g x) =
          Coinvariants.mk (integralAction D) x := Coinvariants.mk_self_apply _ g x
      simpa only [Representation.norm, LinearMap.sum_apply, map_sum, he', Finset.sum_const,
        Finset.card_univ, map_zero, natCast_zsmul] using h
    let ξ : TorsionCoinvariants (integralAction D) := ⟨_, htor⟩
    obtain ⟨_, z, hz, hπ⟩ := he a rfl ξ x rfl
    have hξ : ξ = 0 := by
      apply e.injective
      rw [map_zero, ← hπ, H1π_eq_zero_iff]
      exact ⟨v, (funext hv).trans hz.symm⟩
    exact congrArg Subtype.val hξ
  · intro hx
    obtain ⟨hn, z, hz, hπ⟩ := he a rfl 0 x hx
    rw [map_zero, H1π_eq_zero_iff] at hπ
    obtain ⟨v,hv⟩ := hπ
    refine ⟨?_, v, fun g => (congrFun hv g).trans (congrFun hz g)⟩
    simpa only [Representation.norm, LinearMap.sum_apply] using hn

end Langlands.Endoscopy.Rigid.KottwitzFinite

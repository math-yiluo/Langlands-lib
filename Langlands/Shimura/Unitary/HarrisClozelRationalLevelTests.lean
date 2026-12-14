import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification

noncomputable section

set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Induction

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal

variable {G : Type*} [Group G] [TopologicalSpace G] {J : Subgroup G} {f : G → ℂ}

/-- Rational-valued compactly supported tests bi-invariant under a specified level. -/
structure IsRationalLevelTest (J : Subgroup G) (f : G → ℂ) : Prop where
  compact : HasCompactSupport f
  rational : ∀ x, ∃ a : ℚ, (a : ℂ) = f x
  left : ∀ k ∈ J, ∀ x, f (k * x) = f x
  right : ∀ k ∈ J, ∀ x, f (x * k) = f x

theorem IsRationalLevelTest.comap {H : Type*} [Group H] [TopologicalSpace H]
    {K : Subgroup H} (hf : IsRationalLevelTest J f) (e : H ≃ₜ* G)
    (he : ∀ k ∈ K, e k ∈ J) : IsRationalLevelTest K (f ∘ e) where
  compact := hf.compact.comp_homeomorph e.toHomeomorph
  rational x := hf.rational (e x)
  left k hk x := by simp only [Function.comp_apply, map_mul, hf.left _ (he k hk)]
  right k hk x := by simp only [Function.comp_apply, map_mul, hf.right _ (he k hk)]

/-- The levels on a product may be restricted to any subgroup projecting into the
specified levels. -/
theorem IsRationalLevelTest.prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {K : ∀ i, Subgroup (X i)} {φ : ∀ i, X i → ℂ}
    (hφ : ∀ i, IsRationalLevelTest (K i) (φ i)) (L : Subgroup (∀ i, X i))
    (hL : ∀ k ∈ L, ∀ i, k i ∈ K i) :
    IsRationalLevelTest L (fun x => ∏ i, φ i (x i)) where
  compact := by
    refine HasCompactSupport.intro (K := Set.univ.pi fun i => tsupport (φ i))
      (isCompact_univ_pi fun i => (hφ i).compact) fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
  rational x := by
    choose a ha using fun i => (hφ i).rational (x i)
    exact ⟨∏ i, a i, by simp only [Rat.cast_prod, ha]⟩
  left k hk x := Finset.prod_congr rfl fun i _ => (hφ i).left _ (hL k hk i) _
  right k hk x := Finset.prod_congr rfl fun i _ => (hφ i).right _ (hL k hk i) _

variable [IsTopologicalGroup G]

/-- A compactly supported rational test descends to a finitely supported fixed vector
on the discrete quotient by an open level. -/
theorem IsRationalLevelTest.exists_hecke (hf : IsRationalLevelTest J f)
    (ho : IsOpen (J : Set G)) :
    ∃ φ : LevelHecke.LevelHeckeAlgebra ℚ J, complexHeckeFunction φ = f := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology ho
  choose a ha using fun q : G ⧸ J => hf.rational q.out
  have hmk (x : G) : (a (x : G ⧸ J) : ℂ) = f x := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J x
    rw [ha, hk, hf.right _ k.2]
  have hs : (Function.support a).Finite := by
    refine (hf.compact.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.subset ?_
    intro q hq
    refine ⟨q.out, subset_tsupport f ?_, QuotientGroup.out_eq' q⟩
    change f q.out ≠ 0
    rw [← ha]
    exact_mod_cast (show a q ≠ 0 from hq)
  let b := Finsupp.ofSupportFinite a hs
  have hb : ∀ k : J, permutation ℚ G (G ⧸ J) ℚ k.val b = b := by
    intro k
    ext z
    rw [permutation_apply]
    induction z using QuotientGroup.induction_on with
    | H g =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
      apply (Rat.cast_injective (α := ℂ))
      change (a ((k.val⁻¹ * g : G) : G ⧸ J) : ℂ) = (a (g : G ⧸ J) : ℂ)
      rw [hmk, hmk, hf.left _ (inv_mem k.2)]
  exact ⟨(⟨b, hb⟩ : LevelHecke.HeckeSpace ℚ J J), funext hmk⟩

theorem IsRationalLevelTest.locallyConstant (hf : IsRationalLevelTest J f)
    (ho : IsOpen (J : Set G)) : IsLocallyConstant f := by
  obtain ⟨φ, rfl⟩ := hf.exists_hecke ho
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology ho
  exact (IsLocallyConstant.of_discrete fun q : G ⧸ J => (φ.1 q : ℂ)).comp_continuous
    QuotientGroup.continuous_mk

/-- Complex evaluation of a rational Hecke element at compact level. -/
theorem isRationalLevelTest_hecke [T2Space G] (hc : IsCompact (J : Set G))
    (φ : LevelHecke.LevelHeckeAlgebra ℚ J) : IsRationalLevelTest J (complexHeckeFunction φ) where
  rational x := ⟨φ.1 (x : G ⧸ J), rfl⟩
  left _ hk x := complexHeckeFunction_mul_left φ hk x
  right _ hk x := complexHeckeFunction_mul_right φ x hk
  compact := by
    classical
    refine hasCompactSupport_of_finite_translates hc (φ.1.support.image Quotient.out)
      (complexHeckeFunction φ) fun g hg => ?_
    let q : G ⧸ J := QuotientGroup.mk g
    have hq : q ∈ φ.1.support := Finsupp.mem_support_iff.mpr fun h => hg (by
      change (φ.1 q : ℂ) = 0
      rw [h, Rat.cast_zero])
    exact ⟨q.out, Finset.mem_image_of_mem _ hq, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩

end Langlands.Shimura.HarrisClozel

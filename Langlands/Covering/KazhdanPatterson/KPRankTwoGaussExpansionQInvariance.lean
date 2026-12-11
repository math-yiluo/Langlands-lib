import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionSetting
import Langlands.Covering.KazhdanPatterson.KPPlaceSetLocalCharacters
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus

/-! # Invariance of the terms of the rank-two Whittaker expression under the rational torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Products

variable {α β : Type*}

/-- A finite product over a sum type splits. -/
theorem finprod_sum_type (f : α ⊕ β → ℂ) (hf : (mulSupport f).Finite) :
    ∏ᶠ x, f x = (∏ᶠ a, f (Sum.inl a)) * ∏ᶠ b, f (Sum.inr b) := by
  classical
  set s := hf.toFinset
  have h1 : mulSupport (fun a => f (Sum.inl a)) ⊆ (s.preimage Sum.inl
      (Sum.inl_injective.injOn)) := by
    intro a ha
    simpa [s] using ha
  have h2 : mulSupport (fun b => f (Sum.inr b)) ⊆ (s.preimage Sum.inr
      (Sum.inr_injective.injOn)) := by
    intro b hb
    simpa [s] using hb
  have h3 : mulSupport f ⊆ ((s.preimage Sum.inl Sum.inl_injective.injOn).disjSum
      (s.preimage Sum.inr Sum.inr_injective.injOn) : Finset (α ⊕ β)) := by
    intro x hx
    rcases x with a | b
    · simpa [s] using hx
    · simpa [s] using hx
  rw [finprod_eq_prod_of_mulSupport_subset _ h3, finprod_eq_prod_of_mulSupport_subset _ h1,
    finprod_eq_prod_of_mulSupport_subset _ h2, Finset.prod_disjSum]

/-- Scaling a multipliable family by a finitely supported family. -/
theorem tprod_mul_of_finite {ι : Type*} (l a : ι → ℂ) (hl : (mulSupport l).Finite)
    (ha : Multipliable a) :
    Multipliable (fun i => l i * a i) ∧ ∏' i, l i * a i = (∏ᶠ i, l i) * ∏' i, a i := by
  have hlm : Multipliable l := multipliable_of_hasFiniteMulSupport hl
  refine ⟨hlm.mul ha, ?_⟩
  rw [hlm.tprod_mul ha, tprod_eq_finprod hl]

end Products

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

section Kernel

/-- An element of the kernel of the cover map is central at every place. -/
theorem eq_inl_of_mem_ker {x : D.RestrictedLocalCovers} (hx : x ∈ D.coverMap.ker)
    (v : NumberFieldPlace K) : x v = inl _ (x v).left :=
  NormalizedTwoCocycle.Extension.ext rfl (((D.mem_ker_coverMap_iff x).mp hx).1 v)

theorem finite_mulSupport_left (x : D.RestrictedLocalCovers) :
    (mulSupport fun v => (x v).left).Finite := by
  refine (Filter.eventually_cofinite.mp x.2).subset fun v hv => ?_
  intro hL
  exact hv ((D.mem_liftedLevel_iff v _).mp hL).1

theorem finprod_left_of_mem_ker {x : D.RestrictedLocalCovers} (hx : x ∈ D.coverMap.ker) :
    ∏ᶠ v, (x v).left = 1 :=
  ((D.mem_ker_coverMap_iff x).mp hx).2

end Kernel

section Translate

variable {σ : RationalGL K 2 →* D.cocycle.Extension}
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
  (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))

/-- The central family relating `y (γ q)` and `y γ · y q`. -/
def transCentral (γ q : Fin 2 → Kˣ) : D.RestrictedLocalCovers := y (γ * q) * (y γ * y q)⁻¹

include hy in
theorem transCentral_mem_ker (γ q : Fin 2 → Kˣ) : transCentral D y γ q ∈ D.coverMap.ker := by
  rw [MonoidHom.mem_ker, transCentral, map_mul, map_inv, map_mul, hy, hy, hy, map_mul, map_mul,
    mul_inv_cancel]

include hy in
theorem commutator_mem_ker (γ q : Fin 2 → Kˣ) : ⁅y γ, y q⁆ ∈ D.coverMap.ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, hy, hy, ← map_commutatorElement,
    ← map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (Commute.all γ q),
    map_one, map_one]

include hy in
/-- At every place, `y (γ q) = ζ · y q · y γ` for a central `ζ`. -/
theorem y_mul_apply (γ q : Fin 2 → Kˣ) (v : NumberFieldPlace K) :
    y (γ * q) v = inl _ ((transCentral D y γ q v).left * ((⁅y γ, y q⁆ : D.RestrictedLocalCovers) v).left) *
      (y q v * y γ v) := by
  have h1 : y (γ * q) = transCentral D y γ q * (⁅y γ, y q⁆ * (y q * y γ)) := by
    rw [transCentral, commutatorElement_def]
    group
  rw [h1]
  change transCentral D y γ q v * ((⁅y γ, y q⁆ : D.RestrictedLocalCovers) v * (y q v * y γ v)) = _
  rw [map_mul, ← eq_inl_of_mem_ker D (transCentral_mem_ker D y hy γ q) v,
    ← eq_inl_of_mem_ker D (commutator_mem_ker D y hy γ q) v, mul_assoc]

end Translate

section Scale

variable [NeZero n] {S : Finset (FinitePlace K)} (P : SectionData D S)
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
  (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))

local notation "ν" => kpRankTwoWhittakerLocalWeight D S P.hB P.ωStar
local notation "T" => kpRankTwoWhittakerLocalTorus D S

omit [NeZero n] in
include hy in
/-- For `q` with `σ(diag q)` in the inducing torus, every component of `y q` lies in the local
inducing torus. -/
theorem y_mem_localTorus {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S)
    (v : NumberFieldPlace K) : y q v ∈ T v := by
  obtain ⟨x, hx, hxq⟩ := hq
  have hker : y q * x⁻¹ ∈ D.coverMap.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy, hxq, mul_inv_cancel]
  have h : y q v = (y q * x⁻¹) v * x v := by
    change y q v = y q v * (x v)⁻¹ * x v
    group
  rw [h, eq_inl_of_mem_ker D hker v]
  exact mul_mem (inl_mem_localTorus D S v _) (hx v)

/-- The factor by which a place transforms under right translation of the rational torus. -/
def scaleFactor (γ q : Fin 2 → Kˣ) (v : NumberFieldPlace K) : ℂ :=
  ((P.ε ((transCentral D y γ q v).left *
      ((⁅y γ, y q⁆ : D.RestrictedLocalCovers) v).left) : ℂˣ) : ℂ) * ν v (y q v)

include hy in
/-- At a finite place the section transforms by the scale factor. -/
theorem section_y_mul {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S) (γ : Fin 2 → Kˣ)
    (v : FinitePlace K) (X : (D.localCocycle (.inl v)).Extension) :
    P.F (.inl v) (y (γ * q) (.inl v) * X) =
      scaleFactor D P y γ q (.inl v) * P.F (.inl v) (y γ (.inl v) * X) := by
  rw [y_mul_apply D y hy γ q (.inl v), mul_assoc, mul_assoc,
    section_inl_mul D S P.hB P.ωStar P.ε P.F P.hε P.hFtorus v,
    P.hFtorus v _ _ (y_mem_localTorus D y hy hq (.inl v)), scaleFactor]
  ring

include hy in
/-- The local weight transforms by the scale factor. -/
theorem weight_y_mul {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S) (γ : Fin 2 → Kˣ)
    (v : NumberFieldPlace K) :
    ν v (y (γ * q) v) = scaleFactor D P y γ q v * ν v (y γ v) := by
  rw [y_mul_apply D y hy γ q v, ← mul_assoc,
    weight_mul_of_mem_left D S P.hB P.ωStar
      (mul_mem (inl_mem_localTorus D S v _) (y_mem_localTorus D y hy hq v)),
    weight_mul_of_mem_left D S P.hB P.ωStar (inl_mem_localTorus D S v _),
    weight_inl D S P.hB P.ωStar P.ε P.hε, scaleFactor]

omit [NeZero n] in
theorem localTorus_le_preimage' (v : NumberFieldPlace K) : T v ≤ kpLocalTorusPreimage D v := by
  rintro x ⟨t, -, hx⟩
  exact ⟨t, hx⟩

include hy in
/-- **The scale factors multiply to one.** This combines the triviality of the product of the
central coefficients of the kernel of the cover map with the product formula for the local
inducing characters and the triviality of `ω_* δ_B^{1/2}` on the rational torus. -/
theorem finprod_scaleFactor [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (hω : letI := D.adelicTopology; Continuous P.ωStar)
    (hω' : ∀ (t : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus D S),
      (h : D.cocycle.Extension) = σ (diagonalMatrixUnits K t) → P.ωStar h = 1)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    {q : Fin 2 → Kˣ} (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S)
    (γ : Fin 2 → Kˣ) :
    (mulSupport (scaleFactor D P y γ q)).Finite ∧ ∏ᶠ v, scaleFactor D P y γ q v = 1 := by
  classical
  set z := fun v => (transCentral D y γ q v).left
  set k := fun v => ((⁅y γ, y q⁆ : D.RestrictedLocalCovers) v).left
  set f₁ : NumberFieldPlace K → ℂ := fun v => ((P.ε (z v * k v) : ℂˣ) : ℂ)
  have hmem := y_mem_localTorus D y hy hq
  set f₂ : NumberFieldPlace K → ℂ := fun v =>
    (kpLocalSphericalCharacter D T P.hB P.ωStar v ⟨y q v, hmem v⟩ : ℂ)
  have hsplit : scaleFactor D P y γ q = fun v => f₁ v * f₂ v := by
    funext v
    rw [scaleFactor, weight_of_mem D S P.hB P.ωStar (hmem v)]
  have hT : kpAdelicLocalProduct D T ≤ kpAdelicTorusPreimage D :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage' D)
  obtain ⟨hfin₂, hprod₂⟩ :=
    kpLocalSphericalCharacter_productFormula D T P.hB P.ωStar hT hω (y q) hmem
  have hzk : (mulSupport fun v => z v * k v).Finite :=
    ((finite_mulSupport_left D (transCentral D y γ q)).union
      (finite_mulSupport_left D ⁅y γ, y q⁆)).subset (mulSupport_mul _ _)
  have hfin₁ : (mulSupport f₁).Finite := by
    refine hzk.subset fun v hv => ?_
    intro h
    apply hv
    change ((P.ε (z v * k v) : ℂˣ) : ℂ) = 1
    rw [show z v * k v = 1 from h, map_one, Units.val_one]
  have hprod₁ : ∏ᶠ v, f₁ v = 1 := by
    have h := MonoidHom.map_finprod ((Units.coeHom ℂ).comp P.ε) hzk
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at h
    change ∏ᶠ v, ((P.ε (z v * k v) : ℂˣ) : ℂ) = 1
    rw [← h, finprod_mul_distrib (finite_mulSupport_left D (transCentral D y γ q))
      (finite_mulSupport_left D ⁅y γ, y q⁆),
      finprod_left_of_mem_ker D (transCentral_mem_ker D y hy γ q),
      finprod_left_of_mem_ker D (commutator_mem_ker D y hy γ q), mul_one, map_one, Units.val_one]
  have hval₂ : ∏ᶠ v, f₂ v = 1 := by
    change ∏ᶠ v, (kpLocalSphericalCharacter D T P.hB P.ωStar v ⟨y q v, hmem v⟩ : ℂ) = 1
    rw [hprod₂]
    refine (coe_kpAdelicSphericalCharacter D T P.hB P.ωStar
      ⟨D.coverMap (y q), coverMap_mem_kpAdelicLocalProduct D T hmem⟩).trans ?_
    have hc : D.coverMap (y q) = σ (diagonalMatrixUnits K q) := hy q
    refine (congrArg₂ (· * ·) (congrArg Units.val (hω' q
      ⟨D.coverMap (y q), coverMap_mem_kpAdelicLocalProduct D T hmem⟩ hc))
      (congrArg Units.val (borelHalfModulus_eq_one_of_map_eq_rational
        (P.hB (coverMap_mem_kpAdelicLocalProduct D T hmem)) q (by rw [hc, hσ])))).trans ?_
    simp
  rw [hsplit]
  refine ⟨(hfin₁.union hfin₂).subset (mulSupport_mul _ _), ?_⟩
  rw [finprod_mul_distrib hfin₁ hfin₂, hprod₁, hval₂, one_mul]

end Scale

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

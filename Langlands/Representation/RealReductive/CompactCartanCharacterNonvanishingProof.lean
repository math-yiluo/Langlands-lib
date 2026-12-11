import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRegularExponentialProof
import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingStatement
import Langlands.Representation.RealReductive.CompactCartanStabilizerDeterminantProof
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.ExponentialIndependence
import Mathlib.Algebra.Module.Submodule.Union

/-! # Nonvanishing of the discrete series character on its compact Cartan -/

noncomputable section

set_option autoImplicit false

open Filter LieAlgebra
open scoped Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private finite_algEnd isMulCommutative_cartanAlgebra isReduced_cartanAlgebra
  ambientConjugation ambientConjugation_coe from
  Langlands.Representation.RealReductive.CartanWeylFinite
open private lieAlgebraTraceForm_adjoint from
  Langlands.Representation.RealReductive.CartanWeylDenominator

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "B" => R.compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) B
local notation "W" => R.compactWeylGroup 𝔱

/-- Exponential surjectivity makes the compact Cartan Weyl quotient finite. -/
theorem finite_compactWeylGroup (hExp : CompactCartanExponentialStatement R)
    (h𝔱 : R.IsCompactCartan 𝔱) : Finite W := by
  let C := R.cartanAlgebra 𝔱
  let : IsMulCommutative C := isMulCommutative_cartanAlgebra R h𝔱.isThetaStableCartan
  let : CommRing C := { (inferInstance : Ring C) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let : IsReduced C := isReduced_cartanAlgebra R h𝔱.isThetaStableCartan
  let : Finite (C →ₐ[ℝ] C) := finite_algEnd
  have hnorm := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have hpres (n : N) : ∀ x : C, ambientConjugation R (n : G) x ∈ C := by
    have hle : C ≤ C.comap (ambientConjugation R (n : G)).toAlgHom := by
      apply Algebra.adjoin_le_iff.mpr
      rintro _ ⟨X, rfl⟩
      change ambientConjugation R (n : G) (X : A) ∈ C
      rw [ambientConjugation_coe]
      exact Algebra.subset_adjoin ⟨⟨_, hnorm n n.property X X.property⟩, rfl⟩
    exact fun x => hle x.property
  let act (n : N) : C →ₐ[ℝ] C :=
    ((ambientConjugation R (n : G)).toAlgHom.comp C.val).codRestrict C (hpres n)
  let rep (w : W) : N := Quotient.out w
  have hrep (w : W) : QuotientGroup.mk (rep w) = w := QuotientGroup.out_eq' w
  refine Finite.of_injective (fun w : W => act (rep w)) ?_
  intro v w he
  have had (X : 𝔱) : R.adjoint (rep v : G) X = R.adjoint (rep w : G) X := by
    let x : C := ⟨X, Algebra.subset_adjoin ⟨X, rfl⟩⟩
    apply Subtype.ext
    rw [← ambientConjugation_coe, ← ambientConjugation_coe]
    exact congrArg (fun f : C →ₐ[ℝ] C => (f x : A)) he
  rw [← hrep v, ← hrep w, QuotientGroup.eq, weylConjugation_ker]
  refine ⟨((rep v)⁻¹ * rep w).property.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro b hb
  obtain ⟨X, hX⟩ := hExp 𝔱 h𝔱 ⟨b, hb⟩
  have hc := congrArg R.exp (had X)
  rw [R.exp_adjoint_eq, R.exp_adjoint_eq, hX] at hc
  change b * ((rep v : G)⁻¹ * (rep w : G)) = ((rep v : G)⁻¹ * (rep w : G)) * b
  calc
    _ = (rep v : G)⁻¹ * ((rep v : G) * b * (rep v : G)⁻¹) * (rep w : G) := by group
    _ = (rep v : G)⁻¹ * ((rep w : G) * b * (rep w : G)⁻¹) * (rep w : G) := by rw [hc]
    _ = _ := by group

private theorem det_adjoint_pos_of_weylAct_eq (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hReg : R.IsRegularParameter 𝔱 lam) (n : N)
    (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
    (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱)
    (hw : R.weylAct 𝔱 n hn' lam = lam) :
    0 < LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) := by
  let H := R.corootVector 𝔱 lam
  have hUnique := R.existsUnique_isCorootVector h𝔱.1 lam
  have hH := R.isCorootVector_corootVector 𝔱 hUnique.exists
  have hHr : R.IsRegularElement 𝔱 H := by
    intro α hα he
    have hα' := R.isCorootVector_corootVector 𝔱
      (R.existsUnique_isCorootVector h𝔱.1 α).exists
    apply hReg α hα
    change (lam (R.corootVector 𝔱 α)).im = 0
    rw [← hH (R.corootVector 𝔱 α), traceForm_comm, hα' H, he, Complex.zero_im]
  let H' : 𝔱 := ⟨R.adjoint (n : G) H, hn H H.property⟩
  have hH' : R.IsCorootVector 𝔱 lam H' := by
    intro X
    let Y : 𝔱 := ⟨R.adjoint (n : G)⁻¹ X, hn' X X.property⟩
    have hy : R.adjoint (n : G) Y = X := by
      change R.adjoint (n : G) (R.adjoint (n : G)⁻¹ X) = X
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have ht := lieAlgebraTraceForm_adjoint R (n : G) H Y
    rw [hy, R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply] at ht
    change traceForm ((R.adjoint (n : G) H : R.lieAlgebra) : A) ((X : R.lieAlgebra) : A) =
      traceForm ((H : R.lieAlgebra) : A) ((Y : R.lieAlgebra) : A) at ht
    change -traceForm ((R.adjoint (n : G) H : R.lieAlgebra) : A) ((X : R.lieAlgebra) : A) =
      (lam X).im
    rw [ht, hH Y]
    exact congrArg Complex.im (LinearMap.congr_fun hw X)
  exact compactCartanStabilizerDeterminant R 𝔱 h𝔱 H hHr n n.property.1 hn
    (congrArg Subtype.val (hUnique.unique hH' hH))

private theorem mem_cartanRegularElements_of_isRegularElement
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {X : 𝔱} (hX : R.IsRegularElement 𝔱 X) :
    (X : R.lieAlgebra) ∈ R.cartanRegularElements 𝔱 := by
  let J := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  have hk : LinearMap.ker J = 𝔱.toSubmodule := R.ker_ad_eq_of_isRegularElement h𝔱 hX
  have hc := R.isCompl_cartan_range_ad_of_isRegularElement h𝔱 hX
  have hpow (k : ℕ) (Y : R.lieAlgebra) : (J ^ k) Y = 0 → Y ∈ 𝔱 := by
    induction k generalizing Y with
    | zero =>
      intro he
      have hY : Y = 0 := by simpa using he
      rw [hY]
      exact 𝔱.zero_mem
    | succ k ih =>
      intro he
      have hY : J Y ∈ 𝔱.toSubmodule :=
        ih (J Y) (by simpa only [pow_succ, Module.End.mul_apply] using he)
      have hJ := Submodule.disjoint_def.mp hc.disjoint (J Y) hY ⟨Y, rfl⟩
      have hmem := LinearMap.mem_ker.mpr hJ
      rwa [hk] at hmem
  refine ⟨X.property, ?_⟩
  ext Y
  rw [LieSubalgebra.mem_engel_iff]
  exact ⟨fun ⟨k, hk'⟩ => hpow k Y hk', fun hY =>
    ⟨1, by simpa only [pow_one] using LinearMap.mem_ker.mp (hk.symm ▸ hY)⟩⟩

private theorem exists_regular_separating_direction {ι : Type*} [Finite ι]
    (h𝔱 : R.IsCompactCartan 𝔱) (ν : ι → 𝔱 →ₗ[ℝ] ℂ) :
    ∃ X : 𝔱, R.IsRegularElement 𝔱 X ∧ ∀ i j, ν i X = ν j X → ν i = ν j := by
  let roots := {α : 𝔱 →ₗ[ℝ] ℂ | R.IsRoot 𝔱 α}
  let diff (ij : ι × ι) := ν ij.1 - ν ij.2
  let forms := (roots ∪ Set.range diff) \ {0}
  have hRoots : roots.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1
  let : Finite forms := (hRoots.union (Set.finite_range diff)).sdiff.to_subtype
  obtain ⟨X, hX⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun α : forms => α.val.ker) (fun α he =>
      α.property.2 (Set.mem_singleton_iff.mpr (LinearMap.ker_eq_top.mp he)))
  refine ⟨X, fun α hα he => hX ⟨α, Or.inl hα, hα.1⟩ he, fun i j he => ?_⟩
  by_contra hn
  exact hX ⟨diff (i, j), Or.inr ⟨(i, j), rfl⟩, sub_ne_zero.mpr hn⟩
    (LinearMap.mem_ker.mpr (sub_eq_zero.mpr he))

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "B" => R.compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) B
local notation "W" => R.compactWeylGroup 𝔱

/-- The numerator of the compact Cartan formula for a regular parameter is
nonzero at a regular element. -/
theorem exists_nonzero_compactCartanNumerator (hExp : CompactCartanExponentialStatement R)
    (h𝔱 : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hReg : R.IsRegularParameter 𝔱 lam) (ξ : W → (B →* ℂˣ)) (d : W → ℂ)
    (hData : ∀ (n : N)
      (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
      (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
      R.IsCharacterDifferential 𝔱 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔱 n hn' lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) ∧
        d (QuotientGroup.mk n) =
          ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ)) :
    ∃ (g : R.zeroGroup) (hg : (g : G) ∈ B), R.IsRegular (g : G) ∧
      (∑ᶠ w : W, d w * ((ξ w ⟨g, hg⟩ : ℂˣ) : ℂ)) ≠ 0 := by
  classical
  let : Finite W := R.finite_compactWeylGroup hExp h𝔱
  let : Fintype W := Fintype.ofFinite W
  let rep (w : W) : N := if w = 1 then 1 else Quotient.out w
  have hrep (w : W) : QuotientGroup.mk (rep w) = w := by
    by_cases hw : w = 1
    · simp [rep, hw]
    · simpa only [rep, ite_eq_right hw] using QuotientGroup.out_eq' w
  have hnorm := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have hpres (w : W) : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (rep w : G) X ∈ 𝔱.toSubmodule :=
    hnorm _ (rep w).property
  have hpres' (w : W) : ∀ X ∈ 𝔱, R.adjoint (rep w : G)⁻¹ X ∈ 𝔱 :=
    hnorm _ ((rep w)⁻¹ : N).property
  let ρ := RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)
  let ν (w : W) := R.weylAct 𝔱 (rep w) (hpres' w) lam - ρ
  have hν₁ : ν 1 = lam - ρ := by
    ext X
    simp [ν, rep, R.weylAct_apply]
  obtain ⟨X, hX, hSep⟩ := R.exists_regular_separating_direction h𝔱 ν
  have hExpB := (compactCartanCharacterData R 𝔱 h𝔱).1
  by_contra! hZero
  have hsum : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ∑ w : W, d w * Complex.exp ((t : ℂ) * ν w X) = 0 := by
    filter_upwards [(cartanRegularExponential R).2 𝔱 h𝔱.1 (X : R.lieAlgebra)
      (R.mem_cartanRegularElements_of_isRegularElement h𝔱.1 hX)] with t ht
    let Y : 𝔱 := t • X
    let g : R.zeroGroup := ⟨R.exp (Y : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp
      (R.realKAlgebra_le_lieZeroGroup (h𝔱.2 Y.property))⟩
    have hg : (g : G) ∈ R.compactCartanSubgroup 𝔱 := hExpB Y
    have hz := hZero g hg ht
    rw [finsum_eq_sum_of_fintype] at hz
    refine Eq.trans ?_ hz
    refine Finset.sum_congr rfl fun w _ => ?_
    have hξ := ((hData (rep w) (hpres w) (hpres' w)).1 Y ⟨g, hg⟩ rfl)
    rw [hrep w] at hξ
    rw [hξ]
    simp only [Y, map_smul, Complex.real_smul, ν, ρ]
  let s := Finset.univ.filter fun w : W => ν w X = ν 1 X
  have hs : ∑ w ∈ s, d w = 0 :=
    Langlands.sum_filter_eq_zero_of_eventually_exp_sum_eq_zero (fun w : W => ν w X) d hsum (ν 1 X)
  have hpos : 0 < ∑ w ∈ s, (d w).re := by
    apply Finset.sum_pos
    · intro w hw
      have hEq : ν w = ν 1 := hSep w 1 (Finset.mem_filter.mp hw).2
      have hFix : R.weylAct 𝔱 (rep w) (hpres' w) lam = lam := by
        rw [hν₁] at hEq
        exact sub_left_inj.mp hEq
      rw [← hrep w, (hData (rep w) (hpres w) (hpres' w)).2, Complex.ofReal_re]
      exact R.det_adjoint_pos_of_weylAct_eq h𝔱 hReg (rep w) (hpres w) (hpres' w) hFix
    · exact ⟨1, by simp [s]⟩
  have hRe := congrArg Complex.re hs
  rw [Complex.re_sum, Complex.zero_re] at hRe
  exact hpos.ne' hRe

theorem compactCartanCharacterNonvanishing : CompactCartanCharacterNonvanishingStatement R := by
  intro hExp 𝔱 h𝔱 lam hReg Θ hΘ
  obtain ⟨ξ, d, _, _, hData, _, hFormula⟩ := hΘ
  obtain ⟨g, hg, hRegG, hnum⟩ := exists_nonzero_compactCartanNumerator R hExp h𝔱 hReg ξ d hData
  refine ⟨g, hg, hRegG, fun hzero => ?_⟩
  have h := hFormula g hg hRegG
  rw [hzero, zero_mul] at h
  exact hnum ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

end Langlands.RealReductive

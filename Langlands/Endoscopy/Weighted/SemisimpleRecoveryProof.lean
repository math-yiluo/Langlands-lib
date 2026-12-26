import Langlands.Endoscopy.Weighted.SemisimpleRecovery
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableRootOrbit
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm

/-! # Proof of the recovery of a fixed semisimple element on a moving slice -/

noncomputable section

open Filter Topology Module _root_.Polynomial
open Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.HarmonicAnalysis.ConjugationDomain

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w z

section Algebra

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

private theorem commute_aeval_of_commute {a x : A} (h : Commute a x) (q : F[X]) :
    Commute a (aeval x q) := by
  apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ h
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨q, rfl⟩

/-- Conjugation `x ↦ g⁻¹ x g` by a unit, as an algebra endomorphism. -/
private def unitConj (g : Aˣ) : A →ₐ[F] A where
  toFun x := ↑g⁻¹ * x * ↑g
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' t := by
    rw [← Algebra.commutes t (↑g⁻¹ : A), mul_assoc, Units.inv_mul, mul_one]

/-- Uniqueness in the Jordan decomposition: two semisimple elements differing from `Y` by
commuting nilpotents agree when they commute. -/
private theorem eq_of_isSemisimple_of_isNilpotent [PerfectField F] [FiniteDimensional F A]
    {S S' Y : A} (hS : (Algebra.lmul F A S).IsSemisimple)
    (hS' : (Algebra.lmul F A S').IsSemisimple) (hSS' : Commute S S')
    (hN : IsNilpotent (Y - S)) (hN' : IsNilpotent (Y - S'))
    (hcomm : Commute (Y - S) (Y - S')) : S = S' := by
  have hss : (Algebra.lmul F A (S - S')).IsSemisimple := by
    rw [map_sub]
    exact Module.End.IsSemisimple.sub_of_commute (hSS'.map (Algebra.lmul F A)) hS hS'
  have hnil : IsNilpotent (Algebra.lmul F A (S - S')) := by
    have h : S - S' = (Y - S') - (Y - S) := by abel
    rw [h]
    exact (hcomm.symm.isNilpotent_sub hN' hN).map (Algebra.lmul F A)
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss
  exact sub_eq_zero.mp (Algebra.lmul_injective (R := F) (h0.trans (map_zero _).symm))

end Algebra

/-- The selector of `FixedSelectorStatement` for a normed algebra over a complete ultrametric
field of characteristic zero. -/
private theorem exists_fixedSelector_normed
    (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [CharZero F] (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    [Nontrivial A] (S Y : A) (hS : (Algebra.lmul F A S).IsSemisimple) (hSY : Commute S Y)
    (hYS : IsNilpotent (Y - S)) :
    ∃ r : A → A, Continuous r ∧
      (∀ (g : Aˣ) x, r (↑g⁻¹ * x * ↑g) = ↑g⁻¹ * r x * ↑g) ∧
      ∀ᶠ x in 𝓝 Y, Commute S x → r x = S := by
  classical
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  have hn : 0 < finrank F A := Module.finrank_pos
  obtain ⟨p, hp, S', hS', hN', V, c, hV, hY, hc, hYS', hroot⟩ :=
    semisimplePolynomialSelector F A hn Y
  let char : A → Fin (finrank F A) → F := charpolyCoefficients F
  have hchar : Continuous char := continuous_charpolyCoefficients
  let D : Set A := char ⁻¹' V
  have hD : IsClopen D := hV.preimage hchar
  have hYD : Y ∈ D := hY
  let r (x : A) : A := aeval x (coefficientRootPolynomial (c (char x)))
  have hr : ContinuousOn r D := by
    have hcD : ContinuousOn (fun x => c (char x)) D := hc.comp hchar.continuousOn fun _ h => h
    simp only [r, coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hcD).smul (continuousOn_id.pow _)
  -- The conjugation identities.
  have hconj (g : Aˣ) (x : A) : ↑g⁻¹ * x * ↑g = conjugationHomeomorph g⁻¹ x := by
    rw [conjugationHomeomorph_apply, inv_inv]
  have hcharconj (g : Aˣ) (x : A) : char (↑g⁻¹ * x * ↑g) = char x := by
    rw [hconj]
    exact charpolyCoefficients_conjugation g⁻¹ x
  have hrconj (g : Aˣ) (x : A) : r (↑g⁻¹ * x * ↑g) = ↑g⁻¹ * r x * ↑g := by
    change aeval (↑g⁻¹ * x * ↑g) (coefficientRootPolynomial (c (char (↑g⁻¹ * x * ↑g)))) = _
    rw [hcharconj]
    exact aeval_algHom_apply (unitConj (F := F) g) x _
  have hDconj (g : Aˣ) (x : A) : ↑g⁻¹ * x * ↑g ∈ D ↔ x ∈ D :=
    Iff.of_eq (congrArg (· ∈ V) (hcharconj g x))
  -- The value at `Y` is `S`, by uniqueness of the Jordan decomposition.
  have hrY : r Y = S := by
    have hYS'' : r Y = S' := hYS'
    rw [hYS'']
    have h1 : Commute (Y - S) Y := (Commute.refl Y).sub_left hSY
    have h2 : Commute (Y - S) S' := hYS'' ▸ commute_aeval_of_commute h1 _
    have h3 : Commute S S' := hYS'' ▸ commute_aeval_of_commute hSY _
    exact (eq_of_isSemisimple_of_isNilpotent (F := F) hS hS' h3 hYS hN' (h1.sub_right h2)).symm
  -- Local constancy on the commuting slice, inside the centralizer algebra of `S`.
  let B := Subalgebra.centralizer F ({S} : Set A)
  have memB {x : A} (h : Commute S x) : x ∈ B :=
    (Subalgebra.mem_centralizer_iff F).mpr fun t ht => (Set.mem_singleton_iff.mp ht).symm ▸ h.eq
  have commB (x : B) : Commute S x.val :=
    (Subalgebra.mem_centralizer_iff F).mp x.property S (Set.mem_singleton S)
  let : CompleteSpace B := FiniteDimensional.complete F B
  let sB : B := ⟨S, memB (Commute.refl S)⟩
  let YB : B := ⟨Y, memB hSY⟩
  let rB (x : B) : B := ⟨r x.val, memB (commute_aeval_of_commute (commB x) _)⟩
  have hrBY : rB YB = sB := Subtype.ext hrY
  have hrB : ContinuousAt rB YB := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ContinuousAt.comp (g := r) (f := (Subtype.val : B → A)) (x := YB)
      ((hr Y hYD).continuousAt (hD.isOpen.mem_nhds hYD)) continuous_subtype_val.continuousAt
  have hrootB (x : B) (hx : x.val ∈ D) : aeval (rB x) p = 0 := by
    apply Subtype.val_injective
    change B.val (aeval (rB x) p) = B.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact hroot x.val hx
  have hsB : aeval sB p = 0 := by
    rw [← hrBY]
    exact hrootB YB hYD
  have hcentral (g : Bˣ) : conjugationHomeomorph g sB = sB := by
    rw [conjugationHomeomorph_apply]
    have hg : (g : B) * sB = sB * g := Subtype.ext (commB (g : B)).eq.symm
    rw [hg, mul_assoc, Units.mul_inv, mul_one]
  have hevB : ∀ᶠ x in 𝓝 YB, rB x = sB := by
    have h0 : ∀ᶠ y in 𝓝 (rB YB), aeval y p = 0 → ∃ g : Bˣ, conjugationHomeomorph g sB = y := by
      rw [hrBY]
      exact eventually_conjugate_of_aeval_eq_zero Units.isOpen hp hsB
    have hDB : ∀ᶠ x in 𝓝 YB, x.val ∈ D :=
      continuous_subtype_val.continuousAt.eventually (hD.isOpen.mem_nhds hYD)
    filter_upwards [hrB.eventually h0, hDB] with x hx hxD
    obtain ⟨g, hg⟩ := hx (hrootB x hxD)
    rw [← hg, hcentral]
  have hev : ∀ᶠ x in 𝓝 Y, ∀ z : B, z.val = x → rB z = sB := by
    rw [← Filter.eventually_comap]
    rw [nhds_subtype] at hevB
    exact hevB
  -- Extension by zero off the clopen domain.
  refine ⟨D.piecewise r 0, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ D
    · have h1 : D.piecewise r 0 =ᶠ[𝓝 x] r := by
        filter_upwards [hD.isOpen.mem_nhds hx] with y hy
        exact Set.piecewise_eq_of_mem _ _ _ hy
      exact ((hr x hx).continuousAt (hD.isOpen.mem_nhds hx)).congr h1.symm
    · have h1 : D.piecewise r 0 =ᶠ[𝓝 x] (0 : A → A) := by
        filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact Set.piecewise_eq_of_notMem _ _ _ hy
      exact continuousAt_const.congr h1.symm
  · intro g x
    by_cases hx : x ∈ D
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ ((hDconj g x).mpr hx),
        hrconj]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx,
        Set.piecewise_eq_of_notMem _ _ _ fun h => hx ((hDconj g x).mp h)]
      simp
  · filter_upwards [hev, hD.isOpen.mem_nhds hYD] with x hx hxD hcx
    rw [Set.piecewise_eq_of_mem _ _ _ hxD]
    exact congrArg Subtype.val (hx ⟨x, memB hcx⟩ rfl)

/-- `FixedSelectorStatement`: over a nonarchimedean local field of characteristic zero the
fixed semisimple element is recovered by a continuous equivariant selector. -/
theorem fixedSelector : FixedSelectorStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ S Y hS hSY hYS
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  exact exists_fixedSelector_normed F A S Y hS hSY hYS

/-- `CentralizerBoundStatement`: a single compact set of cosets bounds the conjugators of
nearby points of the commuting slice into a given compact set. -/
theorem centralizerBound : CentralizerBoundStatement.{u, v, w, z} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ G _ _ _ X _ B s p H h i ρ hO hi hρ hS hSp hN K hK
  obtain ⟨r, hr, hrconj, hrS⟩ := fixedSelector F A (i s) (i p) hS hSp hN
  refine ⟨cosetOrbit B s h ⁻¹' (i ⁻¹' (r '' (i '' K))),
    hO.isCompact_preimage (hi.isCompact_preimage ((hK.image hi.continuous).image hr)), ?_⟩
  filter_upwards [hi.continuous.continuousAt.eventually hrS] with x hx hcx g hg
  change i (B.conj g s) ∈ r '' (i '' K)
  refine ⟨i (B.conj g x), ⟨B.conj g x, hg, rfl⟩, ?_⟩
  rw [hρ, hrconj, hx hcx, ← hρ]

/-- Both assertions of `SemisimpleRecoveryStatement`. -/
theorem semisimpleRecovery : SemisimpleRecoveryStatement.{u, v, w, z} :=
  ⟨fixedSelector, centralizerBound⟩

end Langlands.Endoscopy.Weighted.Unramified

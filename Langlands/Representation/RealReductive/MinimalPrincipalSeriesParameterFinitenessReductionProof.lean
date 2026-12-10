import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InductionSmoothing
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesParameterFinitenessReductionStatement
import Mathlib.Analysis.Complex.Tietze

/-! # Reduction of the minimal principal-series parameter count -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieCentralRadical (baseChangeHom)
open MeasureTheory _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- Inducing a nonzero finite-dimensional representation gives a nonzero
Hilbert induction space. -/
theorem ParabolicPair.nontrivial_normalizedInductionSpace
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) [Nontrivial σ.Space] [FiniteDimensional ℂ σ.Space] :
    Nontrivial (P.normalizedInductionSpace σ ν) := by
  let _ : T2Space G := R.t2Space
  let _ : TietzeExtension.{v, w} σ.Space := TietzeExtension.of_tvs ℂ
  obtain ⟨x, hx⟩ := exists_ne (0 : σ.Space)
  let f : C(P.compactLevi, σ.Space) :=
    ⟨fun m => σ.action (P.compactLeviToZeroLevi m)⁻¹ x,
      σ.continuous_action.comp
        (P.continuous_compactLeviToZeroLevi.inv.prodMk continuous_const)⟩
  obtain ⟨φ, hφ⟩ := f.exists_restrict_eq P.isClosed_compactLevi
  let ψ := P.compactAverageMap σ φ
  have hψ₁ : ψ 1 = x := by
    have hvalue (m : P.compactLevi) :
        φ (m : R.maximalCompact) = σ.action (P.compactLeviToZeroLevi m)⁻¹ x :=
      DFunLike.congr_fun hφ m
    change (∫ m : P.compactLevi,
      σ.action (P.compactLeviToZeroLevi m) (φ (1 * (m : R.maximalCompact)))
        ∂P.compactLeviHaar) = x
    simp only [one_mul, hvalue, P.action_action_inv σ, integral_const, probReal_univ, one_smul]
  let y : P.normalizedInductionSpace σ ν :=
    ⟨ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ,
      P.toLp_mem_normalizedInductionSpace σ ν (P.isCompactCovariant_compactAverage σ φ)⟩
  refine nontrivial_of_ne y 0 fun h => hx ?_
  have hLp : ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ = 0 := congrArg Subtype.val h
  have hψ : ψ = 0 := (ContinuousMap.toLp_injective (p := 2) R.maximalCompactHaar
    (𝕜 := ℂ)) (hLp.trans (map_zero _).symm)
  exact hψ₁.symm.trans (DFunLike.congr_fun hψ 1)

private theorem nontrivial_harishChandraSpace_of_nontrivial
    (π : FrechetRepresentation.{v, w} G) [Nontrivial π.Space] :
    Nontrivial (harishChandraSpace R π) := by
  have hopen : IsOpen ({x : π.Space | x ≠ 0}) := isOpen_ne
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  obtain ⟨y, hy, hyne⟩ := (dense_harishChandraSpace R π).exists_mem_open hopen ⟨x, hx⟩
  exact nontrivial_of_ne ⟨y, hy⟩ (0 : harishChandraSpace R π)
    (fun h => hyne (congrArg Subtype.val h))

private theorem MinimalPrincipalSeriesData.eq_character_of_harishChandraModules
    {P : ParabolicPair R} {d : MinimalPrincipalSeriesData.{u, v, w} P}
    (Y : d.HarishChandraModule) {χ χ' : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : HasSpecifiedInfinitesimalCharacter R Y.lieAction χ)
    (hχ' : HasInfinitesimalCharacterOnHarishChandraModule R d.frechetRepresentation χ') :
    χ' = χ := by
  let _ : Nontrivial d.inducing.Space := d.irreducible.1
  let _ : FiniteDimensional ℂ d.inducing.Space := d.finiteDimensional
  let _ : Nontrivial d.frechetRepresentation.Space :=
    P.nontrivial_normalizedInductionSpace d.inducing d.exponent
  let _ : Nontrivial (harishChandraSpace R d.frechetRepresentation) :=
    nontrivial_harishChandraSpace_of_nontrivial d.frechetRepresentation
  obtain ⟨ρ, μ, hμ, hχ'⟩ := hχ'
  rw [hμ.lieAction_eq Y.isHarishChandraModule] at hχ'
  apply AlgHom.ext
  intro z
  obtain ⟨x, hx⟩ := exists_ne (0 : harishChandraSpace R d.frechetRepresentation)
  exact smul_left_injective (R := ℂ) hx
    (LinearMap.congr_fun ((hχ' z).symm.trans (hχ z)) x)

private theorem eq_of_baseChangeIncl_one_tmul
    {L : Type u} [LieRing L] [LieAlgebra ℝ L] (T : LieSubalgebra ℝ L)
    (f g : (baseChangeHom (K := ℂ) T.incl).range →ₗ[ℂ] ℂ)
    (h : ∀ t : T,
      f ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) =
      g ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t))) :
    f = g := by
  let i := baseChangeHom (K := ℂ) T.incl
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := (i.mem_range y.val).mp y.property
  have hxy : i.rangeRestrict x = y := Subtype.ext hx
  rw [← hxy]
  refine TensorProduct.inductionOn x (fun c t => ?_) (fun x x' hx hx' => ?_)
  · have hc : c ⊗ₜ[ℝ] t = c • ((1 : ℂ) ⊗ₜ[ℝ] t) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, map_smul, h t]
  · simp only [map_add, hx, hx']

private theorem equivalent_of_equivalent_to
    {H : Type v} [Group H] [TopologicalSpace H]
    {σ τ σ' : HilbertRepresentation.{v, w} H}
    (h : σ.IsEquivalent τ) (h' : σ'.IsEquivalent τ) :
    σ.IsEquivalent σ' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨f.trans g.symm, fun m x => g.injective ?_⟩
  change g (g.symm (f (σ.action m x))) = g (σ'.action m (g.symm (f x)))
  rw [g.apply_symm_apply, hg, g.apply_symm_apply, hf]

/-- The finite Weyl orbit and the compact inducing-character fibres give the
finite list of minimal principal-series parameters. -/
theorem minimalPrincipalSeriesParameterFinitenessReduction :
    MinimalPrincipalSeriesParameterFinitenessReductionStatement.{u, v, w} := by
  classical
  intro hdecomp hinduced hcompact 𝔸 _ _ _ _ _ G _ _ _ R hR P hP χ
  let D := {d : MinimalPrincipalSeriesData.{u, v, w} P //
    ∃ Y : d.HarishChandraModule, HasSpecifiedInfinitesimalCharacter R Y.lieAction χ}
  by_cases hD : Nonempty D
  swap
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun d Y hχ => ?_⟩
    exact (hD ⟨⟨d, Y, hχ⟩⟩).elim
  obtain ⟨d₀⟩ := hD
  have hM := P.zeroLevi_isInnerType_of_leviGroup (hdecomp 𝔸 G R P hR).2.2.1
  obtain ⟨T, hT⟩ := P.exists_thetaStableCartan_zeroLevi hP
  obtain ⟨H, e, _, _, hTC, _, hW, _, horbit, hformula⟩ := hinduced 𝔸 G R P hR T hT
  let TC := (baseChangeHom (K := ℂ) T.incl).range
  let HC := (baseChangeHom (K := ℂ) H.incl).range
  have hTC' : IsSplitCartan TC := hTC
  obtain ⟨B, X, hX⟩ := hTC'.exists_weightBasis_realRegular
  have hdata (d : D) :
      ∃ (Λ : HC →ₗ[ℂ] ℂ) (lam : TC →ₗ[ℂ] ℂ)
        (χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
        (∀ (a : P.splitPart) (t : T),
          Λ ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a, t))) =
            (lam - B.rho X) ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) +
              d.val.exponent a) ∧
        IsHarishChandraParameter HC Λ χ ∧
        (∀ z : P.zeroLevi.envelopingCenter,
          (z : UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra) -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra) (χσ z) ∈
          vermaIdeal TC X lam) ∧
        HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi d.val.inducing.toFrechet χσ := by
    obtain ⟨Y, hY⟩ := d.property
    obtain ⟨χσ, lam, hV, hχσ⟩ := d.val.exists_inducingVermaCongruence hM hTC' hX
    have hparam : IsHarishChandraParameter TC (lam - B.rho X) χσ := by
      refine ⟨B, X, hX, fun z => ?_⟩
      rw [sub_add_cancel]
      exact hV z
    obtain ⟨Λ, χ', hagree, hΛ, hχ'⟩ :=
      (hformula d.val.inducing (lam - B.rho X) χσ hparam hχσ).1 d.val.exponent
    have hχ'χ := MinimalPrincipalSeriesData.eq_character_of_harishChandraModules Y hY hχ'
    exact ⟨Λ, lam, χσ, hagree, hχ'χ ▸ hΛ, hV, hχσ⟩
  choose Λ lam χσ hagree hΛ hV hχσ using hdata
  have hlabel (d : D) : ∃ s : absoluteWeylGroup HC, s.val (Λ d₀) = Λ d :=
    (horbit (Λ d₀) (Λ d)).mp ⟨χ, hΛ d₀, hΛ d⟩
  choose label hlabel using hlabel
  have hsame {d d' : D} (h : label d = label d') :
      d.val.exponent = d'.val.exponent ∧ χσ d = χσ d' := by
    have hambient : Λ d = Λ d' := by
      rw [← hlabel d, ← hlabel d', h]
    have hvalue (a : P.splitPart) (t : T) := congrArg (fun L : HC →ₗ[ℂ] ℂ =>
      L ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a, t)))) hambient
    constructor
    · apply DFunLike.ext
      intro a
      have ha := (hagree d a 0).symm.trans ((hvalue a 0).trans (hagree d' a 0))
      simpa only [TensorProduct.tmul_zero, map_zero, zero_add] using ha
    · have hshift : lam d - B.rho X = lam d' - B.rho X := by
        apply eq_of_baseChangeIncl_one_tmul T
        intro t
        have ht := (hagree d 0 t).symm.trans ((hvalue 0 t).trans (hagree d' 0 t))
        simpa only [map_zero, add_zero] using ht
      have hlam : lam d = lam d' := by
        simpa only [sub_add_cancel] using congrArg (· + B.rho X) hshift
      apply AlgHom.ext
      intro z
      exact eq_of_sub_mem_vermaIdeal hTC' hX (lam d) z.val (hV d z)
        (by rw [hlam]; exact hV d' z)
  let _ : Finite (absoluteWeylGroup HC) := hW
  let J := Set.range label
  let seed (j : J) : D := j.property.choose
  have hseed (j : J) : label (seed j) = j.val := j.property.choose_spec
  have hcount (j : J) := hcompact 𝔸 P.zeroLeviSubgroup P.zeroLevi
    (P.compactSpace_zeroLeviSubgroup hP) (χσ (seed j))
  choose count reps _ hcover using hcount
  let I := {i : (j : J) × Fin (count j) // ∃ d : D,
    label d = i.1.val ∧ d.val.inducing.IsEquivalent (reps i.1 i.2)}
  let rep (i : I) := i.property.choose
  let _ : Fintype I := Fintype.ofFinite I
  let index := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => (rep (index.symm i)).val,
    fun i => (rep (index.symm i)).property, fun d Y hY => ?_⟩
  let x : D := ⟨d, Y, hY⟩
  let j : J := ⟨label x, Set.mem_range_self x⟩
  have hχx : χσ x = χσ (seed j) := (hsame (hseed j).symm).2
  obtain ⟨k, hk⟩ := hcover j d.inducing d.irreducible d.unitary d.finiteDimensional
    (hχx ▸ hχσ x)
  let i : I := ⟨⟨j, k⟩, x, rfl, hk⟩
  refine ⟨index i, ?_⟩
  simp only [index.symm_apply_apply]
  obtain ⟨hlabel', hequiv⟩ := i.property.choose_spec
  exact ⟨(hsame (d := x) (d' := rep i) hlabel'.symm).1,
    equivalent_of_equivalent_to hk hequiv⟩

end Langlands.RealReductive

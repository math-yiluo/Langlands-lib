import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealReverseInduced

/-!
# Transfer of matrix coefficients between two presentations of a constituent

Let `W` be a `(𝔤, K)`-stable subspace of the `O(n)`-finite standard module `X(ds)`, `q : W → V`
a surjective `(𝔤, K)`-map, and `p : X(es) → V` a surjective intertwiner. For a function `z` of
the dual principal series `Y(es)` that annihilates `ker p` and for `h₀ ∈ X(es)`, this module
produces `u ∈ Y(ds)` and `w ∈ W` with the same matrix coefficients:
`∫_{O(n)} u(κ g) w(κ) dκ = ∫_{O(n)} z(κ g) h₀(κ) dκ` for every `g` (`exists_transfer`).

The steps:

* `exists_equivariant_projection`: a subrepresentation of a representation that is semisimple
  over the group algebra has an equivariant projection onto it.
* `exists_dualSpace_of_isFiniteVector`: every `O(n)`-finite functional on `X(ds)` is the pairing
  with a function of `Y(ds)`, since these pairings separate the points of `X(ds)`.
* `exists_transfer`: the functional `ℓ(p x) = ⟨z, x⟩` on `V` is `O(n)`-finite; the functional
  `ℓ ∘ q ∘ P` on `X(ds)`, with `P` an equivariant projection onto `W`, is a pairing with some
  `u ∈ Y(ds)`; the matrix coefficients of the pairs `(w', x')` with `q w' = p x'` are compared
  by their analyticity (`RealReverseTransfer.matrixCoefficient_eq_of_rel`).
-/

noncomputable section

open MeasureTheory

open scoped TensorProduct Matrix.Norms.Operator MonoidAlgebra

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealLanglandsDominance

open Langlands.LocalFactor.Archimedean RealLeviDuality
open RealPrincipalSeriesDuality PartialJacquet JacquetDual JacquetKernel MatrixCoefficientAnalytic
  RealStrictCharacterLanglandsQuotient RealReverseTransfer

attribute [local instance] measurableSpaceK

local instance borelSpaceK_dt (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

/-! ## Equivariant projections -/

section Projection

universe uK uV

variable {K : Type uK} [Group K] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} [IsSemisimpleModule ℂ[K] ρ.asModule]

/-- A subrepresentation of a representation that is semisimple over the group algebra has an
equivariant projection onto it. -/
theorem exists_equivariant_projection (S : Subrepresentation ρ) :
    ∃ P : V →ₗ[ℂ] V, (∀ v, P v ∈ S.toSubmodule) ∧ (∀ v ∈ S.toSubmodule, P v = v) ∧
      ∀ (k : K) (v : V), P (ρ k v) = ρ k (P v) := by
  obtain ⟨E, hE⟩ := exists_isCompl S.asSubmodule
  let Q : ρ.asModule →ₗ[ℂ[K]] ρ.asModule := S.asSubmodule.projection E hE
  refine ⟨ρ.asModuleEquiv.toLinearMap ∘ₗ Q.restrictScalars ℂ ∘ₗ
    ρ.asModuleEquiv.symm.toLinearMap, fun v => ?_, fun v hv => ?_, fun k v => ?_⟩
  · exact Submodule.projection_apply_mem hE _
  · change ρ.asModuleEquiv (Q (ρ.asModuleEquiv.symm v)) = v
    have hv' : ρ.asModuleEquiv.symm v ∈ S.asSubmodule := hv
    rw [Submodule.projection_apply_of_mem_left hE hv']
    rfl
  · change ρ.asModuleEquiv (Q (ρ.asModuleEquiv.symm (ρ k v))) =
      ρ k (ρ.asModuleEquiv (Q (ρ.asModuleEquiv.symm v)))
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]

end Projection

/-! ## Finite functionals on the standard module -/

section Represent

variable {n : ℕ}

/-- The pairing `⟨u, h⟩ = ∫_{O(n)} u(κ) h(κ) dκ` of the dual principal series with the
standard module. -/
def pairDual (ds : List RealBlock) : DualSpace n ds →ₗ[ℂ] Module.Dual ℂ (StdSpace n ds) :=
  intPairing (DualSpace n ds) (StdSpace n ds) (fun _ ha => continuous_of_mem ha)
    (fun _ ha => continuous_of_mem_kFiniteFunctions ha)

theorem pairDual_apply (ds : List RealBlock) (u : DualSpace n ds) (h : StdSpace n ds) :
    pairDual ds u h = ∫ κ, (u : Langlands.GeneralLinear n ℝ → ℂ)
      (κ : Langlands.GeneralLinear n ℝ) * (h : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n :=
  rfl

theorem pairDual_equivariant (ds : List RealBlock) (k : Matrix.unitaryGroup (Fin n) ℝ)
    (y : DualSpace n ds) :
    pairDual ds (principalSeriesRep ℝ n (dualChar (realPositionCharacter ds)) k y) =
      (realStandardRep n ds).dual k (pairDual ds y) := by
  refine LinearMap.ext fun h => ?_
  rw [KFiniteDual.dual_apply_apply, pairDual_apply, pairDual_apply, principalSeriesRep_apply_coe,
    realStandardRep_apply_coe, map_inv]
  exact integral_translate_mul (k := (Unitary.toUnits k : Langlands.GeneralLinear n ℝ)) _ _ k.2

/-- **Finite functionals are pairings.** Every `O(n)`-finite linear functional on the
`O(n)`-finite standard module of `ds` is the pairing with an `O(n)`-finite function of the dual
principal series. -/
theorem exists_dualSpace_of_isFiniteVector (ds : List RealBlock)
    {Λ : Module.Dual ℂ (StdSpace n ds)}
    (hΛ : FiniteVectors.IsFiniteVector (realStandardRep n ds).dual Λ) :
    ∃ u : DualSpace n ds, ∀ h : StdSpace n ds,
      ∫ κ, (u : Langlands.GeneralLinear n ℝ → ℂ) (κ : Langlands.GeneralLinear n ℝ) *
        (h : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n = Λ h := by
  have hgk := isRealGKModule_realStandardModule n ds
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℝ] (realStandardRep n ds).asModule :=
    KFiniteDual.isSemisimpleModule hgk.1 hgk.2.1
  have hblock := KFiniteDual.finiteDimensional_block hgk.1 hgk.2.1 (realStandardAdmissible n ds)
  let G : Subrepresentation (realStandardRep n ds).dual :=
    { toSubmodule := LinearMap.range (pairDual ds)
      apply_mem_toSubmodule := by
        rintro k _ ⟨z, rfl⟩
        exact ⟨_, pairDual_equivariant ds k z⟩ }
  have hG : ∀ w ∈ G, FiniteVectors.IsFiniteVector (realStandardRep n ds).dual w := by
    rintro _ ⟨z, rfl⟩
    exact isFiniteVector_dual_of_equivariant (pairDual ds) (pairDual_equivariant ds)
      ((isRealGKModule_principalSeries n (dualChar (realPositionCharacter ds))).1 z)
  have hsep : ∀ h : StdSpace n ds, (∀ w ∈ G, w h = 0) → h = 0 := by
    intro h hh
    by_contra hne
    have hne' : (h : Langlands.GeneralLinear n ℝ → ℂ) ≠ 0 := fun e => hne (Subtype.ext e)
    obtain ⟨v, hv, hv0⟩ := exists_integral_mul_ne_zero (isSignedPower ds)
      (mem_kFiniteFunctions_principalSeries h.2) hne'
    exact hv0 (hh _ ⟨⟨v, hv⟩, rfl⟩)
  obtain ⟨u, hu⟩ := KFiniteDual.mem_of_separating hblock G hG hsep hΛ
  exact ⟨u, fun h => LinearMap.congr_fun hu h⟩

end Represent

/-! ## The transfer -/

section Transfer

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The functional `μ ↦ μ ∘ p` is an injective intertwiner of the dual representations when `p`
is a surjective intertwiner. -/
def dualPull {es : List RealBlock} (p : StdSpace n es →ₗ[ℂ] V)
    (hp : IsRealStandardIntertwiner n ρ π es p) :
    ρ.dual.IntertwiningMap (realStandardRep n es).dual :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ.dual (realStandardRep n es).dual p.dualMap
    fun k μ => by
      refine LinearMap.ext fun x => ?_
      rw [KFiniteDual.dual_apply_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
        KFiniteDual.dual_apply_apply, hp.map_realStandardRep]

theorem dualPull_apply {es : List RealBlock} (p : StdSpace n es →ₗ[ℂ] V)
    (hp : IsRealStandardIntertwiner n ρ π es p) (μ : Module.Dual ℂ V) (x : StdSpace n es) :
    dualPull p hp μ x = μ (p x) :=
  rfl

/-- **Transfer of matrix coefficients.** Let `W` be a `(𝔤, K)`-stable subspace of the
`O(n)`-finite standard module of `ds`, `q : W → V` a `(𝔤, K)`-subquotient map, and
`p : X(es) → V` a surjective intertwiner. Let `z` be an `O(n)`-finite function of the dual
principal series of `es` that annihilates `ker p`, and `h₀ ∈ X(es)`. Then there are an
`O(n)`-finite function `u` of the dual principal series of `ds` and `w ∈ W` with
`∫ u(κ g) w(κ) dκ = ∫ z(κ g) h₀(κ) dκ` for every `g ∈ GL_n(ℝ)`. -/
theorem exists_transfer {ds es : List RealBlock} {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp : IsRealStandardIntertwiner n ρ π es p)
    (hps : Function.Surjective p) (z : DualSpace n es)
    (hz : ∀ x ∈ LinearMap.ker p, ∫ κ, (z : Langlands.GeneralLinear n ℝ → ℂ)
      (κ : Langlands.GeneralLinear n ℝ) * (x : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n = 0)
    (h0 : StdSpace n es) :
    ∃ u : DualSpace n ds, ∃ w ∈ W, ∀ g : Langlands.GeneralLinear n ℝ,
      ∫ κ, (u : Langlands.GeneralLinear n ℝ → ℂ) ((κ : Langlands.GeneralLinear n ℝ) * g) *
          (w : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n =
        ∫ κ, (z : Langlands.GeneralLinear n ℝ → ℂ) ((κ : Langlands.GeneralLinear n ℝ) * g) *
          (h0 : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n := by
  classical
  -- a linear section of `p` and the functional `ℓ (p x) = ⟨z, x⟩`
  obtain ⟨σ, hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hps)
  have hpσ : ∀ v, p (σ v) = v := fun v => LinearMap.congr_fun hσ v
  let ℓ : Module.Dual ℂ V := pairDual es z ∘ₗ σ
  have hℓ : ∀ x, ℓ (p x) = pairDual es z x := by
    intro x
    have hk : σ (p x) - x ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hpσ, sub_self]
    have h2 : pairDual es z (σ (p x) - x) = 0 := hz _ hk
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  -- `ℓ` is a finite vector of the dual of `V`
  have hℓfin : FiniteVectors.IsFiniteVector ρ.dual ℓ := by
    have hinj : Function.Injective (dualPull p hp) := by
      intro μ μ' h
      refine LinearMap.ext fun v => ?_
      obtain ⟨x, rfl⟩ := hps v
      have := LinearMap.congr_fun h x
      rwa [dualPull_apply, dualPull_apply] at this
    refine (FiniteVectors.isFiniteVector_map_iff (dualPull p hp) hinj ℓ).mp ?_
    have he : dualPull p hp ℓ = pairDual es z :=
      LinearMap.ext fun x => (dualPull_apply p hp ℓ x).trans (hℓ x)
    rw [he]
    exact isFiniteVector_dual_of_equivariant (pairDual es) (pairDual_equivariant es)
      ((isRealGKModule_principalSeries n (dualChar (realPositionCharacter es))).1 z)
  -- an equivariant projection onto `W`
  have hgk := isRealGKModule_realStandardModule n ds
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℝ] (realStandardRep n ds).asModule :=
    KFiniteDual.isSemisimpleModule hgk.1 hgk.2.1
  obtain ⟨P, hPW, hPid, hPK⟩ := exists_equivariant_projection
    (ρ := realStandardRep n ds) ⟨W, fun k _ hw => hW.1 k _ hw⟩
  let P' : StdSpace n ds →ₗ[ℂ] W := P.codRestrict W hPW
  -- the functional `ℓ ∘ q ∘ P` on the standard module of `ds`
  let Ψ : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ (StdSpace n ds) := (q ∘ₗ P').dualMap
  have hΨ : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) (μ : Module.Dual ℂ V),
      Ψ (ρ.dual k μ) = (realStandardRep n ds).dual k (Ψ μ) := by
    intro k μ
    refine LinearMap.ext fun x => ?_
    rw [KFiniteDual.dual_apply_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
      KFiniteDual.dual_apply_apply]
    congr 1
    have hP' : P' (realStandardRep n ds k⁻¹ x) =
        ⟨realStandardRep n ds k⁻¹ (P' x), hW.1 k⁻¹ _ (P' x).2⟩ :=
      Subtype.ext (hPK k⁻¹ x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hP']
    exact (hq.2.1 k⁻¹ (P' x)).symm
  obtain ⟨u, hu⟩ := exists_dualSpace_of_isFiniteVector ds
    (isFiniteVector_dual_of_equivariant Ψ hΨ hℓfin)
  have huW : ∀ w : W, pairDual ds u w = ℓ (q w) := by
    intro w
    rw [pairDual_apply, hu]
    change ℓ (q (P' w)) = ℓ (q w)
    congr 2
    exact Subtype.ext (hPid _ w.2)
  -- the vector `w`
  obtain ⟨w, hw⟩ := hq.1 (p h0)
  refine ⟨u, w, w.2, fun g => ?_⟩
  -- comparison of matrix coefficients along the relation `q w' = p x'`
  set μ := (haarK n).map (toUnitaryGroup n)
  have hcont : ∀ {a b : Langlands.GeneralLinear n ℝ → ℂ}, Continuous a → Continuous b →
      ∀ g : Langlands.GeneralLinear n ℝ,
        Continuous fun y : Langlands.GeneralLinear n ℝ => a (y * g) * b y :=
    fun ha hb g => (ha.comp (continuous_id.mul continuous_const)).mul hb
  have hmc : ∀ {a b : Langlands.GeneralLinear n ℝ → ℂ}, Continuous a → Continuous b →
      ∀ g : Langlands.GeneralLinear n ℝ,
        MatrixCoefficientAnalytic.matrixCoefficient μ a (b ∘ Unitary.toUnits) g =
          ∫ κ, a ((κ : Langlands.GeneralLinear n ℝ) * g) * b κ ∂haarK n := by
    intro a b ha hb g
    simp only [MatrixCoefficientAnalytic.matrixCoefficient]
    exact integral_map_toUnitaryGroup (f := fun y => a (y * g) * b y) (hcont ha hb g)
  have huc := continuous_of_mem u.2
  have hzc := continuous_of_mem z.2
  let R : (Langlands.GeneralLinear n ℝ → ℂ) → (Langlands.GeneralLinear n ℝ → ℂ) → Prop :=
    fun a b => ∃ w' : W, ∃ x' : StdSpace n es, q w' = p x' ∧
      a = ((w' : StdSpace n ds) : Langlands.GeneralLinear n ℝ → ℂ) ∧
      b = (x' : Langlands.GeneralLinear n ℝ → ℂ)
  have key := matrixCoefficient_eq_of_rel μ _ _
    (isSignedPower ds).eq (isSignedPower es).eq R
    (fun a b ⟨w', x', _, ha, hb⟩ => ⟨ha ▸ mem_kFiniteFunctions_principalSeries (w' : StdSpace n ds).2,
      hb ▸ mem_kFiniteFunctions_principalSeries x'.2⟩)
    (fun k hk a b ⟨w', x', he, ha, hb⟩ => by
      set k' : Matrix.unitaryGroup (Fin n) ℝ := ⟨(k : Matrix (Fin n) (Fin n) ℝ), hk⟩
      refine ⟨⟨realStandardRep n ds k' w', hW.1 k' _ w'.2⟩, realStandardRep n es k' x', ?_,
        ?_, ?_⟩
      · rw [hq.2.1 k' w', he, hp.map_realStandardRep]
      · simp only
        rw [realStandardRep_apply_coe, RealReverseTransfer.toUnits_mk, ha]
      · rw [realStandardRep_apply_coe, RealReverseTransfer.toUnits_mk, hb])
    (fun X a b ⟨w', x', he, ha, hb⟩ => by
      refine ⟨⟨realStandardLie n ds (1 ⊗ₜ X) w', hW.2 _ _ w'.2⟩,
        realStandardLie n es (1 ⊗ₜ X) x', ?_, ?_, ?_⟩
      · rw [hq.2.2 _ w', he, hp.map_realStandardLie]
      · simp only
        rw [realStandardLie_one_tmul_apply_coe, ha]
      · rw [realStandardLie_one_tmul_apply_coe, hb])
    (huc.comp continuous_unitary_toUnits) (hzc.comp continuous_unitary_toUnits)
    (fun a b ⟨w', x', he, ha, hb⟩ => by
      subst ha hb
      rw [hmc (continuous_of_mem_kFiniteFunctions (w' : StdSpace n ds).2) huc,
        hmc (continuous_of_mem_kFiniteFunctions x'.2) hzc]
      simp only [mul_one]
      calc ∫ κ, ((w' : StdSpace n ds) : Langlands.GeneralLinear n ℝ → ℂ)
              (κ : Langlands.GeneralLinear n ℝ) * (u : Langlands.GeneralLinear n ℝ → ℂ) κ
              ∂haarK n
          = pairDual ds u w' := by
            rw [pairDual_apply]
            exact integral_congr_ae (ae_of_all _ fun κ => mul_comm _ _)
        _ = pairDual es z x' := by rw [huW, he, hℓ]
        _ = _ := by
            rw [pairDual_apply]
            exact integral_congr_ae (ae_of_all _ fun κ => mul_comm _ _))
    _ _ ⟨w, h0, hw, rfl, rfl⟩ g⁻¹
  rw [hmc (continuous_of_mem_kFiniteFunctions (w : StdSpace n ds).2) huc,
    hmc (continuous_of_mem_kFiniteFunctions h0.2) hzc] at key
  have hwp := realStandardModule_le_principalSeries n ds (w : StdSpace n ds).2.1
  have hhp := realStandardModule_le_principalSeries n es h0.2.1
  rw [← integral_mul_inv_swap (isSignedPower ds) u.2.1 hwp g,
    ← integral_mul_inv_swap (isSignedPower es) z.2.1 hhp g]
  exact key

end Transfer

end RealLanglandsDominance

end Langlands.Archimedean

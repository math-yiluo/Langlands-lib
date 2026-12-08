import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.Archimedean.RealHilbertGlobalizationProof
import Langlands.Representation.Archimedean.RealLeviLanglandsQuotient
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealLeviParabolicIntegration
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof
import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.RealStandardModuleAdmissible

/-!
# The segment quotients `J(δ, a, a + k)` of `GL_N(ℝ)` as blocks

For a discrete series block `δ` of `GL_d(ℝ)`, `δ[a + k] × ⋯ × δ[a]` is isomorphic to a real
standard module in Langlands order. Its Langlands quotient is irreducible and admissible, has
a smooth Hilbert globalization, and so is isomorphic to a block of matrix coefficients. See the
paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV

/-! ### Quotients of `(𝔤, K)`-modules -/

section Quotient

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action of `K` on the quotient by a `K`-stable subspace. -/
def quotientRep (ρ : Representation ℂ K V) (R : Submodule ℂ V)
    (hR : ∀ (k : K), ∀ w ∈ R, ρ k w ∈ R) : Representation ℂ K (V ⧸ R) :=
  ρ.quotient R (fun k _ hw => hR k _ hw)

theorem quotientRep_mk (ρ : Representation ℂ K V) (R : Submodule ℂ V)
    (hR : ∀ (k : K), ∀ w ∈ R, ρ k w ∈ R) (k : K) (v : V) :
    quotientRep ρ R hR k (R.mkQ v) = R.mkQ (ρ k v) :=
  rfl

/-- The action of `L` on the quotient by an `L`-stable subspace. -/
def quotientLie (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (R : Submodule ℂ V)
    (hR : ∀ (X : L), ∀ w ∈ R, π X w ∈ R) : L →ₗ⁅ℂ⁆ Module.End ℂ (V ⧸ R) :=
  Langlands.Archimedean.quotientLieAction π R (fun X _ hw => hR X _ hw)

theorem quotientLie_mk (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (R : Submodule ℂ V)
    (hR : ∀ (X : L), ∀ w ∈ R, π X w ∈ R) (X : L) (v : V) :
    quotientLie π R hR X (R.mkQ v) = R.mkQ (π X v) :=
  rfl

/-- The quotient by a largest proper `(𝔤, K)`-submodule is irreducible. -/
theorem isIrreducibleGKModule_quotient (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (R : Submodule ℂ V)
    (hRK : ∀ (k : K), ∀ w ∈ R, ρ k w ∈ R) (hRL : ∀ (X : L), ∀ w ∈ R, π X w ∈ R)
    (hne : R ≠ ⊤)
    (hmax : ∀ W : Submodule ℂ V, (∀ (k : K), ∀ w ∈ W, ρ k w ∈ W) →
      (∀ (X : L), ∀ w ∈ W, π X w ∈ W) → W ≠ ⊤ → W ≤ R) :
    IsIrreducibleGKModule (quotientRep ρ R hRK) (quotientLie π R hRL) := by
  refine ⟨Submodule.Quotient.nontrivial_iff.mpr hne, fun W hWK hWL => ?_⟩
  have hmap : (W.comap R.mkQ).map R.mkQ = W :=
    Submodule.map_comap_eq_of_surjective R.mkQ_surjective W
  by_cases htop : W.comap R.mkQ = ⊤
  · right
    rw [← hmap, htop, Submodule.map_top, Submodule.range_mkQ]
  · left
    have hle : W.comap R.mkQ ≤ R :=
      hmax _ (fun k w hw => hWK k _ hw) (fun X w hw => hWL X _ hw) htop
    rw [← hmap, eq_bot_iff]
    calc (W.comap R.mkQ).map R.mkQ ≤ R.map R.mkQ := Submodule.map_mono hle
      _ = ⊥ := Submodule.mkQ_map_self R

end Quotient

/-! ### Blocks from irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-modules -/

/-- An irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module, `n > 0`, is isomorphic to the
`(𝔤, K)`-module of an irreducible admissible block: the block of matrix coefficients of its
smooth Hilbert globalization. -/
theorem exists_realBlock_of_irreducible {n : ℕ} (hn : 0 < n) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hgk : IsRealGKModule n ρ π) (hirr : IsIrreducibleGKModule ρ π)
    (hadm : IsAdmissibleGKModule ρ) :
    ∃ (J : Block ℝ n) (T : V →ₗ[ℂ] J.KFinite),
      T ∈ HarishChandraPair.coefficientIntertwiners ρ π J.gkRep J.gkLie ∧
        Function.Bijective T ∧ J.IsIrreducibleAdmissible := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨H, _, _, _, R, e, he⟩ := realHilbertGlobalization.{uV} r V ρ π hgk hirr hadm
  obtain ⟨J, T, hT, hbij⟩ := exists_block_of_isSmoothHilbertGlobalization R he
  exact ⟨J, T, hT, hbij, isIrreducibleGKModule_of_bijective hirr hT hbij,
    isAdmissibleGKModule_of_bijective hadm hT hbij⟩

/-! ### The segment quotients -/

/-- **MW's `J(δ, a, a + k)` for `GL_N(ℝ)`.** For an irreducible admissible discrete series
block `δ` of `GL_d(ℝ)`, `d > 0`, every `k ∈ ℕ` and every `a ∈ ℝ`, some block of
`GL_{(k + 1) d}(ℝ)` is irreducible and admissible and a quotient of
`δ[a + k] × ⋯ × δ[a]`. -/
theorem realSegmentQuotientExistence : SegmentQuotientExistenceFor ℝ realParameterSystem := by
  intro d hd δ hδ ⟨t, x₀, hpar, hdisc, _⟩ k a
  let s : Fin (repeatedShape k d hd (rfl : (k + 1) * d = (k + 1) * d)).length → ℂ :=
    fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)
  let x : Fin (repeatedShape k d hd (rfl : (k + 1) * d = (k + 1) * d)).length → RealBlock :=
    fun _ => x₀
  obtain ⟨ds, hds⟩ : ∃ ds, ds = LeviTensor.realTwistedList x s := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := LeviTensor.exists_realInducedEquiv
    (B := repeatedShape k d hd rfl) (fun _ => δ) s x (fun _ => hδ) (fun _ => hpar) ds hds
  have hrank : realRank ds = (k + 1) * d := by
    rw [hds]
    exact LeviTensor.realRank_twistedList x s fun _ => by
      rw [← Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton]
      exact hpar.1
  have hanti : Antitone fun c => (s c).re := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_le.mpr hij
    simp only [s, Complex.ofReal_re]
    linarith
  have hord : IsRealLanglandsOrdered ds := by
    rw [hds]
    exact LeviTensor.isRealLanglandsOrdered_twistedList x s (fun _ => hdisc.1) hanti
  obtain ⟨R, ⟨hRK, hRL⟩, hRne, hRmax⟩ :=
    realLeviLanglandsQuotient realLeviChartIntegrable realLeviParabolicIntegration
      realTemperedStandardIrreducible ((k + 1) * d) ds hrank hord
  have hirrQ := isIrreducibleGKModule_quotient (realStandardRep ((k + 1) * d) ds)
    (realStandardLie ((k + 1) * d) ds) R hRK hRL hRne
    (fun W hWK hWL hW => hRmax W ⟨hWK, hWL⟩ hW)
  let A : (realStandardRep ((k + 1) * d) ds).IntertwiningMap (quotientRep _ R hRK) :=
    { toLinearMap := R.mkQ
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  have hadmQ : IsAdmissibleGKModule (quotientRep _ R hRK) :=
    IsAdmissibleGKModule.of_surjective (realStandardAdmissible ((k + 1) * d) ds)
      (fun v => kFiniteRep_isFiniteVector _ _ v) (fun v ℓ => kFiniteRep_continuous _
        (fun _ hf => contMDiff_of_mem_realStandardModule hf) _ v ℓ) A
      R.mkQ_surjective
  have hgkQ : IsRealGKModule ((k + 1) * d) (quotientRep _ R hRK) (quotientLie _ R hRL) :=
    IsRealGKModule.of_surjective (isRealGKModule_realStandardModule ((k + 1) * d) ds) A
      R.mkQ_surjective fun X v => rfl
  obtain ⟨J, T, hT, hbij, hJ⟩ :=
    exists_realBlock_of_irreducible (Nat.mul_pos k.succ_pos hd) hgkQ hirrQ hadmQ
  obtain ⟨heK, heL⟩ :=
    HarishChandraPair.mem_coefficientIntertwiners.mp (LeviTensor.symm_mem_coefficientIntertwiners e he)
  obtain ⟨hTK, hTL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  refine ⟨J, hJ, T ∘ₗ R.mkQ ∘ₗ e.symm.toLinearMap,
    HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun g f => ?_, fun X f => ?_⟩,
    hbij.2.comp (R.mkQ_surjective.comp e.symm.surjective)⟩
  · simp only [LinearMap.comp_apply]
    rw [heK, ← quotientRep_mk _ R hRK, hTK]
  · simp only [LinearMap.comp_apply]
    rw [heL, ← quotientLie_mk _ R hRL, hTL]

end Langlands.NormalizedIntertwining.Archimedean

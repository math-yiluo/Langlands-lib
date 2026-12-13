import Langlands.Algebra.HarishChandra.CyclicLocalNilpotence
import Langlands.Representation.RealReductive.CyclicCompactCartanWeights
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.CompactCartanGeneralTranslation

/-! # Cartan involution normalized on a lowest weight vector -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w s

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra

set_option maxHeartbeats 600000 in
/-- On an irreducible lowest weight module the twist by the Cartan involution
admits an intertwining involution fixing the chosen lowest vector. -/
theorem exists_cartanInvolutionOn_of_lowestWeight
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} (hd : IsIrreducibleLieRepresentation d)
    {η : 𝔱 →ₗ[ℝ] ℂ} {f : V} (hf : f ≠ 0) (hη : f ∈ R.compactCartanWeightSpace d η)
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0) :
    ∃ J : Module.End ℂ V, R.IsCartanInvolutionOn d J ∧ J f = f := by
  let σ := d.comp R.complexLieCartan.toLieHom
  have hσ (X : L) : σ X = d (R.complexLieCartan X) := rfl
  have hirr : IsIrreducibleLieRepresentation σ := by
    refine ⟨hd.1, fun S hS => hd.2 S ?_⟩
    intro X x hx
    simpa only [hσ, R.complexLieCartan_involutive X] using hS (R.complexLieCartan X) x hx
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  obtain ⟨B, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let grade (i : Fin B.n) := -(α i X₀).im
  have hweight (i : Fin B.n) :
      realWeight B.w (-Complex.I • R.complexCartanOne X₀) i = (α i X₀).im := by
    simp [realWeight, hw, map_smul, R.complexCartanForm_one, Complex.mul_re]
  have hgrade : Monotone grade := by
    intro i j hij
    apply neg_le_neg
    simpa only [hweight] using B.antitone hij
  have hroot (i : Fin B.n) (hi : α i ≠ 0) : R.IsRoot 𝔱 (α i) := by
    refine ⟨hi, fun h => B.b.ne_zero i ?_⟩
    have hmem : B.b i ∈ R.rootSpace 𝔱 (α i) := hb i
    simpa [h] using hmem
  let H : L := Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (X₀ : R.lieAlgebra))
  have hbracket (i : Fin B.n) : ⁅H, B.b i⁆ = (grade i : ℂ) • B.b i := by
    have hre : (α i X₀).re = 0 := by
      by_cases hi : α i = 0
      · simp [hi]
      exact (compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hi)).1 X₀
    have hval : Complex.I * α i X₀ = (grade i : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, grade, hre]
    unfold H
    rw [smul_lie (R := ℂ) Complex.I ((1 : ℂ) ⊗ₜ[ℝ] (X₀ : R.lieAlgebra)) (B.b i),
      (R.mem_rootSpace 𝔱).mp (hb i) X₀, smul_smul, hval]
  have hfixed (X : 𝔱) : R.complexLieCartan ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) =
      (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) := by
    rw [R.complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp (h𝔱.2 X.2)]
  have hdf := R.mem_compactCartanWeightSpace.mp hη
  have hH : d H f = (Complex.I * η X₀) • f := by
    simp only [H, map_smul, LinearMap.smul_apply, hdf, smul_smul]
  have hH' : σ H f = (Complex.I * η X₀) • f := by
    rw [hσ, show R.complexLieCartan H = H by simp only [H, map_smul, hfixed], hH]
  have hscalar (i : Fin B.n) (hi : 0 ≤ grade i) :
      ∃ c : ℂ, d (B.b i) f = c • f ∧ σ (B.b i) f = c • f := by
    by_cases hz : α i = 0
    · obtain ⟨U, Z, he⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔱.1 (hz ▸ hb i)
      have hI : Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra) =
          Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      refine ⟨η U + Complex.I * η Z, ?_, ?_⟩ <;>
        simp only [hσ, he, hI, map_add, map_smul, hfixed, LinearMap.add_apply,
          LinearMap.smul_apply, hdf, add_smul, smul_smul]
    have hneg : -(α i) ∈ Δ := by
      rw [hΔX₀]
      have hα := compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hz)
      have hne : (α i X₀).im ≠ 0 := fun h => hX₀ _ (hroot i hz) (Complex.ext (hα.1 X₀) h)
      exact ⟨hα.2, by simpa [grade] using lt_of_le_of_ne hi (Ne.symm (neg_ne_zero.mpr hne))⟩
    have hmem : B.b i ∈ R.rootSpace 𝔱 (- -α i) := by rw [neg_neg]; exact hb i
    have htw : R.complexLieCartan (B.b i) ∈ R.rootSpace 𝔱 (- -α i) := by
      apply (R.mem_rootSpace 𝔱).mpr
      intro X
      have h := R.complexLieCartan.map_lie ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (B.b i)
      rw [(R.mem_rootSpace 𝔱).mp hmem X, map_smul, hfixed] at h
      exact h.symm
    exact ⟨0, by rw [hkill _ hneg _ hmem, zero_smul], by rw [hσ, hkill _ hneg _ htw, zero_smul]⟩
  obtain ⟨e, he, heq⟩ := exists_intertwiner_of_matching_highest_vectors d σ hd hirr
    f f hf hf H _ hH hH' B.b grade hgrade hbracket hscalar
  let S := LinearMap.ker (e.toLinearMap.comp e.toLinearMap - LinearMap.id)
  have hS (x : V) : x ∈ S ↔ e (e x) = x := by simp [S, sub_eq_zero]
  have htop : S = ⊤ := by
    refine (hd.2 S ?_).resolve_left ((Submodule.ne_bot_iff S).mpr ⟨f, (hS f).mpr (by rw [he, he]), hf⟩)
    intro X x hx
    rw [hS, heq, hσ, heq, hσ, R.complexLieCartan_involutive X, (hS x).mp hx]
  exact ⟨e.toLinearMap, ⟨fun x => (hS x).mp (htop ▸ Submodule.mem_top), heq⟩, he⟩

section Normalization

variable (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} (hd : IsIrreducibleLieRepresentation d)
  {η : 𝔱 →ₗ[ℝ] ℂ} {f : V} (hf : f ≠ 0) (hη : f ∈ R.compactCartanWeightSpace d η)
  (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0)

/-- The Cartan involution normalized to fix the lowest vector. -/
def lowestWeightCartanInvolution : Module.End ℂ V :=
  (R.exists_cartanInvolutionOn_of_lowestWeight h𝔱 hΔ hd hf hη hkill).choose

theorem lowestWeightCartanInvolution_spec :
    R.IsCartanInvolutionOn d (R.lowestWeightCartanInvolution h𝔱 hΔ hd hf hη hkill) ∧
      R.lowestWeightCartanInvolution h𝔱 hΔ hd hf hη hkill f = f :=
  (R.exists_cartanInvolutionOn_of_lowestWeight h𝔱 hΔ hd hf hη hkill).choose_spec

theorem lowestWeightCartanInvolution_unique {J : Module.End ℂ V}
    (hJ : R.IsCartanInvolutionOn d J) (hJf : J f = f) :
    J = R.lowestWeightCartanInvolution h𝔱 hΔ hd hf hη hkill := by
  let T := R.lowestWeightCartanInvolution h𝔱 hΔ hd hf hη hkill
  obtain ⟨hT, hTf⟩ := R.lowestWeightCartanInvolution_spec h𝔱 hΔ hd hf hη hkill
  let S := LinearMap.ker (J - T)
  have hS (x : V) : x ∈ S ↔ J x = T x := by simp [S, sub_eq_zero]
  have htop : S = ⊤ := by
    refine (hd.2 S ?_).resolve_left ((Submodule.ne_bot_iff S).mpr
      ⟨f, (hS f).mpr (hJf.trans hTf.symm), hf⟩)
    intro X x hx
    exact (hS _).mpr ((hJ.2 X x).trans
      ((congrArg (d (R.complexLieCartan X)) ((hS x).mp hx)).trans (hT.2 X x).symm))
  exact LinearMap.ext fun x => (hS x).mp (htop ▸ Submodule.mem_top)

end Normalization

variable (F : HilbertRepresentation.{v, s} G) [FiniteDimensional ℂ F.Space]

local notation "E" => harishChandraSpace R F.toFrechet

/-- The irreducibility of the finite factor on the Lie algebra follows from
cyclicity for each nonzero vector. -/
theorem finiteDimensional_isIrreducibleLieRepresentation [ConnectedSpace G]
    {ρ : Representation ℂ R.maximalCompact E} {d : L →ₗ⁅ℂ⁆ Module.End ℂ E}
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    {f : E} (hf : f ≠ 0) : IsIrreducibleLieRepresentation d := by
  refine ⟨⟨f, 0, hf⟩, fun S hS => or_iff_not_imp_left.mpr fun hne => ?_⟩
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff S).mp hne
  have h := cyclicLieSubmodule_le_of_stable d S (fun Y _ hy => hS Y _ hy) hx
  rw [R.finiteDimensionalCyclicLieSubmodule_eq_top hF hHC hx₀] at h
  exact top_unique h

/-- Translation with an irreducible finite-dimensional factor of lowest weight
`-mu` has the predicted lowest compact type, given the regular seed data. -/
theorem hasLowestCompactCartanHighestWeight_of_finite_translation [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam mu : 𝔱 →ₗ[ℝ] ℂ} (hmu : R.IsAnalyticallyIntegral 𝔱 mu) (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ E)
    {ρV : Representation ℂ R.maximalCompact V} {ρF : Representation ℂ R.maximalCompact E}
    (hVGK : R.IsGKModule ρV dV) (hadm : IsAdmissibleGKModule ρV)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + mu)) dV)
    (hχ : HasSpecifiedInfinitesimalCharacter R dV
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + mu)))
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    {f : E} (hf : f ≠ 0) (hη : f ∈ R.compactCartanWeightSpace dF (-mu))
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0) :
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam) (R.compactCartanTranslationLieAction h𝔱 hΔ lam dV dF) := by
  let : FiniteDimensional ℂ E := (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  obtain ⟨hs, hl⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight h𝔱 hΔ hη hkill
    (R.finiteDimensionalCyclicLieSubmodule_eq_top hF hHC hf)
  obtain ⟨hJ, hJf⟩ := R.lowestWeightCartanInvolution_spec h𝔱 hΔ
    (R.finiteDimensional_isIrreducibleLieRepresentation F hF hHC hf) hf hη hkill
  exact R.hasLowestCompactCartanHighestWeight_of_integral_translation h𝔱 hΔ hmu hdom hint hnd
    dV dF hVGK hHC.2.2 hadm hV hχ hs hf hl hkill hJ one_ne_zero (by rw [hJf, one_smul])

end Langlands.RealReductive.RealReductiveGroup

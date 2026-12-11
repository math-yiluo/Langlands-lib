import Langlands.Representation.RealReductive.CompactCartanBottomTranslation
import Langlands.Representation.RealReductive.HighestWeightTensorSpectrum

/-! # The compact Cartan translation spectrum from a Verma annihilator -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra
open scoped TensorProduct

universe u v w s

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The Verma annihilator at a compact Cartan parameter, with highest weight
given by subtracting the positive half sum. -/
def compactCartanVermaAnnihilator (Δ : Set W) (X₀ : 𝔱) (lam : W) :
    Ideal U :=
  RingHom.ker (highestWeightVermaAction H (-Complex.I • R.complexCartanOne X₀)
    (R.complexCartanForm (lam - rho Δ))).toRingHom

/-- Central generation of the Verma annihilator gives annihilator inclusion
in any module with the same scalar action of the center. -/
theorem compactCartanVermaAnnihilator_le_of_centralAction
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (X₀ : 𝔱) (lam : W)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hgen : R.compactCartanVermaAnnihilator Δ X₀ lam ≤ Ideal.span (Set.range fun z :
      R.envelopingCenter => (z : U) - algebraMap ℂ U (R.compactCartanCentralCharacter h𝔱 hΔ lam z)))
    (hact : ∀ z : R.envelopingCenter, UniversalEnvelopingAlgebra.lift ℂ dV (z : U) =
      R.compactCartanCentralCharacter h𝔱 hΔ lam z • 1) :
    R.compactCartanVermaAnnihilator Δ X₀ lam ≤ envelopingAnnihilator dV := by
  refine hgen.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨z, rfl⟩
  apply RingHom.mem_ker.mpr
  change UniversalEnvelopingAlgebra.lift ℂ dV
    ((z : U) - algebraMap ℂ U (R.compactCartanCentralCharacter h𝔱 hΔ lam z)) = 0
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hact, sub_self]

/-- The central character attached to the compact Cartan parameter is the
highest-weight character for an ordered basis in its positive chamber. -/
theorem compactCartanCentralCharacter_eq_highestWeightCharacter
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (S : SortedWeightBasis H (-Complex.I • R.complexCartanOne X₀))
    {α : Fin S.n → W}
    (hw : ∀ i, S.w i = R.complexCartanForm (α i))
    (hb : ∀ i, S.b i ∈ R.cartanRootSpace 𝔱 (α i)) (lam : W) :
    R.compactCartanCentralCharacter h𝔱 hΔ lam =
      S.highestWeightCharacter (R.isLieAbelian_complexCartan h𝔱.1)
        (R.complexCartanForm (lam - rho Δ)) := by
  have hpos i := (R.sortedWeightBasis_realWeight_pos_iff hΔX₀ S hw hb i).mp
  obtain ⟨-, -, M, _, _, dM, m, hm, hkill, hweight, -, hcentral⟩ :=
    R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam
  obtain ⟨hkill', hweight'⟩ := R.highestWeight_of_compactCartanParameter
    h𝔱 S hb hpos dM m hkill hweight
  apply AlgHom.ext
  intro z
  exact smul_left_injective ℂ hm ((hcentral z).symm.trans
    (S.lift_apply_eq_highestWeightCharacter_smul (R.isLieAbelian_complexCartan h𝔱.1)
      (R.complexCartanForm (lam - rho Δ)) dM m hkill' hweight' z))

/-- If the Verma annihilator of the seed parameter kills the first tensor
factor, positive root shifts of the bottom weight give all the possible
central characters in translation. -/
theorem hasPositiveRootShiftSpectrum_of_compactCartanVermaAnnihilator_le
    [FiniteDimensional ℂ F] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (lam μ : W) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hker : R.compactCartanVermaAnnihilator Δ X₀ (lam + μ) ≤ envelopingAnnihilator dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) :
    R.HasPositiveRootShiftSpectrum h𝔱 hΔ lam (tensorLieAction dV dF) := by
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  obtain ⟨I, _, b, wt, hwt⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hF.1
  let ν := R.complexCartanForm (lam + μ - rho Δ)
  let η (i : I) := R.complexCartanForm (wt i)
  have heigen (i : I) (Y : H) : dF Y (b i) = η i Y • b i := by
    let act := (LinearMap.applyₗ (R := ℂ) (b i)).comp
      (dF.toLinearMap.comp (H).incl.toLinearMap)
    let wtAct := (LinearMap.toSpanSingleton ℂ F (b i)).comp (η i)
    have he := R.complexCartan_ext (f := act) (g := wtAct) (fun Z => by
      change dF ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) (b i) =
        R.complexCartanForm (wt i) (R.complexCartanOne Z) • b i
      rw [R.complexCartanForm_one]
      exact (R.mem_compactCartanWeightSpace.mp (hwt i)) Z)
    exact LinearMap.congr_fun he Y
  intro γ hγ
  obtain ⟨i, hi⟩ := exists_eq_highestWeightCharacter_of_tensor_of_verma S
    (R.isLieAbelian_complexCartan h𝔱.1) ν dV dF hker b η heigen γ hγ
  have hne : R.compactCartanWeightSpace dF (wt i) ≠ ⊥ := fun h =>
    b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hwt i))
  obtain ⟨roots, hroots, hwt_eq⟩ := hF.2 (wt i) hne
  have hsum : ν + η i = R.complexCartanForm (lam + roots.sum - rho Δ) := by
    apply R.complexCartan_ext
    intro Y
    simp only [ν, η, LinearMap.add_apply, R.complexCartanForm_one, hwt_eq,
      LinearMap.sub_apply, LinearMap.neg_apply]
    abel
  refine ⟨roots, hroots, hi.trans ?_⟩
  rw [hsum, R.compactCartanCentralCharacter_eq_highestWeightCharacter
    h𝔱 hΔ hΔX₀ S hw hb]

end Langlands.RealReductive.RealReductiveGroup

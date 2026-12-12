import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.RealReductive.CompactCartanVermaSpectrum
import Langlands.Representation.RealReductive.HighestWeightTensorIdentity
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # The shifted tensor spectrum at a compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra LieModule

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

/-- Extension of a complex-valued real Cartan weight, linear in the weight. -/
def complexCartanLinearExtension : W →ₗ[ℂ] (H →ₗ[ℂ] ℂ) where
  toFun := R.complexCartanForm
  map_add' a b := R.complexCartan_ext (fun X => by
    simp only [R.complexCartanForm_one, LinearMap.add_apply])
  map_smul' c a := R.complexCartan_ext (fun X => by
    simp only [RingHom.id_apply, R.complexCartanForm_one, LinearMap.smul_apply])

/-- A compact Cartan weight vector also satisfies the eigenvalue equations on the complex Cartan. -/
theorem compactCartanWeightSpace_eq_lieHomWeightSpace (d : L →ₗ⁅ℂ⁆ Module.End ℂ F) (wt : W) :
    R.compactCartanWeightSpace d wt = lieHomWeightSpace d (R.complexCartanForm wt) := by
  ext v
  rw [R.mem_compactCartanWeightSpace, mem_lieHomWeightSpace]
  constructor
  · intro hv Y
    let act := (LinearMap.applyₗ (R := ℂ) v).comp (d.toLinearMap.comp (H).incl.toLinearMap)
    let val := (LinearMap.toSpanSingleton ℂ F v).comp (R.complexCartanForm wt)
    have he := R.complexCartan_ext (f := act) (g := val) (fun X => by
      change d (R.complexCartanOne X : L) v = R.complexCartanForm wt (R.complexCartanOne X) • v
      rw [R.coe_complexCartanOne, R.complexCartanForm_one]
      exact hv X)
    exact LinearMap.congr_fun he Y
  · intro hv X
    simpa only [R.coe_complexCartanOne, R.complexCartanForm_one] using hv (R.complexCartanOne X)

private theorem isRealRegular_of_sortedWeightBasis {X : H} (S : SortedWeightBasis H X) :
    IsRealRegular H X := by
  intro ψ hψ hspace hz
  obtain ⟨x, hx, hx₀⟩ := exists_ne_zero_of_weightSpace_ne_bot hspace
  have hre : S.b.repr x ≠ 0 := by simpa using hx₀
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hre
  have hw := weight_eq_of_basis_repr_ne_zero S.b S.w S.mem hx (Finsupp.mem_support_iff.mp hi)
  exact hψ (hw.symm.trans (S.zero i (by simpa only [realWeight, hw] using hz)).2)

/-- The tensor's occurring generalized central characters are obtained by positive-root
shifts of `lam` when the factors have parameter `lam + μ` and bottom weight `-μ`. -/
theorem hasPositiveRootShiftSpectrum_of_centralAction [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam μ : W) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)))
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) :
    R.HasPositiveRootShiftSpectrum h𝔱 hΔ lam (tensorLieAction dV dF) := by
  have hchamber := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hchamber
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let hC : IsSplitCartan H := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱.1
  let ν := R.complexCartanForm (lam + μ - rho Δ)
  have hν (z : R.envelopingCenter) (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v =
      S.highestWeightCharacter hC.isLieAbelian ν z • v := by
    have he : R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ) =
        S.highestWeightCharacter hC.isLieAbelian ν :=
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb _
    rw [hV z, he, Algebra.algebraMap_eq_smul_one]
    rfl
  obtain ⟨I, _, b, wt, hwt⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hF.1
  let η (i : I) := R.complexCartanForm (wt i)
  have heigen (i : I) (Y : H) : dF Y (b i) = η i Y • b i :=
    mem_lieHomWeightSpace.mp (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (wt i) ▸ hwt i) Y
  have hweyl := exists_perm_weightBasis b η heigen hC
  intro γ hγ
  obtain ⟨i, hi⟩ := exists_eq_highestWeightCharacter_of_tensor_of_centralAction S hC
    (R.isRealRegular_of_sortedWeightBasis S) dV dF ν hν b η heigen hweyl γ hγ
  have hne : R.compactCartanWeightSpace dF (wt i) ≠ ⊥ := fun h =>
    b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hwt i))
  obtain ⟨roots, hroots, hwt_eq⟩ := hF.2 (wt i) hne
  have hsum : ν + η i = R.complexCartanForm (lam + roots.sum - rho Δ) := by
    change R.complexCartanLinearExtension (lam + μ - rho Δ) + R.complexCartanLinearExtension (wt i) =
      R.complexCartanLinearExtension (lam + roots.sum - rho Δ)
    rw [← map_add, hwt_eq]
    congr 1
    abel
  refine ⟨roots, hroots, hi.trans ?_⟩
  rw [hsum, R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb]

end Langlands.RealReductive.RealReductiveGroup

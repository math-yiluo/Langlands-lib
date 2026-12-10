import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

/-! # The central character of a compact Cartan parameter -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra
open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "p" => R.compactPartInclusion 𝔱

/-- In the ordered root-space basis, positivity for the complex chamber element
agrees with positivity of the real root labels. -/
theorem sortedWeightBasis_realWeight_pos_iff {X₀ : 𝔱}
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (S : SortedWeightBasis H (-Complex.I • R.complexCartanOne X₀))
    {α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ}
    (hw : ∀ i, S.w i = R.complexCartanForm (α i))
    (hb : ∀ i, S.b i ∈ R.cartanRootSpace 𝔱 (α i)) (i : Fin S.n) :
    0 < realWeight S.w (-Complex.I • R.complexCartanOne X₀) i ↔ α i ∈ Δ := by
  change 0 < (S.w i (-Complex.I • R.complexCartanOne X₀)).re ↔ α i ∈ Δ
  rw [hw i, hΔX₀, show (R.complexCartanForm (α i) (-Complex.I • R.complexCartanOne X₀)).re =
      (α i X₀).im by simp [map_smul, R.complexCartanForm_one, Complex.mul_re]]
  constructor
  · intro hi
    refine ⟨⟨?_, ?_⟩, hi⟩
    · intro hz
      simp [hz] at hi
    · intro hz
      have hmem : S.b i ∈ R.rootSpace 𝔱 (α i) := hb i
      exact S.b.ne_zero i (by simpa [hz] using hmem)
  · exact fun hi => hi.2

/-- The compact-part conditions on a witness of the parameter give the highest-weight
conditions for the complex Cartan. -/
theorem highestWeight_of_compactCartanParameter (h𝔱 : R.IsCompactCartan 𝔱)
    {X₀ : 𝔱} (S : SortedWeightBasis H (-Complex.I • R.complexCartanOne X₀))
    {α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ} (hb : ∀ i, S.b i ∈ R.cartanRootSpace 𝔱 (α i))
    (hpos : ∀ i, 0 < realWeight S.w (-Complex.I • R.complexCartanOne X₀) i → α i ∈ Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V)
    (hkill : ∀ β ∈ (fun α : 𝔱 →ₗ[ℝ] ℂ => α.comp p) '' Δ,
      ∀ Y ∈ R.rootSpace (𝔱 ⊓ R.realKAlgebra) β, π Y w = 0)
    (hweight : ∀ Z : (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra),
      π ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) w =
        ((lam.comp p) Z - rho ((fun α : 𝔱 →ₗ[ℝ] ℂ => α.comp p) '' Δ) Z) • w) :
    (∀ y ∈ positiveRootSubmodule H (-Complex.I • R.complexCartanOne X₀), π y w = 0) ∧
      ∀ Y : H, π (Y : R.complexLieAlgebra) w = R.complexCartanForm (lam - rho Δ) Y • w := by
  let q : 𝔱 →ₗ[ℝ] (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) :=
    (LieSubalgebra.inclusion (le_inf le_rfl h𝔱.2)).toLinearMap
  let act := LinearMap.applyₗ (R := ℂ) w ∘ₗ π.toLinearMap
  constructor
  · rw [positiveRootSubmodule_eq_span S.b S.w S.mem]
    have hspan : Submodule.span ℂ
        (S.b '' {i | 0 < realWeight S.w (-Complex.I • R.complexCartanOne X₀) i}) ≤
        act.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply hkill ((α i).comp p) ⟨α i, hpos i hi, rfl⟩
      exact (R.mem_rootSpace _).mpr fun Z => (R.mem_cartanRootSpace 𝔱).mp (hb i) (p Z)
    exact fun y hy => LinearMap.mem_ker.mp (hspan hy)
  · intro Y
    let ν := R.complexCartanForm (lam - rho Δ)
    have he := R.complexCartan_ext (f := act ∘ₗ (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
      (g := (LinearMap.toSpanSingleton ℂ V w).comp ν) ?_
    · exact LinearMap.congr_fun he Y
    · intro Z
      change π (R.complexCartanOne Z : R.complexLieAlgebra) w = ν (R.complexCartanOne Z) • w
      rw [R.coe_complexCartanOne, R.complexCartanForm_one]
      have h := hweight (q Z)
      rw [rho_image_comp_of_surjective p (fun x => ⟨q x, rfl⟩) Δ] at h
      exact h

private theorem exists_unique_compactCartanCentralCharacter (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, ∀ ψ : R.envelopingCenter → ℂ,
      R.IsInfinitesimalCharacterOfParameter 𝔱 ((fun α => α.comp p) '' Δ) (lam.comp p) 0 ψ
        ↔ ψ = ⇑χ := by
  have ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let hab := R.isLieAbelian_complexCartan h𝔱.1
  let ν := R.complexCartanForm (lam - rho Δ)
  let χ : R.envelopingCenter →ₐ[ℂ] ℂ := S.highestWeightCharacter hab ν
  have hpos i := (R.sortedWeightBasis_realWeight_pos_iff hΔX₀ S hw hb i).mp
  have hunique (ψ : R.envelopingCenter → ℂ)
      (hψ : R.IsInfinitesimalCharacterOfParameter 𝔱
        ((fun α => α.comp p) '' Δ) (lam.comp p) 0 ψ) : ψ = ⇑χ := by
    obtain ⟨-, -, V, _, _, π, w, hne, hkill, hweight, -, hcentral⟩ := hψ
    obtain ⟨hkill', hweight'⟩ := R.highestWeight_of_compactCartanParameter
      h𝔱 S hb hpos π w hkill hweight
    funext z
    exact smul_left_injective ℂ hne ((hcentral z).symm.trans
      (S.lift_apply_eq_highestWeightCharacter_smul hab ν π w hkill' hweight' z))
  obtain ⟨ψ, hψ⟩ := R.exists_infinitesimalCharacterOfCompactCartanParameter h𝔱 hΔ lam
  rw [hunique ψ hψ] at hψ
  exact ⟨χ, fun ψ => ⟨hunique ψ, fun h => h ▸ hψ⟩⟩

/-- The center algebra homomorphism of a parameter on the compact Cartan. -/
def compactCartanCentralCharacter (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) : R.envelopingCenter →ₐ[ℂ] ℂ :=
  (R.exists_unique_compactCartanCentralCharacter h𝔱 hΔ lam).choose

/-- The parameter condition characterizes the central character pointwise. -/
theorem isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (χ : R.envelopingCenter → ℂ) :
    R.IsInfinitesimalCharacterOfParameter 𝔱 ((fun α => α.comp p) '' Δ) (lam.comp p) 0 χ ↔
      χ = ⇑(R.compactCartanCentralCharacter h𝔱 hΔ lam) :=
  (R.exists_unique_compactCartanCentralCharacter h𝔱 hΔ lam).choose_spec χ

/-- The bundled character has a highest-weight witness for the compact Cartan parameter. -/
theorem isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.IsInfinitesimalCharacterOfParameter 𝔱 ((fun α => α.comp p) '' Δ) (lam.comp p) 0
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) :=
  (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter h𝔱 hΔ lam _).mpr rfl

end Langlands.RealReductive.RealReductiveGroup

import Langlands.Shimura.PEL.HarrisCMAutomorphicCharacterSemisimpleStatement
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicPeterssonForm
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicCharacterAdmissible
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelTowerAdmissible
import Langlands.Shimura.Unitary.SimilitudeAutomorphicIrreducibleComponent
import Langlands.Shimura.CompactOpenNormalRefinement
import Langlands.Representation.Smooth.SimilitudeFormSemisimple

/-!
# Semisimplicity of Harris automorphic forms with a positive real central character

For a division algebra, the finite-adelic group `G(𝔸_f)` acts semisimply on the automorphic forms
of the Harris similitude group on which the positive real scalars act through a fixed character
`χ` (`cmHarrisAutomorphicCharacterSemisimple`). The proof applies the criterion
`Langlands.SimilitudeFormSemisimple.isSemisimpleRepresentation_of_similitudeForm` to the Petersson
form over the compact quotient `G(ℚ) \ G(𝔸)¹`, the levels `inverseOpposite U` of the sufficiently
small levels `U`, and the kernels of `p(T)` for monic polynomials `p` and a Casimir-adapted sum
of squares `T`.

See `HarrisCMAutomorphicCharacterSemisimpleProof.md`.
-/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution KottwitzReal

/- With this module's imports, the instance argument `Nontrivial E` hidden in
`[IsQuadraticExtension E F]` would otherwise be found through regular local rings. Preferring
`Field.instIsLocalRing` elaborates the binders below exactly as in
`HarrisCMAutomorphicCharacterSemisimpleStatement`, so the main theorem's type is literally the
statement. -/
attribute [local instance high] Field.instIsLocalRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

omit [IsCMField F] [IsScalarTower E F A] in
/-- Any two levels `inverseOpposite U`, `inverseOpposite V` of sufficiently small levels contain
a third one, normalized by the first. -/
theorem exists_smallCMLevel_inverseOpposite_normal (U V : SmallCMLevel D) :
    ∃ W : SmallCMLevel D,
      (inverseOpposite W.obj).subgroup ≤
          (inverseOpposite U.obj).subgroup ⊓ (inverseOpposite V.obj).subgroup ∧
        ∀ k ∈ (inverseOpposite U.obj).subgroup, ∀ x ∈ (inverseOpposite W.obj).subgroup,
          k * x * k⁻¹ ∈ (inverseOpposite W.obj).subgroup := by
  let R := CompactOpenLevel.normalRefinement U.obj V.obj
  let W : SmallCMLevel D := ⟨R.level, U.property.mono R.le_coarse⟩
  have hnormal := (Subgroup.normal_subgroupOf_iff R.le_coarse).mp R.normal_coarse
  refine ⟨W, fun g hg => ⟨R.le_coarse hg, R.le_fine hg⟩, fun k hk x hx => ?_⟩
  have h := hnormal (MulOpposite.op x⁻¹) (MulOpposite.op k⁻¹) hx hk
  change MulOpposite.op (k * x * k⁻¹)⁻¹ ∈ R.level.subgroup
  have he : MulOpposite.op (k * x * k⁻¹)⁻¹ =
      MulOpposite.op k⁻¹ * MulOpposite.op x⁻¹ * (MulOpposite.op k⁻¹)⁻¹ := by
    apply MulOpposite.unop_injective
    simp only [mul_inv_rev, inv_inv, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_inv, mul_assoc]
  rw [he]
  exact h

omit [IsCMField F] [Module.Finite ℚ A] in
/-- **Semisimplicity of automorphic forms with a positive real central character.** For a
division algebra and every character `χ` of the positive real scalars, the finite-adelic group
acts semisimply on the automorphic forms on which the positive real scalars act through `χ`.
The statement does not take `[IsCMField F]` or `[Module.Finite ℚ A]` as arguments. Both follow
from the data: `F` is a totally complex quadratic extension of the totally real field `E`
(`IsCMField.ofCMExtension`), and `A` is finite over `ℚ` (`CentralSimpleUnitaryData.finite_rat`). -/
theorem cmHarrisAutomorphicCharacterSemisimple :
    CMHarrisAutomorphicCharacterSemisimpleStatement D C := by
  have : IsCMField F := IsCMField.ofCMExtension E F
  have : Module.Finite ℚ A := D.finite_rat
  intro hdiv χ
  have := compactSpace_cmHarrisAdelicNormOneQuotient D C hdiv
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨m, Y, J, hspan, hJ, hcenter⟩ := D.exists_harrisNormOneAdaptedCasimir C hn
  have hYker (i : Fin m) : Y i ∈ LinearMap.ker
      ((D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real) :=
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  let X : Fin m → LinearMap.ker
      ((D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real) :=
    fun i => ⟨Y i, hYker i⟩
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply Submodule.map_injective_of_injective (LinearMap.ker _).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let 𝒦 : Set (Subgroup D.rationalInvolution.FiniteAdelicPoints) :=
    Set.range fun U : SmallCMLevel D => (inverseOpposite U.obj).subgroup
  have hfix : ∀ v : D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ,
      ∃ K ∈ 𝒦, v ∈ fixedVectors
        (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ) K := by
    intro v
    obtain ⟨K, hKopen, hK⟩ := D.exists_isOpen_automorphicFiniteAction_eq C v.1
    obtain ⟨U, hU⟩ := SmallLevelGaloisTower.exists_inverseOpposite_le K hKopen
    refine ⟨_, ⟨U, rfl⟩, fun u => Subtype.ext (hK u.1 (hU u.2))⟩
  have hrefine : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, ∃ K'' ∈ 𝒦, K'' ≤ K ⊓ K' ∧
      ∀ k ∈ K, ∀ x ∈ K'', k * x * k⁻¹ ∈ K'' := by
    rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
    obtain ⟨W, hW, hWn⟩ := exists_smallCMLevel_inverseOpposite_normal D U V
    exact ⟨_, ⟨W, rfl⟩, hW, hWn⟩
  refine Langlands.SimilitudeFormSemisimple.isSemisimpleRepresentation_of_similitudeForm
    (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ)
    (cmHarrisPeterssonForm D C χ) (cmHarrisPeterssonForm_definite D C χ)
    (fun g v w => ⟨_, cmHarrisPeterssonForm_finiteAction D C χ g v w⟩) 𝒦 hfix hrefine
    (M := fun p : {p : Polynomial ℂ // p.Monic} => cmHarrisCharacterSquareSumKernel D C χ X p.1)
    ?_ ?_ ?_
  · intro p g v hv
    exact cmHarrisCharacterSquareSumKernel_finiteAction_mem D C χ X p.1 g v hv
  · intro v
    obtain ⟨p, hp, hpv⟩ := exists_monic_aeval_cmHarrisCharacterSquareSum D C χ X J hJ hcenter v
    exact ⟨⟨p, hp⟩, hpv⟩
  · rintro p _ ⟨U, rfl⟩
    exact finiteDimensional_cmHarrisCharacterSquareSumKernel_fixed D C χ X hdiv hX p.1 p.2 U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzRegularStatement
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-! # Matsushima's formula on the Harris CM tower and the vanishing outside the middle degree

For a coefficient system of regular highest weight, the `λ`-adic cohomology
`H^i(S_U ×_F F̄, W)_λ` of a level of the Library's CM Shimura varieties of Harris's signature
vanishes outside the middle degree `n - 1` (Kottwitz 1992, printed p. 658, proves the
vanishing outside `dim S_K` for his unitary similitude groups; for Harris's signature, with the
single noncompact factor `U(n - 1, 1)`, `dim S_K = n - 1`). This file states
the comparison input of that vanishing, from Matsushima's formula and the comparison of the
`λ`-adic cohomology with the cohomology of the complex points: a nonzero
`H^i(S_U ×_F F̄, W)_λ` produces an irreducible unitarizable `(𝔤, K)`-module of `SU(n - 1, 1)`
whose relative Lie algebra cohomology in degree `i` with an irreducible coefficient system of
regular highest weight is nonzero. It proves that this input and the theorem of Vogan and
Zuckerman for regular coefficients (`Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement`)
give the vanishing of `H^i(S_U ×_F F̄, W)_λ` for `i ≠ n - 1`, and that this vanishing gives the
published `CMHarrisKottwitzRegularVanishingStatement` on the Hecke multiplicity spaces. See
`HarrisTaylorCMKottwitzMatsushimaStatement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Archimedean (specialUnitaryCompact specialUnitaryCompactLie
  IsSpecialUnitaryGKModule IsIrreducibleGKModule IsAdmissibleGKModule
  IsSpecialUnitaryUnitarizable IsIrreducibleLieRepresentation HasRegularHighestWeight
  relativeLieAlgebraCohomology lieTensorRepresentation)
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- `H^i(S_U ×_F F̄, W)_λ`. -/
local notation "levelCohomology(" i ")" => cmHarrisLambdaCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i

/-- **Matsushima's formula and the comparison with the complex points** on the Library's CM
Shimura varieties of Harris's signature (Kottwitz 1992, printed pp. 655 and 658; Matsushima's
formula as in Borel–Wallach, VII.5.2), reduced from the similitude group to `SU(n - 1, 1)`.
The hypotheses are those of the published `CMHarrisKottwitzRegularVanishingStatement` that do
not involve `π_f`: `A` is a division algebra, `n ≥ 3` or `E ≠ ℚ` at the level of real places,
and the coefficient representation `ρ` is absolutely irreducible of regular highest weight. If
the `λ`-adic cohomology `H^i(S_U ×_F F̄, W)_λ` of the level `U` is nonzero, there are an
irreducible admissible unitarizable `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module `(ρ_K, π)` and an
irreducible finite-dimensional representation `σ` of `𝔰𝔩_n(ℂ)` of regular highest weight
such that the relative Lie algebra cohomology `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F)` is nonzero.

The route: by the comparison theorem and a field isomorphism `\bar K_λ ≅ ℂ`,
`H^i(S_U ×_F F̄, W)_λ ⊗ \bar K_λ ≅ H^i(S_U(ℂ), W_ℂ)`. The derived group of `G(ℝ)` is the
product of `SU(n - 1, 1)` at the distinguished place and compact groups `SU(n)`, and `K_∞`
contains the centre `Z(ℝ)` and the compact factors, so `𝔤/𝔨_∞ = 𝔰𝔩_n(ℂ)/𝔨` is the noncompact
part `𝔭` of `𝔰𝔲(n - 1, 1)`, on which `Z(ℝ)` acts trivially. Since `A` is a division algebra,
`S_U` is compact, and Matsushima's formula writes `H^i(S_U(ℂ), W_ℂ)` as a finite sum of terms
`m(π) · π_f^U ⊗ H^i(𝔤, K_∞; π_∞ ⊗ W_ℂ)` over automorphic representations `π = π_f ⊗ π_∞`, with
`m(π)` the multiplicity of `π` in the automorphic forms transforming under `Z(𝔸)` by its own
central character `χ_π`; these characters vary with `π`. A nonzero `K_∞`-equivariant cochain
forces the restriction of `χ_π` to `Z(ℝ)` to be the inverse of the central character of `W_ℂ`,
which need not be unitary; `π_∞` is essentially unitary (a twist of a unitary representation by
a real power of the absolute value of the similitude factor, trivial on the derived group), so
its restriction to `SU(n - 1, 1)` is a finite sum of irreducible unitary representations, with
Harish-Chandra modules `X_j`. A nonzero class makes the Casimir operator of `𝔰𝔩_n(ℂ)` act by the same scalar
on `π_∞`, hence on each `X_j`, and on the factor `F` of `W_ℂ` at the distinguished place
(Wigner's lemma). Restriction of cochains to `𝔰𝔩_n(ℂ)` embeds the `(𝔤, K_∞)`-complex into a
sum of copies of the complexes `Hom_𝔨(Λ^• 𝔭, X_j ⊗ F)` compatibly with the differentials;
these differentials vanish (Vogan–Zuckerman, Proposition 5.4(c)), hence so do those of the
`(𝔤, K_∞)`-complex, and the nonzero class gives a nonzero element of some
`Hom_𝔨(Λ^i 𝔭, X_j ⊗ F) = H^i(𝔰𝔩_n(ℂ), 𝔨; X_j ⊗ F)`, where `F` has regular highest weight.
The statement is not proved here. -/
def CMHarrisLambdaCohomologyMatsushimaStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (_hreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ),
    Nontrivial (levelCohomology(i)).V →
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
      (ρK : Representation ℂ (specialUnitaryCompact n (n - 1)) X)
      (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X)
      (Fc : Type) (_ : AddCommGroup Fc) (_ : Module ℂ Fc) (_ : FiniteDimensional ℂ Fc)
      (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Fc),
      IsSpecialUnitaryGKModule n (n - 1) ρK π ∧ IsIrreducibleGKModule ρK π ∧
        IsAdmissibleGKModule ρK ∧ IsSpecialUnitaryUnitarizable n (n - 1) ρK π ∧
        IsIrreducibleLieRepresentation σ ∧ HasRegularHighestWeight n σ ∧
        Nontrivial (relativeLieAlgebraCohomology (lieTensorRepresentation π σ)
          (specialUnitaryCompactLie n (n - 1)) i)

/-- The vanishing of the `λ`-adic cohomology outside the middle degree (Kottwitz 1992, printed
p. 658, for Harris's signature, where `dim S_K = n - 1`): under the hypotheses of `CMHarrisLambdaCohomologyMatsushimaStatement`,
`H^i(S_U ×_F F̄, W)_λ = 0` for every degree `i ≠ n - 1`. -/
def CMHarrisLambdaCohomologyRegularVanishingStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (_hreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ), i ≠ n - 1 →
    Subsingleton (levelCohomology(i)).V

/-- `(n - 1) (n - (n - 1)) = n - 1`: the degree `p q` of Vogan and Zuckerman for
`SU(n - 1, 1)` is the middle degree. -/
theorem pred_mul_sub_pred (n : ℕ) : (n - 1) * (n - (n - 1)) = n - 1 := by
  rcases n with _ | m
  · rfl
  · simp

/-- Vogan–Zuckerman for regular coefficients and Matsushima's formula give the vanishing of
`H^i(S_U ×_F F̄, W)_λ` outside the middle degree: a nonzero `H^i` would give a nonzero relative
cohomology of `SU(n - 1, 1)` in degree `i ≠ (n - 1) · 1`. -/
theorem cmHarrisLambdaCohomologyRegularVanishing_of_matsushima
    (hVZ : Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement)
    (hM : CMHarrisLambdaCohomologyMatsushimaStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisLambdaCohomologyRegularVanishingStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn hρ hreg ℓ _ _ lam i hi
  rw [← not_nontrivial_iff_subsingleton]
  intro hnt
  obtain ⟨X, _, _, ρK, π, Fc, _, _, _, σ, hgk, hirr, hadm, hunit, hσ, hσreg, hcoh⟩ :=
    @hM hdiv hn hρ hreg ℓ _ _ lam i hnt
  have hsub := hVZ n (n - 1) (Nat.sub_le n 1) ρK π hgk hirr hadm hunit σ hσ hσreg i
    (by rwa [pred_mul_sub_pred])
  exact not_nontrivial_iff_subsingleton.mpr hsub hcoh

set_option hygiene false in
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

/-- The vanishing of `H^i(S_U ×_F F̄, W)_λ` outside the middle degree gives the published
`CMHarrisKottwitzRegularVanishingStatement`: under the fixed-vector comparison in degree `i`,
the vectors of `H^i(S, W)_λ` fixed by the level of `U` are `H^i(S_U ×_F F̄, W)_λ`
(`cmHarrisLambdaTowerExtendScalarsFixedVectorsIso`), so the Hecke multiplicity space
`Hom_{H(U)}(π_f^U, H^i(S, W)_λ^U)` is a space of maps into `0`. -/
theorem cmHarrisKottwitzRegularVanishing_of_lambdaCohomologyVanishing
    (hvan : CMHarrisLambdaCohomologyRegularVanishingStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzRegularVanishingStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn hρ hreg V _ _ πf hadm hirr ℓ _ _ lam i hi hfix
  have hlev : Subsingleton (levelCohomology(i)).V := @hvan hdiv hn hρ hreg ℓ _ _ lam i hi
  let e := cmHarrisLambdaTowerExtendScalarsFixedVectorsIso.{wS, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
    hRigid lam i (FiniteCompletion K lam.1) hfix U
  let e₀ := ((Action.forget _ _).mapIso e).toLinearEquiv
  have hbase : Subsingleton (FiniteCompletion K lam.1 ⊗[FiniteCompletion K lam.1]
      (levelCohomology(i)).V) := inferInstance
  have hfixed := @Equiv.subsingleton _ _ e₀.symm.toEquiv hbase
  change Subsingleton (_ →ₗ[_] _)
  exact ⟨fun f g => LinearMap.ext fun x => @Subsingleton.elim _ hfixed _ _⟩

/-- Vogan–Zuckerman for regular coefficients and Matsushima's formula give the published
`CMHarrisKottwitzRegularVanishingStatement`. -/
theorem cmHarrisKottwitzRegularVanishing_of_matsushima
    (hVZ : Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement)
    (hM : CMHarrisLambdaCohomologyMatsushimaStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzRegularVanishingStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U :=
  cmHarrisKottwitzRegularVanishing_of_lambdaCohomologyVanishing D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
    (cmHarrisLambdaCohomologyRegularVanishing_of_matsushima D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U hVZ hM)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzMatsushimaStatement
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.AlgebraicGeometry.PointTopology.SchemePoints

/-! # Inputs of the Matsushima comparison on the Harris CM tower

`CMHarrisLambdaCohomologyMatsushimaStatement` passes from a nonzero `λ`-adic cohomology
`H^i(S_U ×_F F̄, W)_λ` of a level of the Library's CM Shimura varieties of Harris's signature to
a nonzero relative Lie algebra cohomology of `SU(n - 1, 1)`. This file states the four inputs of
that passage on the actual objects of the Library and proves that they give the statement
(`cmHarrisLambdaCohomologyMatsushima_of_inputs`):

* `CMHarrisComplexUniformizationStatement`: the complex points `X_V(ℂ)` of the geometric levels
  are homeomorphic to `I × Sh_V(ℂ)` for a finite nonempty `I`, with
  `Sh_V(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / V`, compatibly with the level maps (Harris–Taylor 2001,
  §III.1, printed pp. 91–92; compare Kottwitz 1992 (JAMS), §8, at levels with fixed
  `p`-component);
* `CMHarrisLambdaBettiComparisonStatement`: for such a uniformization,
  `H^i(S_U ×_F F̄, W)_λ ≅ K_λ ⊗_K (I → H^i(Sh_U(ℂ), 𝒲))` (Artin's comparison theorem);
* `CMHarrisBettiMatsushimaStatement`: a nonzero `H^i(Sh_U(ℂ), 𝒲)` gives an irreducible
  admissible essentially unitarizable `(𝔤, K_∞)`-module `π` with
  `H^i(𝔤, K_∞; π ⊗ W_ℂ) ≠ 0` (Matsushima's formula, as Kottwitz uses it in 1992 (Inventiones),
  printed p. 655);
* `CMHarrisMatsushimaRealReductionStatement`: such a nonzero `(𝔤, K_∞)`-cohomology gives the
  nonzero relative cohomology of `SU(n - 1, 1)` of the conclusion of
  `CMHarrisLambdaCohomologyMatsushimaStatement` (Wigner's lemma; Vogan–Zuckerman 1984,
  Proposition 5.4).

This file states the four inputs and does not prove them. See
`HarrisTaylorCMMatsushimaInputs.md`.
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
open Langlands.AlgebraicGeometry.PointTopology (RingPoint schemePointTopology)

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
  [Module.Finite ℚ A]

/-! ## Levels -/

/-- The level functor from the small CM levels to the compact open levels of `G(𝔸_f)`: a level
`U` (a subgroup of `G(𝔸_f)ᵐᵒᵖ`) goes to the subgroup `{g | gᵒᵖ⁻¹ ∈ U}` of `G(𝔸_f)`
(`CompactOpenLevel.inverseOpposite`), and an arrow with element `aᵒᵖ` goes to the arrow with
element `a⁻¹`. -/
def cmHarrisInverseOppositeLevel :
    SmallCMLevel D ⥤ CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints where
  obj V := CompactOpenLevel.inverseOpposite V.obj
  map {V V'} f := ⟨(MulOpposite.unop f.hom.element)⁻¹, fun k hk => by
    have := f.hom.respects (MulOpposite.op k⁻¹) hk
    rw [mem_inverseOpposite]
    convert this using 2
    apply MulOpposite.unop_injective
    simp [mul_assoc]⟩
  map_id V := by
    apply CompactOpenLevel.Arrow.ext
    simp
  map_comp f g := by
    apply CompactOpenLevel.Arrow.ext
    simp [mul_inv_rev]

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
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

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

/-! ## The complex points of the geometric levels -/

/-- For an embedding `φ : F̄ → ℂ`, the complex points `X_V(ℂ)` of the geometric level
`X̄_V = X_V ×_F F̄`: the morphisms `Spec ℂ → X̄_V` over `F̄`, with `ℂ` an `F̄`-algebra through
`φ`. -/
abbrev cmHarrisSchemeComplexPoints (φ : AlgebraicClosure F →+* ℂ) (V : SmallCMLevel D) :
    Type :=
  letI : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  RingPoint (AlgebraicClosure F) ((geometricOver).obj V) ℂ

/-- The complex topology on `X_V(ℂ)`: the Library's `schemePointTopology`, coinduced from the
topologies of the complex points of the affine open subschemes. -/
@[instance_reducible]
def cmHarrisSchemeComplexTopology (φ : AlgebraicClosure F →+* ℂ) (V : SmallCMLevel D) :
    TopologicalSpace (cmHarrisSchemeComplexPoints D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V) :=
  letI : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  schemePointTopology (AlgebraicClosure F) ((geometricOver).obj V) ℂ

/-- The map `X_V(ℂ) → X_{V'}(ℂ)` of complex points induced by the level map of an arrow
`V ⟶ V'`. -/
def cmHarrisSchemeComplexMap (φ : AlgebraicClosure F →+* ℂ) {V V' : SmallCMLevel D}
    (f : V ⟶ V') :
    cmHarrisSchemeComplexPoints D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ V →
      cmHarrisSchemeComplexPoints D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ V' :=
  fun p => p ≫ (geometricOver).map f

/-- A complex uniformization of the Harris CM tower (Harris–Taylor 2001, §III.1, printed
pp. 91–92; compare Kottwitz 1992 (JAMS), §8): an embedding `φ : F̄ → ℂ` extending the embedding of `F` at
the distinguished real place, a finite nonempty index set `I`, and homeomorphisms
`X_V(ℂ) ≅ I × Sh_V(ℂ)` for every small level `V`, with `Sh_V(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / V`,
compatible with the level maps: the level map of an arrow `V ⟶ V'` corresponds to the
identity on `I` times the map of the Library's tower `C.tower`. -/
structure CMHarrisComplexUniformization where
  /-- The embedding `F̄ → ℂ`. -/
  embedding : AlgebraicClosure F →+* ℂ
  /-- On `F`, the embedding is the embedding of the CM type at the distinguished real place. -/
  embedding_comp : embedding.comp (algebraMap F (AlgebraicClosure F)) =
    harrisCMSection E (algebraMap L F) τ₀ C.distinguished
  /-- The index set of the copies (classically, `ker¹(ℚ, G)`). -/
  index : Type
  /-- The index set is finite. -/
  finite_index : Finite index
  /-- The index set is nonempty. -/
  nonempty_index : Nonempty index
  /-- The homeomorphism `X_V(ℂ) ≅ I × Sh_V(ℂ)`. -/
  homeomorph (V : SmallCMLevel D) :
    @Homeomorph (cmHarrisSchemeComplexPoints D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q embedding V)
      (index × cmHarrisComplexPoints D C V)
      (cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q embedding V)
      (@instTopologicalSpaceProd index (cmHarrisComplexPoints D C V) ⊥ _)
  /-- Compatibility with the level maps. -/
  homeomorph_map {V V' : SmallCMLevel D} (f : V ⟶ V')
    (p : cmHarrisSchemeComplexPoints D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q embedding V) :
    homeomorph V' (cmHarrisSchemeComplexMap D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q embedding f p) =
      Prod.map id (C.tower.map ((cmHarrisInverseOppositeLevel D).map f)) (homeomorph V p)

/-- **Complex uniformization** of the Harris CM tower (Harris–Taylor 2001, §III.1, printed
p. 92): a complex uniformization `CMHarrisComplexUniformization` exists. -/
def CMHarrisComplexUniformizationStatement : Prop :=
  Nonempty (CMHarrisComplexUniformization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)

variable {K : Type} [Field K] [NumberField K]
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

/-! ## The comparison theorem -/

/-- **Comparison of the `λ`-adic and the Betti cohomology** (Artin's comparison theorem, SGA 4,
Exposé XVI, Théorème 4.1; Milne 1980, Chapter III, Theorem 3.12): for a complex uniformization
`X_U(ℂ) ≅ I × Sh_U(ℂ)` of the tower and a division algebra `A`,
`H^i(S_U ×_F F̄, W)_λ ≅ K_λ ⊗_K (I → H^i(Sh_U(ℂ), 𝒲))` as `K_λ`-vector spaces, where `𝒲` is
the sheaf attached to `W` (`cmHarrisLocalSystem`). -/
def CMHarrisLambdaBettiComparisonStatement : Prop :=
  ∀ (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ),
    Nonempty ((levelCohomology(i)).V ≃ₗ[FiniteCompletion K lam.1]
      FiniteCompletion K lam.1 ⊗[K] (u.index → cmHarrisBettiCohomology D C ρ U i))

/-! ## Matsushima's formula -/

open Langlands.Shimura (harrisKInfinity HarrisLieAlgebra harrisPair
  IsHarrisEssentiallyUnitarizable IsHarrisDifferential harrisTensorCohomology)

open scoped Classical in
/-- **Matsushima's formula**, in the form of its nonvanishing consequence (Borel–Wallach,
Chapter VII, 5.2; Kottwitz 1992, printed p. 655): for finite-dimensional `W`, a division
algebra `A` and an embedding `K → ℂ`, if `H^i(Sh_U(ℂ), 𝒲)` is nonzero, there are an
irreducible admissible essentially unitarizable `(𝔤, K_∞)`-module `(π_K, π)` of the archimedean
Harris similitude group and the complexified differential `σ` of the representation of `G(ℝ)`
on `ℂ ⊗_K W` with `H^i(𝔤, K_∞; π ⊗ (ℂ ⊗_K W)) ≠ 0`. -/
def CMHarrisBettiMatsushimaStatement : Prop :=
  ∀ [Module.Finite K W] (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a) [Algebra K ℂ] (i : ℕ),
    Nontrivial (cmHarrisBettiCohomology D C ρ U i) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (πK : Representation ℂ (harrisKInfinity n (E →+* ℝ) C.distinguished) V)
      (π : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)),
      (harrisPair n (E →+* ℝ) C.distinguished).IsGKModule πK π ∧
        IsIrreducibleGKModule πK π ∧ IsAdmissibleGKModule πK ∧
        IsHarrisEssentiallyUnitarizable πK π ∧
        IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ ∧
        Nontrivial (harrisTensorCohomology πK π (cmHarrisRealCoefficientRep D C ρ) σ i)

/-! ## The reduction to `SU(n - 1, 1)` -/

open scoped Classical in
/-- **Reduction of the `(𝔤, K_∞)`-cohomology to `SU(n - 1, 1)`** (Wigner's lemma;
Vogan–Zuckerman 1984, Proposition 5.4): for `ρ` absolutely irreducible of regular highest
weight and an embedding `K → ℂ`, a nonzero `H^i(𝔤, K_∞; π ⊗ (ℂ ⊗_K W))` of an irreducible
admissible essentially unitarizable `(𝔤, K_∞)`-module gives an irreducible admissible
unitarizable `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module `X` and an irreducible representation `F`
of `𝔰𝔩_n(ℂ)` of regular highest weight with `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F) ≠ 0`. -/
def CMHarrisMatsushimaRealReductionStatement : Prop :=
  ∀ (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (_hreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ)
    [Algebra K ℂ] (i : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (πK : Representation ℂ (harrisKInfinity n (E →+* ℝ) C.distinguished) V)
    (π : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)),
    (harrisPair n (E →+* ℝ) C.distinguished).IsGKModule πK π →
    IsIrreducibleGKModule πK π → IsAdmissibleGKModule πK →
    IsHarrisEssentiallyUnitarizable πK π →
    IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ →
    Nontrivial (harrisTensorCohomology πK π (cmHarrisRealCoefficientRep D C ρ) σ i) →
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
      (ρK : Representation ℂ (specialUnitaryCompact n (n - 1)) X)
      (π' : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X)
      (Fc : Type) (_ : AddCommGroup Fc) (_ : Module ℂ Fc) (_ : FiniteDimensional ℂ Fc)
      (σ' : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Fc),
      IsSpecialUnitaryGKModule n (n - 1) ρK π' ∧ IsIrreducibleGKModule ρK π' ∧
        IsAdmissibleGKModule ρK ∧ IsSpecialUnitaryUnitarizable n (n - 1) ρK π' ∧
        IsIrreducibleLieRepresentation σ' ∧ HasRegularHighestWeight n σ' ∧
        Nontrivial (relativeLieAlgebraCohomology (lieTensorRepresentation π' σ')
          (specialUnitaryCompactLie n (n - 1)) i)

/-! ## The reduction -/

/-- If the `K_λ`-vector space `K_λ ⊗_K (I → M)` is nontrivial, so is `M`. -/
theorem nontrivial_of_nontrivial_baseChange_pi {K' : Type} [Field K'] {Kl : Type} [Field Kl]
    [Algebra K' Kl] {I : Type} {M : Type} [AddCommGroup M] [Module K' M]
    (hM : Nontrivial (Kl ⊗[K'] (I → M))) : Nontrivial M := by
  by_contra hcon
  rw [not_nontrivial_iff_subsingleton] at hcon
  have : Subsingleton (Kl ⊗[K'] (I → M)) := inferInstance
  exact not_nontrivial_iff_subsingleton.mpr this hM

/-- The complex uniformization, the comparison theorem, Matsushima's formula and the reduction
to `SU(n - 1, 1)` give `CMHarrisLambdaCohomologyMatsushimaStatement`. -/
theorem cmHarrisLambdaCohomologyMatsushima_of_inputs
    (hU : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hC : CMHarrisLambdaBettiComparisonStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (hM : CMHarrisBettiMatsushimaStatement D C ρ U)
    (hR : CMHarrisMatsushimaRealReductionStatement D C ρ) :
    CMHarrisLambdaCohomologyMatsushimaStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn hρ hreg ℓ _ _ lam i hV
  obtain ⟨u⟩ := hU
  obtain ⟨e⟩ := hC u hdiv ℓ lam i
  have hB : Nontrivial (cmHarrisBettiCohomology D C ρ U i) :=
    nontrivial_of_nontrivial_baseChange_pi (Kl := FiniteCompletion K lam.1) (I := u.index)
      (e.symm.toEquiv.nontrivial)
  let : Algebra K ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom.toAlgebra
  obtain ⟨V, _, _, πK, π, σ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hM hdiv i hB
  exact hR hn hρ hreg i V πK π σ h₁ h₂ h₃ h₄ h₅ h₆

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

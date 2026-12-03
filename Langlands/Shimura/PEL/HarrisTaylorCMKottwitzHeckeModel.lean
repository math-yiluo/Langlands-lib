import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeSupport
import Langlands.Shimura.LevelHeckeIsolatingElement

/-! # A semisimple Hecke model of the Harris CM tower and Kottwitz's isolating function -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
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
open Langlands.Shimura.LevelHecke
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Cohomology (baseChangeRepresentation isSmooth_baseChangeRepresentation)
open Langlands.Algebra.SplitCyclicModule (postcompose)
open Langlands.AlgebraicGeometry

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
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

/-! ## The semisimple Hecke model -/

/-- **A semisimple Hecke model of the tower over `K`.** Assume every nonzero element of `A` is a
unit. Then there are finite-dimensional `K`-vector spaces `B i` (`i ∈ ℕ`) with an action of the
level Hecke algebra over `K` of the ordinary level `K_U` of `U`, semisimple as Hecke modules
and zero for `i` beyond some bound `N₀`, together with, for every coefficient place `λ` (with
both derived-category instance families) and every degree `i`, a `K_λ`-linear isomorphism
`K_λ ⊗_K B i ≃ H^i(S, W)_λ^{K_U}` onto the vectors of the tower fixed by `K_U` which carries
the extended action of each Hecke element over `K` to the action of its image in the Hecke
algebra over `K_λ`.

For `B i` the Betti cohomology `H^i(S_U(ℂ), W)` with its Hecke action over `K` (Kottwitz 1992,
§1, printed p. 655), the isomorphisms are the comparison of Betti and `λ`-adic cohomology
composed with the fixed-vector comparison of Harris–Taylor III.2. Semisimplicity over `ℂ`
follows from Matsushima's formula for the compact quotients (Borel–Wallach VII.5.2), whose
Hecke summands are the finite-part fixed vectors `π_f^{K_U}`, and descends to `K`. -/
def CMHarrisTowerSemisimpleHeckeModelStatement : Prop :=
  (∀ a : A, a ≠ 0 → IsUnit a) →
  ∃ (N₀ : ℕ) (B : ℕ → Type) (_ : ∀ i, AddCommGroup (B i)) (_ : ∀ i, Module K (B i))
    (_ : ∀ i, Module (LevelHeckeAlgebra K KU) (B i))
    (_ : ∀ i, IsScalarTower K (LevelHeckeAlgebra K KU) (B i)),
    (∀ i, Module.Finite K (B i)) ∧ (∀ i, IsSemisimpleModule (LevelHeckeAlgebra K KU) (B i)) ∧
    (∀ i, N₀ < i → Subsingleton (B i)) ∧
    ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      ∃ e : FiniteCompletion K lam.1 ⊗[K] B i ≃ₗ[FiniteCompletion K lam.1]
          fixedVectors (tower(i)).V.representation KU,
        ∀ (a : LevelHeckeAlgebra K KU) (t : FiniteCompletion K lam.1 ⊗[K] B i),
          e ((DistribSMul.toLinearMap K (B i) a).baseChange (FiniteCompletion K lam.1) t) =
            changeCoefficientRing KU (algebraMap K (FiniteCompletion K lam.1)) a • e t

/-! ## Reduction of the isolating function to the Hecke model -/

/-- The coefficient-changed image of a linear combination of double cosets over `K` is the
same linear combination over `M`. -/
theorem changeCoefficientRing_levelHeckeCombination
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Kc : CompactOpenLevel G)
    {k : Type*} [Field k] (M : Type*) [Field M] [Algebra k M] (s : Finset G) (c : G → k) :
    changeCoefficientRing Kc.subgroup (algebraMap k M) (levelHeckeCombination Kc k s c) =
      levelHeckeCombination Kc M s c := by
  simp only [levelHeckeCombination, map_sum, changeCoefficientRing_smul,
    changeCoefficientRing_doubleCoset, Algebra.algebraMap_self_apply]

/-- A tensor product with a subsingleton right factor is a subsingleton. -/
private theorem subsingleton_tensorProduct {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ t : M ⊗[R] N, t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  rw [h x, h y]

section Multiplicity

open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (heckeMultiplicityActionFunctor)
open Langlands.Algebra.SplitCyclicModule (postcompose)

/-- The action of `γ` on a Hecke multiplicity space is composition with the action of `γ` on
the fixed vectors. -/
theorem trace_heckeMultiplicityActionFunctor_ρ {R G Γ : Type*} [Field R] [Group G]
    [TopologicalSpace G] [Group Γ] (X : Action (SmoothRep.{_, _, 0} R G) Γ) (Hs : Subgroup G)
    (T : Type) [AddCommGroup T] [Module (LevelHeckeAlgebra R Hs) T] (γ : Γ) :
    LinearMap.trace R ((heckeMultiplicityActionFunctor Hs T Γ).obj X).V
        (((heckeMultiplicityActionFunctor Hs T Γ).obj X).ρ γ).asHom.hom =
      LinearMap.trace R (T →ₗ[LevelHeckeAlgebra R Hs] fixedVectors X.V.representation Hs)
        (postcompose (k := R) (fixedVectorsHeckeMap Hs (X.ρ γ).asHom)) :=
  rfl

end Multiplicity

/-- A module with one element is finite. -/
private theorem finite_of_subsingleton {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (hX : Subsingleton X) : Module.Finite R X :=
  Module.Finite.of_surjective (0 : R →ₗ[R] X) fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- The trace of an endomorphism of a module with one element is zero. -/
private theorem trace_eq_zero_of_subsingleton {R X : Type*} [CommRing R] [AddCommGroup X]
    [Module R X] (hX : Subsingleton X) (f : X →ₗ[R] X) : LinearMap.trace R X f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]

set_option maxHeartbeats 4000000 in
/-- The semisimple Hecke model gives Kottwitz's isolating Hecke function: apply
`isolatingLevelHeckeElement` to the models of degrees `i ≤ N₀`, expand the element in double
cosets with `finiteAdelicHeckeSupport`, and transport the models to every extension of `K_λ`
with `heckeModelBaseChange`. -/
theorem cmHarrisKottwitzIsolatingHeckeFunction_of_heckeModel
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U) :
    CMHarrisKottwitzIsolatingHeckeFunctionStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U := by
  intro hdiv _hn _hρ V _ _ πf hadm hirr hfix
  beta_reduce
  have hmodel' := hmodel hdiv
  beta_reduce at hmodel'
  obtain ⟨N₀, B, _, _, _, _, hBfin, hBss, hBvan, hBcmp⟩ := hmodel'
  have hirr' : Representation.IsIrreducible
      (baseChangeRepresentation (AlgebraicClosure K) πf) := hirr
  obtain ⟨h₀, htr, hiso⟩ := isolatingLevelHeckeElement.{0, 0, 0, 0, 0, 0, 0, 0}
    (inverseOpposite U.obj) πf (fun j : Fin (N₀ + 1) => B j.val) hadm hirr' hfix
    (fun j => hBfin j.val) (fun j => hBss j.val)
  obtain ⟨s, c, S₁, hsc, hS₁⟩ :=
    finiteAdelicHeckeSupport (k := K) D.rationalInvolution (inverseOpposite U.obj) h₀
  have hcomb (M : Type) [Field M] [Algebra K M] :
      levelHeckeCombination (inverseOpposite U.obj) M s c =
        changeCoefficientRing KU (algebraMap K M) h₀ := by
    rw [← hsc, changeCoefficientRing_levelHeckeCombination]
  refine ⟨s, c, S₁, ⟨?_, hS₁, ?_⟩, ?_⟩
  · rw [hsc]
    exact htr
  · intro ℓ _ _ lam i M _ _ _ _ V' _ _ τ' hadm' hirr'' hne hnt x
    have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
    rw [hcomb M]
    obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
    obtain ⟨eM, heM⟩ := heckeModelExtendScalars (k := K) (M := M) (tower(i)) KU (B i) e₀ he₀
    have hST : IsScalarTower M (LevelHeckeAlgebra M KU)
        (fixedVectors (towerScalars(i, M)).V.representation KU) :=
      isScalarTower_fixedVectors_extendScalars (tower(i)) KU
    by_cases hx : fixedVectors τ' KU = ⊥
    · have hx0 : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hx x x.2)
      rw [hx0, smul_zero]
    have : IsSimpleModule (LevelHeckeAlgebra M KU) (fixedVectors τ' KU) :=
      isSimpleModule_fixedVectors (inverseOpposite U.obj) τ' hadm'.1 hirr'' hx
    obtain ⟨f, hf⟩ := exists_ne (0 : (cmHarrisLambdaTowerHeckeMultiplicity D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
      hRigid lam i M τ' U).V)
    let f' : fixedVectors τ' KU →ₗ[LevelHeckeAlgebra M KU]
        fixedVectors (towerScalars(i, M)).V.representation KU := f
    have hf' : f' ≠ 0 := hf
    by_cases hi : i ≤ N₀
    · have : Representation.IsIrreducible τ' := hirr''
      have : Representation.IsIrreducible (baseChangeRepresentation M πf) :=
        isIrreducible_baseChange_of_absolute (inverseOpposite U.obj) πf M hadm hirr' hfix
      have hP : IsEmpty (fixedVectors (baseChangeRepresentation M πf) KU ≃ₗ[LevelHeckeAlgebra M KU]
          fixedVectors τ' KU) := by
        refine ⟨fun e' => hne.false ?_⟩
        exact (equiv_of_fixedVectors_equiv (inverseOpposite U.obj) τ'
          (baseChangeRepresentation M πf) hadm'.1 (isSmooth_baseChangeRepresentation M hadm.1)
          hx e'.symm).some
      exact (@hiso M _ _ ⟨i, Nat.lt_succ_of_le hi⟩
        (fixedVectors (towerScalars(i, M)).V.representation KU) _ _ _ hST eM heM).2
          (fixedVectors τ' KU) f' hf' hP x
    · have : Subsingleton (B i) := hBvan i (not_le.mp hi)
      have : Subsingleton (M ⊗[K] B i) := subsingleton_tensorProduct
      have : Subsingleton (fixedVectors (towerScalars(i, M)).V.representation KU) :=
        eM.symm.toEquiv.subsingleton
      exact absurd (LinearMap.ext fun _ => Subsingleton.elim _ _) hf'
  · intro ℓ _ _ lam i
    obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
    obtain ⟨eL, heL⟩ := heckeModelExtendScalars (k := K) (M := FiniteCompletion K lam.1)
      (tower(i)) KU (B i) e₀ he₀
    have hST : IsScalarTower (FiniteCompletion K lam.1)
        (LevelHeckeAlgebra (FiniteCompletion K lam.1) KU)
        (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU) :=
      isScalarTower_fixedVectors_extendScalars (tower(i)) KU
    have hfinN : Module.Finite (FiniteCompletion K lam.1)
        (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU) :=
      Module.Finite.equiv eL
    by_cases hi : i ≤ N₀
    · obtain ⟨⟨hfinHom, htrace⟩, -⟩ := @hiso (FiniteCompletion K lam.1) _ _
        ⟨i, Nat.lt_succ_of_le hi⟩
        (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU) _ _ _ hST
        eL heL
      refine ⟨hfinN, hfinHom, fun γ => ?_⟩
      have htrace' : ∀ g : fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU
          →ₗ[LevelHeckeAlgebra (FiniteCompletion K lam.1) KU]
            fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU,
          LinearMap.trace (FiniteCompletion K lam.1)
              (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU)
              (DistribSMul.toLinearMap (FiniteCompletion K lam.1)
                (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU)
                (levelHeckeCombination (inverseOpposite U.obj) (FiniteCompletion K lam.1) s c) ∘ₗ
                  g.restrictScalars (FiniteCompletion K lam.1)) =
            LinearMap.trace (FiniteCompletion K lam.1)
              (fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp
                  πf) KU →ₗ[LevelHeckeAlgebra (FiniteCompletion K lam.1) KU]
                fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU)
              (postcompose (k := FiniteCompletion K lam.1)
                (P := (fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf) KU)) g) := by
        intro g
        rw [hcomb]
        exact htrace g
      unfold cmHarrisTowerFixedHeckeGaloisTrace
      exact (htrace' _).trans
        (trace_heckeMultiplicityActionFunctor_ρ (towerScalars(i, FiniteCompletion K lam.1)) KU
          (fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf) KU) γ).symm
    · have : Subsingleton (B i) := hBvan i (not_le.mp hi)
      have : Subsingleton (FiniteCompletion K lam.1 ⊗[K] B i) := subsingleton_tensorProduct
      have hN : Subsingleton
          (fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU) :=
        eL.symm.toEquiv.subsingleton
      have hH : Subsingleton (fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf) KU
          →ₗ[LevelHeckeAlgebra (FiniteCompletion K lam.1) KU]
            fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU) :=
        ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
      refine ⟨hfinN, finite_of_subsingleton hH, fun γ => ?_⟩
      unfold cmHarrisTowerFixedHeckeGaloisTrace
      exact (trace_eq_zero_of_subsingleton hN _).trans ((trace_eq_zero_of_subsingleton hH _).symm.trans
        (trace_heckeMultiplicityActionFunctor_ρ (towerScalars(i, FiniteCompletion K lam.1)) KU
          (fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf) KU) γ).symm)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

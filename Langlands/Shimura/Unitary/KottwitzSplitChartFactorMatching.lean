import Langlands.Shimura.Unitary.KottwitzSplitChartExtensionLevel
import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction

/-!
# Twisted matching on one factor of a split chart

For a test datum `D` with unramified extension `L` and a place `w` of `K` above `p`, the factor
`K_w ⊗[ℚ_p] L` is a commutative `K_w`-algebra with the Frobenius `1 ⊗ φ`, whose fixed points are
the scalars. At an exact regular norm, the fundamental lemma on this factor
(`exists_factorCoordinates_concordance`) gives a twisted matching through scalar extension of
the centralizer. See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula

section FactorFacts

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (w : FinitePlacesAbove K (rationalPrimePlace p))

/-- `K_w → K_w ⊗[ℚ_p] L` is injective. -/
theorem factor_algebraMap_injective :
    Function.Injective (algebraMap (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
  intro a b h
  exact Algebra.TensorProduct.includeLeft_injective (R := BaseField p) (S := BaseField p)
    (A := w.1.adicCompletion K) (B := D.extension.field.Carrier)
    (algebraMap (BaseField p) D.extension.field.Carrier).injective h

/-- The commutation of the tensor factors carries `1 ⊗ φ` to `φ ⊗ 1`. -/
theorem comm_factorFrobenius
    (z : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    Algebra.TensorProduct.comm (BaseField p) _ _ (factorFrobenius D w z) =
      Algebra.TensorProduct.map D.extensionFrobenius (AlgHom.id (BaseField p) _)
        (Algebra.TensorProduct.comm (BaseField p) _ _ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul k l => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Scalars of `L ⊗[ℚ_p] K_w` coming from `ℚ_p ⊗ K_w` are, after commuting the factors, the
scalars `K_w`. -/
theorem comm_symm_map_ofId (y : BaseField p ⊗[BaseField p] w.1.adicCompletion K) :
    (Algebra.TensorProduct.comm (BaseField p) _ _).symm
        (Algebra.TensorProduct.map (Algebra.ofId (BaseField p) D.extension.field.Carrier)
          (AlgHom.id (BaseField p) (w.1.adicCompletion K)) y) =
      Algebra.TensorProduct.lid (BaseField p) (w.1.adicCompletion K) y ⊗ₜ[BaseField p]
        (1 : D.extension.field.Carrier) := by
  induction y using TensorProduct.inductionOn with
  | tmul a k =>
    change k ⊗ₜ[BaseField p] algebraMap (BaseField p) D.extension.field.Carrier a =
      (a • k) ⊗ₜ[BaseField p] (1 : D.extension.field.Carrier)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, TensorProduct.add_tmul]

/-- The fixed points of `1 ⊗ φ` on `K_w ⊗[ℚ_p] L` are the scalars `K_w`. -/
theorem factorFrobeniusOver_fixed_iff
    (s : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    factorFrobeniusOver D w s = s ↔
      s ∈ Set.range (algebraMap (splitPlaceField w).Carrier
        (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
  constructor
  · intro hs
    let T := Algebra.TensorProduct.comm (BaseField p) (w.1.adicCompletion K)
      D.extension.field.Carrier
    have hT : Algebra.TensorProduct.map D.extensionFrobenius (AlgHom.id (BaseField p) _) (T s) =
        T s := by
      rw [← comm_factorFrobenius D w s]
      exact congrArg T hs
    obtain ⟨y, hy⟩ := tensorProductMap_fixed_mem_range D.extensionFrobenius
      (fun a ha => extensionFrobenius_fixed D a ha) (T s) hT
    refine ⟨Algebra.TensorProduct.lid (BaseField p) (w.1.adicCompletion K) y, ?_⟩
    change Algebra.TensorProduct.lid (BaseField p) (w.1.adicCompletion K) y ⊗ₜ[BaseField p]
      (1 : D.extension.field.Carrier) = s
    rw [← comm_symm_map_ofId D w y, hy]
    exact T.symm_apply_apply s
  · rintro ⟨k, rfl⟩
    exact (factorFrobeniusOver D w).commutes k

/-- The Frobenius on the factor has finite order `[L : ℚ_p]`. -/
theorem factorFrobeniusOver_pow_eq_one :
    factorFrobeniusOver D w ^ (localDegree p θ nfun * j) = 1 :=
  (isCyclicAlgebra_factorFrobeniusOver D w).pow_eq_one

end FactorFacts

section FactorMatching

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

open Langlands.Unramified Langlands.JacquetLanglands

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (w : FinitePlacesAbove K (rationalPrimePlace p))
  (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)

/-- `GL_m` of the factor `K_w ⊗[ℚ_p] L` is locally compact and Hausdorff. -/
theorem factorGeneralLinear_locallyCompact_t2 (m : ℕ) :
    LocallyCompactSpace
        (GeneralLinear m (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) ∧
      T2Space (GeneralLinear m (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
  obtain ⟨h1, h2⟩ := factor_locallyCompact_t2 D w
  have : LocallyCompactSpace (Matrix (Fin m) (Fin m)
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
    inferInstanceAs (LocallyCompactSpace (Fin m → Fin m →
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)))
  have : T2Space (Matrix (Fin m) (Fin m)
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
    inferInstanceAs (T2Space (Fin m → Fin m →
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)))
  exact ⟨Units.isClosedEmbedding_embedProduct.locallyCompactSpace,
    Units.isEmbedding_embedProduct.t2Space⟩

theorem continuous_factor_algebraMap :
    Continuous (algebraMap (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
  have := factor_moduleFinite D w
  have : ContinuousSMul (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
    IsModuleTopology.toContinuousSMul (splitPlaceField w).Carrier _
  exact continuous_algebraMap _ _

/-- `GL_m` of a `p`-adic field with its canonical topology is second countable. -/
theorem padicGeneralLinear_secondCountable (F : PadicField.{uU} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m F.Carrier) := by
  have := F.canonicalTopologicalData.moduleTopology
  have := F.finiteDimensional
  have : SecondCountableTopology F.Carrier := secondCountable_of_isModuleTopology (Padic p) F.Carrier
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) F.Carrier) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → F.Carrier))
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) F.Carrier)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin m) (Fin m) F.Carrier)).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- Scalar extension of the centralizer of a regular semisimple `x ∈ GL_{r+1}(K_w)` onto the
`(1 ⊗ φ)`-twisted centralizer of `δ ∈ GL_{r+1}(K_w ⊗[ℚ_p] L)` with exact norm `x`, as an
isomorphism of topological groups. -/
def factorCentralizerEquiv {r : ℕ} {x : GeneralLinear (r + 1) (splitPlaceField w).Carrier}
    {δ : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)}
    (hx : JacquetLanglands.IsRegularSemisimple x)
    (hn : cyclicNorm (factorFrobeniusOver D w) (localDegree p θ nfun * j) δ =
      baseChange (splitPlaceField w).Carrier _ (r + 1) x) :
    glCentralizer x ≃ₜ*
      twistedCentralizer (entrywiseAut (factorFrobeniusOver D w) (r + 1)).toMonoidHom δ :=
  letI := padicGeneralLinear_secondCountable (splitPlaceField w) (r + 1)
  letI := (splitPlaceField w).canonicalGeneralLinearLocallyCompactSpace (r + 1)
  letI := (factorGeneralLinear_locallyCompact_t2 D w (r + 1)).1
  letI := (factorGeneralLinear_locallyCompact_t2 D w (r + 1)).2
  exactNormGLCentralizerEquiv (continuous_factor_algebraMap D w)
    (continuous_entrywiseAut_of_isModuleTopology _ _) (factor_algebraMap_injective D w)
    (factorFrobeniusOver_fixed_iff D w) (factorFrobeniusOver_pow_eq_one D w) hx hn

theorem factorCentralizerEquiv_apply_val {r : ℕ}
    {x : GeneralLinear (r + 1) (splitPlaceField w).Carrier}
    {δ : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)}
    (hx : JacquetLanglands.IsRegularSemisimple x)
    (hn : cyclicNorm (factorFrobeniusOver D w) (localDegree p θ nfun * j) δ =
      baseChange (splitPlaceField w).Carrier _ (r + 1) x) (t : glCentralizer x) :
    (factorCentralizerEquiv D w hx hn t : GeneralLinear (r + 1)
        (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) =
      baseChange (splitPlaceField w).Carrier _ (r + 1) (t : GeneralLinear (r + 1)
        (splitPlaceField w).Carrier) :=
  rfl

/-- The fundamental lemma on the factor `K_w ⊗[ℚ_p] L`, in the form of a concordance for the
Frobenius `1 ⊗ φ`, gives at an exact regular norm a twisted matching through scalar extension
of the centralizer. The twisted coordinates `cc` with shift and wrap relations make the twisted
orbit map closed. -/
theorem factor_twistedMatchingVia {m d r : ℕ}
    (cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
      (Fin (m + 1) → (factorField D w e).Carrier))
    (τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier)
    (hmd : (m + 1) * d = localDegree p θ nfun * j) (hτ : IsCyclicAlgebra τ d)
    (hshift : ∀ x (i : Fin m), cc (factorFrobeniusOver D w x) i.castSucc = cc x i.succ)
    (hwrap : ∀ x, cc (factorFrobeniusOver D w x) (Fin.last m) = τ (cc x 0))
    (hc : Continuous cc) (hc' : Continuous cc.symm)
    {μF : Measure (GeneralLinear (r + 1) (splitPlaceField w).Carrier)}
    {μE : Measure (GeneralLinear (r + 1)
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))}
    {f : GeneralLinear (r + 1) (splitPlaceField w).Carrier → ℂ}
    {φ : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) → ℂ}
    (hconc : AreConcordant (factorFrobeniusOver D w) (localDegree p θ nfun * j) μF μE φ f)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ)
    {x : GeneralLinear (r + 1) (splitPlaceField w).Carrier}
    {δ : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)}
    (hx : JacquetLanglands.IsRegularSemisimple x)
    (hn : cyclicNorm (factorFrobeniusOver D w) (localDegree p θ nfun * j) δ =
      baseChange (splitPlaceField w).Carrier _ (r + 1) x) :
    TwistedMatchingVia (MonoidHom.id _) (entrywiseAut (factorFrobeniusOver D w) (r + 1)).toMonoidHom
      x δ (factorCentralizerEquiv D w hx hn) μF μE f φ := by
  let := padicGeneralLinear_secondCountable (splitPlaceField w) (r + 1)
  let := (splitPlaceField w).canonicalGeneralLinearLocallyCompactSpace (r + 1)
  let := (factorGeneralLinear_locallyCompact_t2 D w (r + 1)).1
  let := (factorGeneralLinear_locallyCompact_t2 D w (r + 1)).2
  have : IsModuleTopology (splitPlaceField w).Carrier (factorField D w e).Carrier :=
    PadicField.padicTowerModuleTopology p _ _
  have hσ : factorFrobeniusOver D w ^ ((m + 1) * d) = 1 := by
    rw [hmd]
    exact factorFrobeniusOver_pow_eq_one D w
  have hassoc : IsNormAssociated (factorFrobeniusOver D w) (localDegree p θ nfun * j) δ x :=
    ⟨1, by rw [inv_one, one_mul, mul_one, hn]⟩
  have hconcAt := hconc.2 δ x hassoc hx
  have heF := isClosedEmbedding_glOrbit (K := (splitPlaceField w).Carrier) hx
  let κ := cyclicProductGLCoordinates (n := r + 1) cc hc hc'
  have hassoc' : IsNormAssociated (factorFrobeniusOver D w) ((m + 1) * d) δ x := by
    rw [hmd]
    exact hassoc
  have hβ := (cyclicProductGLCoordinates_normAssociated_iff cc hc hc' hshift hwrap d hσ δ x).mp
    hassoc'
  have hU := isClosedEmbedding_twistedOrbitFunction_of_isNormAssociated hτ hβ hx
  have heE := isClosedEmbedding_twistedOrbitFunction_cyclicProduct κ
    (entrywiseAut (factorFrobeniusOver D w) (r + 1)).toMonoidHom
    (entrywiseAut τ (r + 1)).toMonoidHom
    (fun y i => cyclicProductGLCoordinates_shift cc hc hc' hshift y i)
    (fun y => cyclicProductGLCoordinates_wrap cc hc hc' hwrap y) δ hU
  exact twistedMatchingVia_of_concordAt _ _ _ _ _ hx hn hconcAt heF heE hf hfc hφ hφc

end FactorMatching

end Langlands.Shimura.KottwitzLocal

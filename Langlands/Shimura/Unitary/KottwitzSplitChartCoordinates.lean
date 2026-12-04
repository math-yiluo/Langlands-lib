import Langlands.Shimura.Unitary.KottwitzSplitChartFactorConcordance
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-!
# Product coordinates on the groups of a split chart

At a prime `p` where every place of `E` above `p` splits in `K`, the group `G(ℚ_p)` of an
unramified chart is `Π_{w upper} GL_n(K_w) × ℚ_p^×` and the group `G(L)` of a test datum is
`Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × L^×`. This module makes these identifications isomorphisms
of topological groups, for the canonical topologies of the factors that the Library's spherical
Hecke algebras and the fundamental lemma use, and records how they transform the Frobenius
twist and the ordered norm. It also describes the integral levels at a split prime by
integrality at the upper places and of the multiplier. See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

section ModuleTopology

/-- A finite module over a topological field `S`, with its `S`-module topology, has the
`R`-module topology whenever `S` has the `R`-module topology. -/
theorem isModuleTopology_of_isScalarTower (R : Type*) [CommRing R] [TopologicalSpace R]
    (S : Type*) [Field S] [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S]
    [IsModuleTopology R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] [TopologicalSpace M] [IsModuleTopology S M] :
    IsModuleTopology R M := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd S M
  let b := Module.finBasis S M
  let e : (Fin (Module.finrank S M) → S) ≃ₗ[S] M := b.equivFun.symm
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact IsModuleTopology.iso (⟨e.restrictScalars R, he, he'⟩ : (Fin _ → S) ≃L[R] M)

/-- A finite module with the module topology over a locally compact Hausdorff topological
field is locally compact and Hausdorff. -/
theorem locallyCompact_t2_of_isModuleTopology (S : Type*) [Field S] [TopologicalSpace S]
    [IsTopologicalRing S] [LocallyCompactSpace S] [T2Space S] (M : Type*) [AddCommGroup M]
    [Module S M] [Module.Finite S M] [TopologicalSpace M] [IsModuleTopology S M] :
    LocallyCompactSpace M ∧ T2Space M := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd S M
  let b := Module.finBasis S M
  let e : M ≃ₗ[S] (Fin (Module.finrank S M) → S) := b.equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let h : M ≃ₜ (Fin (Module.finrank S M) → S) :=
    { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  exact ⟨h.isClosedEmbedding.locallyCompactSpace, h.isEmbedding.t2Space⟩

end ModuleTopology

section OpenMapping

/-- A bijective continuous homomorphism from a σ-compact topological group onto a locally
compact Hausdorff topological group is an isomorphism of topological groups. -/
def continuousMulEquivOfContinuous {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] (e : G ≃* H)
    (he : Continuous e) : G ≃ₜ* H :=
  have ho : IsOpenMap e := e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective he
  { e with
    continuous_toFun := he
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen he ho).symm.continuous }

@[simp] theorem continuousMulEquivOfContinuous_apply {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (e : G ≃* H) (he : Continuous e) (g : G) : continuousMulEquivOfContinuous e he g = e g :=
  rfl

end OpenMapping

section RankOne

/-- A ring is the ring of its `1 × 1` matrices. -/
def matrixOneRingEquiv (R : Type*) [CommRing R] : R ≃+* Matrix (Fin 1) (Fin 1) R :=
  { Matrix.scalar (Fin 1) with
    invFun := fun M => M 0 0
    left_inv := fun r => by simp
    right_inv := fun M => by
      ext k l
      fin_cases k
      fin_cases l
      simp }

@[simp] theorem matrixOneRingEquiv_apply {R : Type*} [CommRing R] (r : R) :
    matrixOneRingEquiv R r = Matrix.scalar (Fin 1) r :=
  rfl

theorem continuous_matrixOneRingEquiv (R : Type*) [CommRing R] [TopologicalSpace R] :
    Continuous (matrixOneRingEquiv R) := by
  change Continuous fun r : R => Matrix.diagonal fun _ : Fin 1 => r
  exact Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)

theorem continuous_matrixOneRingEquiv_symm (R : Type*) [CommRing R] [TopologicalSpace R] :
    Continuous (matrixOneRingEquiv R).symm :=
  (continuous_apply 0).comp (continuous_apply 0)

/-- A continuous ring isomorphism induces a continuous isomorphism of the unit groups. -/
theorem continuous_units_mapEquiv {R S : Type*} [Ring R] [Ring S] [TopologicalSpace R]
    [TopologicalSpace S] (f : R ≃+* S) (hf : Continuous f) :
    Continuous (Units.mapEquiv f.toMulEquiv) :=
  Units.continuous_iff.mpr ⟨hf.comp Units.continuous_val, hf.comp Units.continuous_coe_inv⟩

end RankOne

section PlaceTopology

attribute [local instance] splitGeometricBaseAlgebra

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {p : ℕ} [Fact p.Prime]
variable (w : FinitePlacesAbove K (rationalPrimePlace p))

theorem continuous_baseFieldEquiv_symm : Continuous (baseFieldEquiv p).symm :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).continuous

/-- `ℚ_p` acts on the completion `K_w` through a continuous map. -/
theorem continuous_splitPlaceField_algebraMap :
    @Continuous ℚ_[p] (w.1.adicCompletion K) _ _
      (fun x => algebraMap ℚ_[p] (splitPlaceField w).Carrier x) :=
  (FiniteExtension.continuous_completionMap (rationalPrimePlace p) w.1).comp
    continuous_baseFieldEquiv_symm

/-- The completion topology of `K_w` is the canonical topology of `splitPlaceField w`. -/
theorem splitPlaceField_topology_eq :
    (splitPlaceField w).canonicalTopologicalData.topology =
      (inferInstance : TopologicalSpace (w.1.adicCompletion K)) := by
  rw [PadicField.canonicalTopologicalData_topology]
  let τ : TopologicalSpace (splitPlaceField w).Carrier :=
    (inferInstance : TopologicalSpace (w.1.adicCompletion K))
  have : IsTopologicalRing (splitPlaceField w).Carrier :=
    (inferInstance : IsTopologicalRing (w.1.adicCompletion K))
  have : T2Space (splitPlaceField w).Carrier :=
    (inferInstance : T2Space (w.1.adicCompletion K))
  have : ContinuousSMul ℚ_[p] (splitPlaceField w).Carrier :=
    continuousSMul_of_algebraMap _ _ (continuous_splitPlaceField_algebraMap w)
  have : FiniteDimensional ℚ_[p] (splitPlaceField w).Carrier :=
    (splitPlaceField w).finiteDimensional
  have : IsModuleTopology ℚ_[p] (splitPlaceField w).Carrier :=
    isModuleTopologyOfFiniteDimensional
  exact (eq_moduleTopology ℚ_[p] (splitPlaceField w).Carrier).symm

/-- The identity from `K_w` with its completion topology to `splitPlaceField w` with its
canonical topology is continuous. -/
theorem continuous_toSplitPlaceField :
    @Continuous (w.1.adicCompletion K) (splitPlaceField w).Carrier _
      (splitPlaceField w).canonicalTopologicalData.topology id :=
  continuous_id_of_le (splitPlaceField_topology_eq w).ge

/-- Integrality in `splitPlaceField w`, for the valuative relation of its canonical
topological data, is integrality in the completion `K_w`, given an embedding in `ℚ̄_p`
detecting the integers. -/
theorem mem_splitPlaceField_integers_iff
    (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K)
    (x : (splitPlaceField w).Carrier) :
    x ∈ (splitPlaceField w).canonicalTopologicalData.Integers ↔
      (x : w.1.adicCompletion K) ∈ w.1.adicCompletionIntegers K := by
  rw [← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    ← norm_padicAlgHom_eq (splitPlaceField w) (splitPlaceAlgHom w e),
    ← mem_geometricIntegers_iff_norm_le_one]
  exact he x

end PlaceTopology

section Base

open Langlands.Unramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- The charts are continuous for the module topology of `ℚ_p ⊗[ℚ] A` and the product
topology of the matrix algebras over the completions. -/
theorem continuous_chartEquiv :
    letI : TopologicalSpace (BaseField p ⊗[ℚ] A) := moduleTopology (BaseField p) _
    Continuous (chartEquiv c.charts) := by
  let : TopologicalSpace (BaseField p ⊗[ℚ] A) := moduleTopology (BaseField p) _
  have : IsModuleTopology (BaseField p) (BaseField p ⊗[ℚ] A) := ⟨rfl⟩
  refine IsModuleTopology.continuous_of_ringHom (R := BaseField p)
    (chartEquiv c.charts).toRingHom (continuous_pi fun w => ?_)
  refine (Continuous.matrix_diagonal (continuous_pi fun _ =>
    FiniteExtension.continuous_completionMap (rationalPrimePlace p) w.1)).congr fun s => ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal]
  rfl

variable (E K p) in
/-- The places of `K` above `p` lying over their place of `E` as the chosen (upper) place. -/
abbrev UpperPlace := {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopology
  heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2

/-- The canonical topology of `GL_m(K_w)` is the topology of the completion. -/
theorem splitPlaceGeneralLinear_topology_eq (w : FinitePlacesAbove K (rationalPrimePlace p))
    (m : ℕ) :
    (splitPlaceField w).canonicalGeneralLinearTopology m =
      (inferInstance : TopologicalSpace (GeneralLinear m (w.1.adicCompletion K))) := by
  unfold PadicField.canonicalGeneralLinearTopology
    PadicField.TopologicalData.generalLinearTopology
  rw [splitPlaceField_topology_eq w]
  rfl

/-- The identity from `GL_m(K_w)` with the completion topology to `GL_m(K_w)` with the
canonical topology is continuous. -/
theorem continuous_toSplitPlaceGeneralLinear (w : FinitePlacesAbove K (rationalPrimePlace p))
    (m : ℕ) :
    @Continuous (GeneralLinear m (w.1.adicCompletion K)) (GeneralLinear m (splitPlaceField w).Carrier)
      _ _ id :=
  continuous_id_of_le (splitPlaceGeneralLinear_topology_eq w m).ge

/-- The canonical topology of `GL_m(ℚ_p)` is the usual one. -/
theorem rationalGeneralLinear_topology_eq (m : ℕ) :
    (PadicField.rational p).canonicalGeneralLinearTopology m =
      (inferInstance : TopologicalSpace (GeneralLinear m ℚ_[p])) := by
  unfold PadicField.canonicalGeneralLinearTopology
    PadicField.TopologicalData.generalLinearTopology
  rw [PadicField.canonical_rational_topology]
  rfl

/-- The chart's base field as the `1 × 1` matrices over `ℚ_p`. -/
def baseMatrixOneEquiv : BaseField p ≃+* Matrix (Fin 1) (Fin 1) ℚ_[p] :=
  (baseFieldEquiv p).toRingEquiv.trans (matrixOneRingEquiv ℚ_[p])

theorem baseMatrixOneEquiv_apply (s : BaseField p) :
    baseMatrixOneEquiv (p := p) s = Matrix.scalar (Fin 1) (baseFieldEquiv p s) :=
  rfl

variable (hsplit : IsSplitAbovePrime E K p)

/-- The group of a split chart as `Π_{w upper} GL_n(K_w) × GL_1(ℚ_p)`, algebraically. -/
def baseCoordinatesMulEquiv : LocalPoints σ (rationalPrimePlace p) ≃*
    (∀ w : UpperPlace E K p, GeneralLinear n (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier :=
  (basePointsEquiv c hsplit).trans
    (MulEquiv.prodCongr MulEquiv.piUnits (Units.mapEquiv baseMatrixOneEquiv.toMulEquiv))

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem baseCoordinatesMulEquiv_fst_val (g : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) :
    ((baseCoordinatesMulEquiv c hsplit g).1 w).val =
      chartEquiv c.charts (g.1.1 : BaseField p ⊗[ℚ] A) w.1 :=
  rfl

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem baseCoordinatesMulEquiv_snd_val (g : LocalPoints σ (rationalPrimePlace p)) :
    ((baseCoordinatesMulEquiv c hsplit g).2).val =
      Matrix.scalar (Fin 1) (baseFieldEquiv p (g.1.2 : BaseField p)) :=
  rfl

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem continuous_baseCoordinatesMulEquiv : Continuous (baseCoordinatesMulEquiv c hsplit) := by
  let : TopologicalSpace (BaseField p ⊗[ℚ] A) := moduleTopology (BaseField p) _
  have hc := continuous_chartEquiv c
  have hfst : Continuous fun g : LocalPoints σ (rationalPrimePlace p) =>
      (g.1.1 : (BaseField p ⊗[ℚ] A)ˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun g : LocalPoints σ (rationalPrimePlace p) =>
      (g.1.2 : (BaseField p)ˣ) :=
    continuous_snd.comp continuous_subtype_val
  have hsnd' : Continuous fun g : LocalPoints σ (rationalPrimePlace p) =>
      (baseCoordinatesMulEquiv c hsplit g).2 := by
    have h1 : @Continuous (BaseField p)ˣ (GeneralLinear 1 ℚ_[p]) _ _
        (Units.mapEquiv (baseMatrixOneEquiv (p := p)).toMulEquiv) :=
      continuous_units_mapEquiv baseMatrixOneEquiv
        ((continuous_matrixOneRingEquiv ℚ_[p]).comp continuous_baseFieldEquiv)
    have h2 : @Continuous (GeneralLinear 1 ℚ_[p])
        (GeneralLinear 1 (PadicField.rational p).Carrier) _ _ id :=
      continuous_id_of_le (rationalGeneralLinear_topology_eq 1).ge
    exact h2.comp (h1.comp hsnd)
  refine Continuous.prodMk (continuous_pi fun w => ?_) hsnd'
  have hw : @Continuous (LocalPoints σ (rationalPrimePlace p))
      (GeneralLinear n (w.1.1.adicCompletion K)) _ _
      (fun g => ((baseCoordinatesMulEquiv c hsplit g).1 w : GeneralLinear n (w.1.1.adicCompletion K))) := by
    refine (Units.continuous_iff (M := Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K))).mpr ⟨?_, ?_⟩
    · exact (continuous_apply w.1).comp (hc.comp (Units.continuous_val.comp hfst))
    · refine ((continuous_apply w.1).comp (hc.comp (Units.continuous_coe_inv.comp hfst))).congr
        fun g => ?_
      change chartEquiv c.charts (((g⁻¹).1.1 : (BaseField p ⊗[ℚ] A)ˣ) : BaseField p ⊗[ℚ] A) w.1 = _
      rw [← baseCoordinatesMulEquiv_fst_val c hsplit g⁻¹ w, map_inv]
      rfl
  exact (continuous_toSplitPlaceGeneralLinear w.1 n).comp hw

attribute [local instance] baseField_properSpace

/-- The group of a split chart as `Π_{w upper} GL_n(K_w) × GL_1(ℚ_p)`, as topological
groups, for the canonical topologies of the factors. -/
def baseCoordinates : LocalPoints σ (rationalPrimePlace p) ≃ₜ*
    (∀ w : UpperPlace E K p, GeneralLinear n (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier :=
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have := fun w : UpperPlace E K p =>
    (splitPlaceField w.1).canonicalGeneralLinearLocallyCompactSpace n
  have := (PadicField.rational p).canonicalGeneralLinearLocallyCompactSpace 1
  continuousMulEquivOfContinuous (baseCoordinatesMulEquiv c hsplit)
    (continuous_baseCoordinatesMulEquiv c hsplit)

omit [IsScalarTower E K A] in
@[simp] theorem baseCoordinates_apply (g : LocalPoints σ (rationalPrimePlace p)) :
    baseCoordinates c hsplit g = baseCoordinatesMulEquiv c hsplit g :=
  rfl

end Base

section ModuleTopologyCountable

/-- A finite module with the module topology over a second countable topological field is
second countable. -/
theorem secondCountable_of_isModuleTopology (S : Type*) [Field S] [TopologicalSpace S]
    [IsTopologicalRing S] [SecondCountableTopology S] (M : Type*) [AddCommGroup M]
    [Module S M] [Module.Finite S M] [TopologicalSpace M] [IsModuleTopology S M] :
    SecondCountableTopology M := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd S M
  let b := Module.finBasis S M
  let e : M ≃ₗ[S] (Fin (Module.finrank S M) → S) := b.equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let h : M ≃ₜ (Fin (Module.finrank S M) → S) :=
    { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  exact h.isEmbedding.secondCountableTopology

end ModuleTopologyCountable

section Extension

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

/-- The extension has characteristic zero, which gives it its `ℚ`-algebra structure. -/
local instance extensionCharZero (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    CharZero D.extension.field.Carrier :=
  Algebra.charZero_of_charZero (Padic p) D.extension.field.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst factorAlgebra

/-- The canonical topology of the completion `K_w` as a `p`-adic field. -/
local instance splitPlaceFieldTopology (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    TopologicalSpace (splitPlaceField w).Carrier :=
  (splitPlaceField w).canonicalTopologicalData.topology

/-- The extension carries the topology of its local data, as in the definition of the test
datum. -/
local instance extensionFieldTopology (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    TopologicalSpace D.extension.field.Carrier :=
  D.extension.localData.topology

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

theorem splitPlaceField_isTopologicalRing (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsTopologicalRing (splitPlaceField w).Carrier := by
  let := (splitPlaceField w).canonicalTopologicalData.valuativeRel
  have := (splitPlaceField w).canonicalTopologicalData.localField
  infer_instance

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- `l ↦ 1 ⊗ l` from the extension into `K_w ⊗[ℚ_p] L` is continuous. -/
theorem continuous_factorIncludeRight (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Continuous fun l : D.extension.field.Carrier =>
      (1 : w.1.adicCompletion K) ⊗ₜ[BaseField p] l := by
  have := D.extension.localData.moduleTopology
  have := factor_moduleFinite D w
  have : ContinuousSMul (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
    IsModuleTopology.toContinuousSMul (splitPlaceField w).Carrier _
  have : IsTopologicalRing (splitPlaceField w).Carrier := splitPlaceField_isTopologicalRing w
  refine IsModuleTopology.continuous_of_ringHom (R := ℚ_[p])
    (Algebra.TensorProduct.includeRight :
      D.extension.field.Carrier →ₐ[BaseField p] _).toRingHom ?_
  have h1 : Continuous fun s : (splitPlaceField w).Carrier =>
      algebraMap (splitPlaceField w).Carrier
        (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) s :=
    continuous_algebraMap _ _
  refine (h1.comp ((continuous_toSplitPlaceField w).comp
    (continuous_splitPlaceField_algebraMap w))).congr fun r => ?_
  have hr : algebraMap ℚ_[p] D.extension.field.Carrier r =
      algebraMap (BaseField p) D.extension.field.Carrier ((baseFieldEquiv p).symm r) :=
    (RingHom.congr_fun D.algebraMap_baseField_comp r).symm
  change (show w.1.adicCompletion K from algebraMap ℚ_[p] (splitPlaceField w).Carrier r)
      ⊗ₜ[BaseField p] (1 : D.extension.field.Carrier) =
    (1 : w.1.adicCompletion K) ⊗ₜ[BaseField p] algebraMap ℚ_[p] D.extension.field.Carrier r
  rw [hr, Algebra.algebraMap_eq_smul_one (A := D.extension.field.Carrier),
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

/-- The chart over the extension is continuous at each place, for the module topology of
`L ⊗[ℚ] A` and the module topologies of the factors. -/
theorem continuous_extensionChart_apply (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    letI : TopologicalSpace (D.extension.field.Carrier ⊗[ℚ] A) :=
      moduleTopology D.extension.field.Carrier _
    Continuous fun x : D.extension.field.Carrier ⊗[ℚ] A =>
      extensionChart c D.extension.field.Carrier x w := by
  let : TopologicalSpace (D.extension.field.Carrier ⊗[ℚ] A) :=
    moduleTopology D.extension.field.Carrier _
  have : IsModuleTopology D.extension.field.Carrier (D.extension.field.Carrier ⊗[ℚ] A) := ⟨rfl⟩
  refine IsModuleTopology.continuous_of_ringHom (R := D.extension.field.Carrier)
    ((Pi.evalRingHom _ w).comp (extensionChart c D.extension.field.Carrier).toRingHom) ?_
  refine (Continuous.matrix_diagonal (continuous_pi fun _ =>
    continuous_factorIncludeRight D w)).congr fun l => ?_
  ext k m
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Pi.evalRingHom_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [extensionChart_tmul, ← Algebra.TensorProduct.one_def, map_one, Pi.one_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The group of a test datum at a split prime as `Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × GL_1(L)`,
algebraically. -/
def extensionCoordinatesMulEquiv : D.ExtensionPoints ≃*
    (∀ w : UpperPlace E K p,
      GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) ×
      GeneralLinear 1 D.extension.field.Carrier :=
  (extensionPointsEquiv c D.extension.field.Carrier hsplit).trans
    (MulEquiv.prodCongr MulEquiv.piUnits
      (Units.mapEquiv (matrixOneRingEquiv D.extension.field.Carrier).toMulEquiv))

theorem extensionCoordinatesMulEquiv_fst (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    (extensionCoordinatesMulEquiv D hsplit δ).1 w = upperFactor D hsplit w δ :=
  Units.ext rfl

theorem extensionCoordinatesMulEquiv_snd (δ : D.ExtensionPoints) :
    (extensionCoordinatesMulEquiv D hsplit δ).2 = D.multiplierFactor δ :=
  Units.ext rfl

theorem continuous_extensionCoordinatesMulEquiv :
    Continuous (extensionCoordinatesMulEquiv D hsplit) := by
  have := extension_isTopologicalRing D
  let : TopologicalSpace (D.extension.field.Carrier ⊗[ℚ] A) :=
    moduleTopology D.extension.field.Carrier _
  have hfst : Continuous fun g : D.ExtensionPoints =>
      (g.1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun g : D.ExtensionPoints => (extensionCoordinatesMulEquiv D hsplit g).2 :=
    (continuous_units_mapEquiv (matrixOneRingEquiv D.extension.field.Carrier)
      (continuous_matrixOneRingEquiv _)).comp
      (AlgebraInvolution.Points.continuous_multiplier σ.rationalInvolution _)
  refine Continuous.prodMk (continuous_pi fun w => ?_) hsnd
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_extensionChart_apply D w.1).comp (Units.continuous_val.comp hfst)
  · refine ((continuous_extensionChart_apply D w.1).comp
      (Units.continuous_coe_inv.comp hfst)).congr fun g => ?_
    change extensionChart c D.extension.field.Carrier
      (((g⁻¹).1.1 : (D.extension.field.Carrier ⊗[ℚ] A)ˣ) : D.extension.field.Carrier ⊗[ℚ] A)
        w.1 = _
    rw [← extensionPointsEquiv_fst_val c D.extension.field.Carrier hsplit g⁻¹ w, map_inv]
    rfl

/-- The factors `K_w ⊗[ℚ_p] L` are locally compact and Hausdorff. -/
theorem factor_locallyCompact_t2 (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    LocallyCompactSpace (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ∧
      T2Space (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) := by
  have := factor_moduleFinite D w
  have : IsTopologicalRing (splitPlaceField w).Carrier := splitPlaceField_isTopologicalRing w
  let := (splitPlaceField w).canonicalTopologicalData.valuativeRel
  have : LocallyCompactSpace (splitPlaceField w).Carrier :=
    (splitPlaceField w).canonicalTopologicalData.localField.toLocallyCompactSpace
  have : T2Space (splitPlaceField w).Carrier :=
    (splitPlaceField w).canonicalTopologicalData.fieldT2
  exact locallyCompact_t2_of_isModuleTopology (splitPlaceField w).Carrier _

/-- The group of a test datum at a split prime as `Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × GL_1(L)`,
as topological groups. -/
def extensionCoordinates : D.ExtensionPoints ≃ₜ*
    (∀ w : UpperPlace E K p,
      GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) ×
      GeneralLinear 1 D.extension.field.Carrier :=
  have := extension_isTopologicalRing D
  have := D.extension.localData.fieldT2
  have : LocallyCompactSpace D.extension.field.Carrier :=
    D.extension.localData.localField.toLocallyCompactSpace
  have := D.extension.localData.moduleTopology
  have : SecondCountableTopology D.extension.field.Carrier :=
    secondCountable_of_isModuleTopology ℚ_[p] D.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution
    D.extension.field.Carrier
  have := points_secondCountableTopology σ.rationalInvolution D.extension.field.Carrier
  have hGL : ∀ w : UpperPlace E K p, LocallyCompactSpace
      (GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) ∧
      T2Space
      (GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
    intro w
    obtain ⟨h1, h2⟩ := factor_locallyCompact_t2 D w.1
    have : LocallyCompactSpace (Matrix (Fin n) (Fin n)
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
      inferInstanceAs (LocallyCompactSpace (Fin n → Fin n →
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)))
    have : T2Space (Matrix (Fin n) (Fin n)
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
      inferInstanceAs (T2Space (Fin n → Fin n →
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)))
    have : ContinuousMul (Matrix (Fin n) (Fin n)
        (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := inferInstance
    exact ⟨Units.isClosedEmbedding_embedProduct.locallyCompactSpace,
      Units.isEmbedding_embedProduct.t2Space⟩
  have := fun w : UpperPlace E K p => (hGL w).1
  have := fun w : UpperPlace E K p => (hGL w).2
  have := D.extension.localData.generalLinearT2Space 1
  have := D.extension.localData.generalLinearLocallyCompactSpace 1
  continuousMulEquivOfContinuous (extensionCoordinatesMulEquiv D hsplit)
    (continuous_extensionCoordinatesMulEquiv D hsplit)

@[simp] theorem extensionCoordinates_apply (δ : D.ExtensionPoints) :
    extensionCoordinates D hsplit δ = extensionCoordinatesMulEquiv D hsplit δ :=
  rfl

/-- The Frobenius twist in coordinates is Frobenius on the coefficients. -/
theorem extensionCoordinates_twist (δ : D.ExtensionPoints) :
    extensionCoordinates D hsplit (D.twist δ) =
      (fun w => entrywiseAut (factorFrobenius D w.1) n ((extensionCoordinates D hsplit δ).1 w),
        entrywiseAut D.extension.frobenius 1 (extensionCoordinates D hsplit δ).2) := by
  refine Prod.ext (funext fun w => ?_) ?_
  · simp only [extensionCoordinates_apply, extensionCoordinatesMulEquiv_fst]
    exact upperFactor_twist D hsplit w δ
  · simp only [extensionCoordinates_apply, extensionCoordinatesMulEquiv_snd]
    exact D.multiplierFactor_twist δ

/-- The ordered norm in coordinates is the cyclic norm of each factor. -/
theorem extensionCoordinates_norm (δ : D.ExtensionPoints) :
    extensionCoordinates D hsplit (D.norm δ) =
      (fun w => cyclicNorm (factorFrobenius D w.1) (localDegree p θ nfun * j)
          ((extensionCoordinates D hsplit δ).1 w),
        cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
          (extensionCoordinates D hsplit δ).2) := by
  refine Prod.ext (funext fun w => ?_) ?_
  · simp only [extensionCoordinates_apply, extensionCoordinatesMulEquiv_fst]
    exact D.map_norm_of_twist _ (upperFactor D hsplit w) (upperFactor_twist D hsplit w) δ
  · simp only [extensionCoordinates_apply, extensionCoordinatesMulEquiv_snd]
    exact D.map_norm_of_twist _ D.multiplierFactor D.multiplierFactor_twist δ

end Extension

section Levels

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable (C : GeometricChart c θ) {S : Type*} [Field S] [Algebra ℚ S]
  (e : S →ₐ[ℚ] PadicAlgCl p)

omit [IsScalarTower E K A] in
/-- A point is its multiplier times the involution of its inverse. -/
theorem point_eq_multiplier_mul_involution (g : σ.rationalInvolution.Points S) :
    (g.1.1 : S ⊗[ℚ] A) =
      algebraMap S (S ⊗[ℚ] A)
          (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) *
        σ.rationalInvolution.baseChange S ((g⁻¹).1.1 : S ⊗[ℚ] A) := by
  have h := ((σ.rationalInvolution.baseChange S).mem_similitudes_iff (g⁻¹).1).mp (g⁻¹).2
  change ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) *
      σ.rationalInvolution.baseChange S ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) =
    algebraMap S (S ⊗[ℚ] A) ((g.1.2⁻¹ : Sˣ) : S) at h
  change (g.1.1 : S ⊗[ℚ] A) = algebraMap S (S ⊗[ℚ] A) (g.1.2 : S) *
    σ.rationalInvolution.baseChange S ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)
  have h2 : σ.rationalInvolution.baseChange S ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) =
      (g.1.1 : S ⊗[ℚ] A) * algebraMap S (S ⊗[ℚ] A) ((g.1.2⁻¹ : Sˣ) : S) := by
    rw [← h, ← mul_assoc, Units.mul_inv, one_mul]
  rw [h2, ← mul_assoc, Algebra.commutes, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

/-- The geometric coordinates of a point are the multiplier times the reversed transposed
coordinates of its inverse at the conjugate label. -/
theorem pointMatrices_eq_multiplier_mul (hn : 0 < n) (g : σ.rationalInvolution.Points S)
    (i : K →+* ℂ) (a b : Fin n) :
    pointMatrices C e g i a b =
      e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) *
        pointMatrices C e g⁻¹ (ComplexEmbedding.conjugate i) b.rev a.rev := by
  rw [← C.coordinatesOver_point e g, point_eq_multiplier_mul_involution, map_mul, Pi.mul_apply,
    C.coordinatesOver_scalar, Matrix.diagonal_mul, C.coordinatesOver_involution e hn,
    C.coordinatesOver_point]

/-- The multiplier of a point of the integral level is integral. -/
theorem multiplier_mem_of_mem_integralLevel (hn : 0 < n) {g : σ.rationalInvolution.Points S}
    (hg : g ∈ integralLevel C e) :
    e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) ∈ geometricIntegers p := by
  have hmo : ∀ x : S ⊗[ℚ] A, x ∈ matrixOrder C e ↔
      ∀ i k l, C.coordinatesOver e x i k l ∈ geometricIntegers p := fun _ => Iff.rfl
  have hx : (g.1.1 : S ⊗[ℚ] A) ∈ matrixOrder C e := hg.1
  have hσx : σ.rationalInvolution.baseChange S (g.1.1 : S ⊗[ℚ] A) ∈ matrixOrder C e := by
    rw [hmo] at hx ⊢
    intro i k l
    rw [C.coordinatesOver_involution e hn]
    exact hx _ _ _
  have hprod := mul_mem hx hσx
  rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff g.1 |>.mp g.2] at hprod
  have i : K →+* ℂ := Classical.choice (show Nonempty (K →+* ℂ) from inferInstance)
  have he := (hmo _).mp hprod i ⟨0, hn⟩ ⟨0, hn⟩
  rw [GeometricChart.coordinatesOver_scalar, Matrix.diagonal_apply_eq] at he
  exact he

/-- At a split prime the integral level is cut out by integrality at the labels of the upper
places and integrality of the multiplier and its inverse. -/
theorem mem_integralLevel_iff_upper (hn : 0 < n) (hsplit : IsSplitAbovePrime E K p)
    (g : σ.rationalInvolution.Points S) :
    g ∈ integralLevel C e ↔
      (∀ i : K →+* ℂ, IsUpperPlace E (harrisPlace p θ i) → ∀ a b,
        pointMatrices C e g i a b ∈ geometricIntegers p ∧
          pointMatrices C e g⁻¹ i a b ∈ geometricIntegers p) ∧
      e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) ∈ geometricIntegers p ∧
      e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g⁻¹ : S) ∈
        geometricIntegers p := by
  have hconj : ∀ i : K →+* ℂ, ¬ IsUpperPlace E (harrisPlace p θ i) →
      IsUpperPlace E (harrisPlace p θ (ComplexEmbedding.conjugate i)) := by
    intro i hi
    rw [harrisPlace_conjugate E p θ i]
    exact (isUpperPlace_placeConj_iff hsplit _).mpr hi
  constructor
  · intro hg
    exact ⟨fun i _ a b => ⟨hg.1 i a b, hg.2 i a b⟩,
      multiplier_mem_of_mem_integralLevel C e hn hg,
      multiplier_mem_of_mem_integralLevel C e hn (inv_mem hg)⟩
  · rintro ⟨hup, hν, hν'⟩
    refine ⟨fun i a b => ?_, fun i a b => ?_⟩
    · by_cases hi : IsUpperPlace E (harrisPlace p θ i)
      · exact (hup i hi a b).1
      · change pointMatrices C e g i a b ∈ geometricIntegers p
        rw [pointMatrices_eq_multiplier_mul C e hn]
        exact mul_mem hν (hup _ (hconj i hi) _ _).2
    · by_cases hi : IsUpperPlace E (harrisPlace p θ i)
      · exact (hup i hi a b).2
      · change pointMatrices C e g⁻¹ i a b ∈ geometricIntegers p
        rw [pointMatrices_eq_multiplier_mul C e hn, inv_inv]
        exact mul_mem hν' (hup _ (hconj i hi) _ _).1

include C in
/-- The hyperspecial level of a split chart: integrality of the chart components at the
upper places and of the multiplier and its inverse. -/
theorem mem_level_iff_upper (hn : 0 < n) (hsplit : IsSplitAbovePrime E K p)
    (g : LocalPoints σ (rationalPrimePlace p)) :
    g ∈ c.level ↔
      (∀ w : UpperPlace E K p, ∀ a b,
        chartEquiv c.charts (g.1.1 : BaseField p ⊗[ℚ] A) w.1 a b ∈
            w.1.1.adicCompletionIntegers K ∧
          chartEquiv c.charts ((g⁻¹).1.1 : BaseField p ⊗[ℚ] A) w.1 a b ∈
            w.1.1.adicCompletionIntegers K) ∧
      baseEmbedding p (g.1.2 : BaseField p) ∈ geometricIntegers p ∧
      baseEmbedding p ((g⁻¹).1.2 : BaseField p) ∈ geometricIntegers p := by
  rw [← integralLevel_base C, mem_integralLevel_iff_upper C (baseEmbedding p) hn hsplit]
  have hpm : ∀ (x : LocalPoints σ (rationalPrimePlace p)) (i : K →+* ℂ) (a b : Fin n),
      pointMatrices C (baseEmbedding p) x i a b ∈ geometricIntegers p ↔
        chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) (harrisPlace p θ i) a b ∈
          (harrisPlace p θ i).1.adicCompletionIntegers K := by
    intro x i a b
    change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) _) i a b ∈ _ ↔ _
    rw [C.extendsChart, Matrix.map_apply]
    exact C.integers i _
  constructor
  · rintro ⟨hup, hν⟩
    refine ⟨fun w a b => ?_, hν⟩
    obtain ⟨w0, hw⟩ := w
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w0
    have h := hup i hw a b
    rw [hpm, hpm] at h
    exact h
  · rintro ⟨hup, hν⟩
    refine ⟨fun i hi a b => ?_, hν⟩
    rw [hpm, hpm]
    exact hup ⟨harrisPlace p θ i, hi⟩ a b

end Levels

end Langlands.Shimura.KottwitzLocal

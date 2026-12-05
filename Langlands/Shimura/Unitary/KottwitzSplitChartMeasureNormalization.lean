import Langlands.Shimura.Unitary.KottwitzSplitChartOrbitalTransport
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityProof

/-!
# The hyperspecial levels and their Haar measures in product coordinates

At a prime where every place of `E` splits in `K`, this module describes the hyperspecial level
of an unramified chart (of size `r + 1`) and the extension level of a test datum in the product
coordinates of `KottwitzSplitChartCoordinates`, in the twisted factor coordinates of the
fundamental lemma on each factor. It shows that Haar measures giving these levels volume one are
the transported products of normalized spherical Haar measures. See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence

section HaarNormalization

/-- A Haar measure giving a set measure one is the transport of any Haar measure on an isomorphic
topological group giving the corresponding set measure one. -/
theorem eq_map_symm_of_measure_eq_one {G P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [MeasurableSpace P] [BorelSpace P] (ψ : G ≃ₜ* P) (mG : Measure G) [mG.IsHaarMeasure]
    (Q : Measure P) [Q.IsHaarMeasure] (J : Set G) (hJ : MeasurableSet J) (hmG : mG J = 1)
    (hQ : Q (ψ.symm ⁻¹' J) = 1) :
    mG = Measure.map ψ.symm Q := by
  let ν := Measure.map ψ.symm Q
  have : ν.IsHaarMeasure := ψ.symm.isHaarMeasure_map Q
  have hscale : mG = Measure.haarScalarFactor mG ν • ν := Measure.isMulLeftInvariant_eq_smul mG ν
  have hν : ν J = 1 := by
    rw [Measure.map_apply (map_continuous _).measurable hJ]
    exact hQ
  have h1 := hmG
  rw [hscale, Measure.smul_apply, hν] at h1
  have hc : Measure.haarScalarFactor mG ν = 1 := by
    simpa using h1
  rw [hscale, hc, one_smul]

end HaarNormalization

section BaseLevel

variable {p : ℕ} [Fact p.Prime]

/-- An element of `ℚ_p` is integral for the canonical data of `ℚ_p` exactly when its image in
`ℚ̄_p` is integral. -/
theorem rational_mem_integers_iff (y : (PadicField.rational p).Carrier) :
    y ∈ (PadicField.rational p).canonicalTopologicalData.Integers ↔
      algebraMap ℚ_[p] (PadicAlgCl p) y ∈ geometricIntegers p := by
  rw [← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    mem_geometricIntegers_iff_norm_le_one,
    ← norm_padicAlgHom_eq (PadicField.rational p) (Algebra.ofId ℚ_[p] (PadicAlgCl p))]
  rfl

/-- An element of the chart's base field is integral in `ℚ̄_p` exactly when its image in `ℚ_p`
is integral for the canonical data of `ℚ_p`. -/
theorem baseEmbedding_mem_geometricIntegers_iff (s : BaseField p) :
    baseEmbedding p s ∈ geometricIntegers p ↔
      (baseFieldEquiv p s : (PadicField.rational p).Carrier) ∈
        (PadicField.rational p).canonicalTopologicalData.Integers :=
  (rational_mem_integers_iff (baseFieldEquiv p s)).symm

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r : ℕ}
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}

/-- In product coordinates, the hyperspecial level of a split chart is the product of the
spherical subgroups `GL_{r+1}(O_{K_w})` and `ℤ_p^×`. -/
theorem baseCoordinates_mem_level_iff (C : GeometricChart c θ) (hsplit : IsSplitAbovePrime E K p)
    (x : LocalPoints σ (rationalPrimePlace p)) :
    x ∈ c.level ↔
      (∀ w : UpperPlace E K p,
        (baseCoordinates c hsplit x).1 w ∈ sphericalSubgroup (splitPlaceField w.1) r) ∧
      (baseCoordinates c hsplit x).2 ∈ sphericalSubgroup (PadicField.rational p) 0 := by
  have hn : 0 < r + 1 := Nat.succ_pos r
  rw [mem_level_iff_upper C hn hsplit x]
  have hent : ∀ (w : UpperPlace E K p) (y : w.1.1.adicCompletion K),
      (y : (splitPlaceField w.1).Carrier) ∈
          (splitPlaceField w.1).canonicalTopologicalData.Integers ↔
        y ∈ w.1.1.adicCompletionIntegers K := fun w y =>
    mem_splitPlaceField_integers_iff w.1 (placeLabelAlgHom C hn w.1)
      (placeLabelAlgHom_mem_iff C hn w.1) y
  refine and_congr (forall_congr' fun w => ?_) ?_
  · change _ ↔ (baseCoordinates c hsplit x).1 w ∈ Conductor.integralSubgroup
      (splitPlaceField w.1).canonicalTopologicalData.Integers r
    rw [Conductor.mem_integralSubgroup]
    have hinv : ((baseCoordinates c hsplit x).1 w)⁻¹ = (baseCoordinates c hsplit x⁻¹).1 w := by
      rw [map_inv]
      rfl
    rw [hinv]
    simp only [baseCoordinates_apply]
    constructor
    · rintro h
      exact ⟨fun a b => (hent w _).mpr (h a b).1, fun a b => (hent w _).mpr (h a b).2⟩
    · rintro ⟨h1, h2⟩ a b
      exact ⟨(hent w _).mp (h1 a b), (hent w _).mp (h2 a b)⟩
  · change _ ↔ (baseCoordinates c hsplit x).2 ∈ Conductor.integralSubgroup
      (PadicField.rational p).canonicalTopologicalData.Integers 0
    rw [Conductor.mem_integralSubgroup]
    have hinv : ((baseCoordinates c hsplit x).2)⁻¹ = (baseCoordinates c hsplit x⁻¹).2 := by
      rw [map_inv]
      rfl
    rw [hinv, baseEmbedding_mem_geometricIntegers_iff, baseEmbedding_mem_geometricIntegers_iff]
    simp only [baseCoordinates_apply]
    rw [baseCoordinatesMulEquiv_snd_val, baseCoordinatesMulEquiv_snd_val]
    simp only [Matrix.scalar_apply]
    have key : ∀ y : (PadicField.rational p).Carrier,
        (∀ i j : Fin (0 + 1), Matrix.diagonal (fun _ => y) i j ∈
          (PadicField.rational p).canonicalTopologicalData.Integers) ↔
        y ∈ (PadicField.rational p).canonicalTopologicalData.Integers := by
      intro y
      constructor
      · intro h
        simpa using h 0 0
      · intro h i j
        have hi : i = 0 := Fin.ext (by have := i.2; omega)
        have hj : j = 0 := Fin.ext (by have := j.2; omega)
        subst hi hj
        simpa using h
    exact and_congr (key _).symm (key _).symm

end BaseLevel

section BaseMeasure

variable {p : ℕ} [Fact p.Prime]
variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r : ℕ}
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] baseField_properSpace

local instance splitGeneralLinearSecondCountable (F : PadicField.{uU} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m F.Carrier) :=
  padicGeneralLinear_secondCountable F m

variable (E K p r) in
/-- The product of the normalized spherical Haar measures on the product coordinates of a
split chart. -/
def baseProductHaar :
    Measure ((∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) :=
  (Measure.pi fun w : UpperPlace E K p => sphericalHaar (splitPlaceField w.1) r).prod
    (sphericalHaar (PadicField.rational p) 0)

/-- The product measure gives the hyperspecial level volume one. -/
theorem map_baseCoordinates_symm_level (C : GeometricChart c θ)
    (hsplit : IsSplitAbovePrime E K p)
    (hopen : IsOpen (c.level : Set (LocalPoints σ (rationalPrimePlace p)))) :
    Measure.map (baseCoordinates c hsplit).symm (baseProductHaar (E := E) (K := K) (p := p) (r := r))
      (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1 := by
  rw [Measure.map_apply (map_continuous _).measurable hopen.measurableSet]
  have hpre : (baseCoordinates c hsplit).symm ⁻¹'
        (c.level : Set (LocalPoints σ (rationalPrimePlace p))) =
      Set.pi Set.univ (fun w : UpperPlace E K p =>
        (sphericalOpenSubgroup (splitPlaceField w.1) r : Set _)) ×ˢ
        (sphericalOpenSubgroup (PadicField.rational p) 0 : Set _) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      SetLike.mem_coe]
    rw [baseCoordinates_mem_level_iff C hsplit, ContinuousMulEquiv.apply_symm_apply]
    rfl
  rw [hpre]
  unfold baseProductHaar
  rw [Measure.prod_prod, Measure.pi_pi]
  simp [sphericalHaar_self]

/-- A Haar measure on the group of a split chart giving the hyperspecial level volume one is the
transported product of the normalized spherical Haar measures. -/
theorem eq_map_baseCoordinates_symm (C : GeometricChart c θ) (hsplit : IsSplitAbovePrime E K p)
    (hopen : IsOpen (c.level : Set (LocalPoints σ (rationalPrimePlace p))))
    (mF : Measure (LocalPoints σ (rationalPrimePlace p))) [mF.IsHaarMeasure]
    (hF : mF (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1) :
    mF = Measure.map (baseCoordinates c hsplit).symm
      (baseProductHaar (E := E) (K := K) (p := p) (r := r)) := by
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  let ν := Measure.map (baseCoordinates c hsplit).symm
    (baseProductHaar (E := E) (K := K) (p := p) (r := r))
  have : (baseProductHaar (E := E) (K := K) (p := p) (r := r)).IsHaarMeasure := by
    unfold baseProductHaar
    have : ∀ w : UpperPlace E K p, LocallyCompactSpace
        (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) := fun w =>
      (splitPlaceField w.1).canonicalGeneralLinearLocallyCompactSpace (r + 1)
    have : LocallyCompactSpace (GeneralLinear 1 (PadicField.rational p).Carrier) :=
      (PadicField.rational p).canonicalGeneralLinearLocallyCompactSpace 1
    have h1 : (Measure.pi fun w : UpperPlace E K p =>
        sphericalHaar (splitPlaceField w.1) r).IsHaarMeasure := inferInstance
    infer_instance
  have : ν.IsHaarMeasure := (baseCoordinates c hsplit).symm.isHaarMeasure_map _
  have hscale : mF = Measure.haarScalarFactor mF ν • ν := Measure.isMulLeftInvariant_eq_smul mF ν
  have hν := map_baseCoordinates_symm_level C hsplit hopen
  have h1 := hF
  rw [hscale, Measure.smul_apply, hν] at h1
  have hc : Measure.haarScalarFactor mF ν = 1 := by
    simpa using h1
  rw [hscale, hc, one_smul]

end BaseMeasure

section FactorLevel

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (w : FinitePlacesAbove K (rationalPrimePlace p))
  (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)

/-- On one factor, integrality of all Frobenius translates of the entries of `x` and `x⁻¹` in
`ℚ̄_p` is membership of all twisted coordinates of `x` in the spherical subgroup of the factor
field. -/
theorem forall_factor_mem_iff_cyclicCoordinates {r m : ℕ}
    (cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
      (Fin (m + 1) → (factorField D w e).Carrier))
    (τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier)
    (hcoord : ∀ x (i : Fin (m + 1)),
      cc x i = factorProjection D w e ((factorFrobeniusOver D w ^ (i : ℕ)) x))
    (hshift : ∀ x (i : Fin m), cc (factorFrobeniusOver D w x) i.castSucc = cc x i.succ)
    (hwrap : ∀ x, cc (factorFrobeniusOver D w x) (Fin.last m) = τ (cc x 0))
    (hc : Continuous cc) (hc' : Continuous cc.symm)
    (x : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :
    ((∀ (k : ℕ) (a b : Fin (r + 1)), factorTensorEmbedding D w e
        ((factorFrobenius D w ^ k) ((x : Matrix _ _ _) a b)) ∈ geometricIntegers p) ∧
      (∀ (k : ℕ) (a b : Fin (r + 1)), factorTensorEmbedding D w e
        ((factorFrobenius D w ^ k) ((x⁻¹ : GeneralLinear (r + 1) _) a b)) ∈
          geometricIntegers p)) ↔
      ∀ i, cyclicProductGLCoordinates (n := r + 1) cc hc hc' x i ∈
        Correspondence.sphericalSubgroup (factorField D w e) r := by
  have h := fun z => forall_factorTensorEmbedding_mem_iff D w e cc τ hcoord hshift hwrap z
  have hinv : ∀ i, (cyclicProductGLCoordinates (n := r + 1) cc hc hc' x i)⁻¹ =
      cyclicProductGLCoordinates (n := r + 1) cc hc hc' x⁻¹ i := by
    intro i
    rw [map_inv]
    rfl
  constructor
  · rintro ⟨h1, h2⟩ i
    change _ ∈ Conductor.integralSubgroup (factorField D w e).canonicalTopologicalData.Integers r
    rw [Conductor.mem_integralSubgroup, hinv]
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [cyclicProductGLCoordinates_apply_apply]
      exact (h _).mp (fun k => h1 k a b) i
    · rw [cyclicProductGLCoordinates_apply_apply]
      exact (h _).mp (fun k => h2 k a b) i
  · intro hx
    have hx' : ∀ i, (∀ a b, cc ((x : Matrix (Fin (r + 1)) (Fin (r + 1))
          (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) a b) i ∈
          (factorField D w e).canonicalTopologicalData.Integers) ∧
        ∀ a b, cc ((x⁻¹ : GeneralLinear (r + 1) _) a b) i ∈
          (factorField D w e).canonicalTopologicalData.Integers := by
      intro i
      have hi := (Conductor.mem_integralSubgroup _ _ _).mp (hx i)
      rw [hinv] at hi
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · rw [← cyclicProductGLCoordinates_apply_apply cc hc hc']
        exact hi.1 a b
      · rw [← cyclicProductGLCoordinates_apply_apply cc hc hc']
        exact hi.2 a b
    exact ⟨fun k a b => (h _).mpr (fun i => (hx' i).1 a b) k,
      fun k a b => (h _).mpr (fun i => (hx' i).2 a b) k⟩

/-- The data provided by `exists_factorCoordinates_concordance` on one factor: twisted
coordinates of `K_w ⊗[ℚ_p] L` in the factor field with their shift and wrap relations,
continuity, and the concordance of the fundamental lemma. -/
structure SplitFactorData where
  /-- The number of coordinates is `m + 1`. -/
  m : ℕ
  /-- The degree of the factor field over `K_w`. -/
  d : ℕ
  /-- The twisted coordinates. -/
  cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
    (Fin (m + 1) → (factorField D w e).Carrier)
  /-- A generator of `Gal(L'_w / K_w)`: the automorphism of the factor field induced by the
  `(m + 1)`-st power of the tensor Frobenius `factorFrobeniusOver D w` on the chosen field
  factor, as recorded by `hcoord`, `hwrap` and `hτ`. It need not be the relative Frobenius of
  `L'_w` over `K_w`. -/
  τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier
  hmd : (m + 1) * d = localDegree p θ nfun * j
  hτ : IsCyclicAlgebra τ d
  hcoord : ∀ x (i : Fin (m + 1)),
    cc x i = factorProjection D w e ((factorFrobeniusOver D w ^ (i : ℕ)) x)
  hshift : ∀ x (i : Fin m), cc (factorFrobeniusOver D w x) i.castSucc = cc x i.succ
  hwrap : ∀ x, cc (factorFrobeniusOver D w x) (Fin.last m) = τ (cc x 0)
  hc : Continuous cc
  hc' : Continuous cc.symm
  concord : ∀ (r : ℕ) (b : SphericalHeckeAlgebra (factorField D w e) r →ₐ[ℂ]
      SphericalHeckeAlgebra (splitPlaceField w) r),
    IsUnramifiedBaseChangeHom (splitPlaceField w) (factorField D w e) d r b →
    ∀ ψ : Fin (m + 1) → SphericalHeckeAlgebra (factorField D w e) r,
      AreConcordant (factorFrobeniusOver D w) (localDegree p θ nfun * j)
        (sphericalHaar (splitPlaceField w) r)
        (Measure.map (cyclicProductGLCoordinates (n := r + 1) cc hc hc').symm
          (Measure.pi fun _ : Fin (m + 1) => sphericalHaar (factorField D w e) r))
        (fun x => ∏ i, ψ i (cyclicProductGLCoordinates (n := r + 1) cc hc hc' x i))
        ⇑(b (List.ofFn ψ).prod)

/-- Factor data exist when `K` is unramified at `p` and `e` detects integrality. -/
theorem nonempty_splitFactorData (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K) :
    Nonempty (SplitFactorData D w e) := by
  obtain ⟨m, d, cc, τ, h1, h2, h3, h4, h5, hc, hc', h6⟩ :=
    exists_factorCoordinates_concordance D w e hunr he
  exact ⟨⟨m, d, cc, τ, h1, h2, h3, h4, h5, hc, hc', h6⟩⟩

/-- The transported product of the normalized spherical Haar measures of the factor field gives
the factor level volume one. -/
theorem map_cyclicCoordinates_symm_level {r m : ℕ}
    (cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
      (Fin (m + 1) → (factorField D w e).Carrier))
    (hc : Continuous cc) (hc' : Continuous cc.symm) :
    Measure.map (cyclicProductGLCoordinates (n := r + 1) cc hc hc').symm
        (Measure.pi fun _ : Fin (m + 1) => sphericalHaar (factorField D w e) r)
      (cyclicProductGLCoordinates (n := r + 1) cc hc hc' ⁻¹'
        Set.pi Set.univ fun _ => (Correspondence.sphericalSubgroup (factorField D w e) r : Set _)) =
      1 := by
  let κ := cyclicProductGLCoordinates (n := r + 1) cc hc hc'
  have : SecondCountableTopology (GeneralLinear (r + 1) (factorField D w e).Carrier) :=
    padicGeneralLinear_secondCountable (factorField D w e) (r + 1)
  have hopen : IsOpen (Set.pi Set.univ fun _ : Fin (m + 1) =>
      (Correspondence.sphericalSubgroup (factorField D w e) r :
        Set (GeneralLinear (r + 1) (factorField D w e).Carrier))) :=
    isOpen_set_pi Set.finite_univ fun _ _ => (sphericalOpenSubgroup (factorField D w e) r).isOpen
  rw [Measure.map_apply (map_continuous κ.symm).measurable
    (hopen.preimage (map_continuous κ)).measurableSet]
  have hpre : κ.symm ⁻¹' (κ ⁻¹' Set.pi Set.univ fun _ : Fin (m + 1) =>
      (Correspondence.sphericalSubgroup (factorField D w e) r :
        Set (GeneralLinear (r + 1) (factorField D w e).Carrier))) =
      Set.pi Set.univ fun _ => (Correspondence.sphericalSubgroup (factorField D w e) r : Set _) := by
    ext y
    simp only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply]
  rw [hpre, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (sphericalHaar (factorField D w e) r) (Correspondence.sphericalSubgroup
    (factorField D w e) r : Set (GeneralLinear (r + 1) (factorField D w e).Carrier)) = 1 from
    sphericalHaar_self (factorField D w e) r, one_pow]

end FactorLevel

section ExtensionLevelCoordinates

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- The multiplier coordinate lies in the spherical subgroup of `GL_1(L)` exactly when the
images in `ℚ̄_p` of the multipliers of `δ` and `δ⁻¹` are integral. -/
theorem multiplierFactor_mem_sphericalSubgroup_iff (δ : D.ExtensionPoints) :
    D.multiplierFactor δ ∈ Correspondence.sphericalSubgroup D.extension.field 0 ↔
      D.extension.embedding.restrictScalars ℚ
          (AlgebraInvolution.Points.multiplier σ.rationalInvolution
            D.extension.field.Carrier δ : D.extension.field.Carrier) ∈ geometricIntegers p ∧
      D.extension.embedding.restrictScalars ℚ
          (AlgebraInvolution.Points.multiplier σ.rationalInvolution
            D.extension.field.Carrier δ⁻¹ : D.extension.field.Carrier) ∈
        geometricIntegers p := by
  change D.multiplierFactor δ ∈ Conductor.integralSubgroup
    D.extension.field.canonicalTopologicalData.Integers 0 ↔ _
  rw [Conductor.mem_integralSubgroup]
  have key : ∀ y : D.extension.field.Carrier,
      (∀ i j : Fin (0 + 1), Matrix.diagonal (fun _ => y) i j ∈
        D.extension.field.canonicalTopologicalData.Integers) ↔
      D.extension.embedding y ∈ geometricIntegers p := by
    intro y
    rw [← extension_mem_integers_iff D y]
    constructor
    · intro h
      simpa using h 0 0
    · intro h i j
      have hi : i = 0 := Fin.ext (by have := i.2; omega)
      have hj : j = 0 := Fin.ext (by have := j.2; omega)
      subst hi hj
      simpa using h
  have hinv : (D.multiplierFactor δ)⁻¹ = D.multiplierFactor δ⁻¹ := (map_inv _ _).symm
  rw [hinv]
  exact and_congr (key _) (key _)

/-- At a split prime, the extension level in the twisted factor coordinates: a point lies in
`D.extensionSubgroup` exactly when all twisted coordinates of its upper components lie in the
spherical subgroups of the factor fields and its multiplier coordinate lies in the spherical
subgroup of `GL_1(L)`. -/
theorem mem_extensionSubgroup_iff_factorCoordinates
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))
    (δ : D.ExtensionPoints) :
    δ ∈ D.extensionSubgroup ↔
      (∀ (w : UpperPlace E K p) i,
        cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc'
            (upperFactor D hsplit w δ) i ∈
          Correspondence.sphericalSubgroup
            (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r) ∧
      D.multiplierFactor δ ∈ Correspondence.sphericalSubgroup D.extension.field 0 := by
  rw [mem_extensionSubgroup_iff D hsplit (Nat.succ_pos r) δ,
    multiplierFactor_mem_sphericalSubgroup_iff]
  refine and_congr (forall_congr' fun w => ?_) Iff.rfl
  rw [← forall_factor_mem_iff_cyclicCoordinates D w.1 _ (F w).cc (F w).τ (F w).hcoord
    (F w).hshift (F w).hwrap (F w).hc (F w).hc' (upperFactor D hsplit w δ)]
  have hinv : upperFactor D hsplit w δ⁻¹ = (upperFactor D hsplit w δ)⁻¹ := map_inv _ _
  rw [hinv]
  constructor
  · intro h
    exact ⟨fun k a b => (h k a b).1, fun k a b => (h k a b).2⟩
  · rintro ⟨h1, h2⟩ k a b
    exact ⟨h1 k a b, h2 k a b⟩

end ExtensionLevelCoordinates

section ExtensionLevelPreimage

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] splitPlaceFieldTopology extensionFieldTopology

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

/-- The canonical topology of a factor field. -/
local instance factorFieldTopologyInst (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p) :
    TopologicalSpace (factorField D w e).Carrier :=
  (factorField D w e).canonicalTopologicalData.topology

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- The preimage of the extension level under the inverse product coordinates is the product of
the preimages of the spherical subgroups under the twisted factor coordinates and the spherical
subgroup of `GL_1(L)`. -/
theorem extensionCoordinates_symm_preimage_level
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) :
    (extensionCoordinates D hsplit).symm ⁻¹' (D.extensionSubgroup : Set D.ExtensionPoints) =
      (Set.pi Set.univ fun w : UpperPlace E K p =>
        cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc' ⁻¹'
          Set.pi Set.univ fun _ =>
            (Correspondence.sphericalSubgroup
              (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r :
              Set _)) ×ˢ
        (Correspondence.sphericalSubgroup D.extension.field 0 :
          Set (GeneralLinear 1 D.extension.field.Carrier)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    SetLike.mem_coe]
  rw [mem_extensionSubgroup_iff_factorCoordinates D hsplit F]
  have hy := (extensionCoordinates D hsplit).apply_symm_apply y
  rw [extensionCoordinates_apply] at hy
  have h1 : ∀ w, upperFactor D hsplit w ((extensionCoordinates D hsplit).symm y) = y.1 w := by
    intro w
    rw [← extensionCoordinatesMulEquiv_fst D hsplit, hy]
  have h2 : D.multiplierFactor ((extensionCoordinates D hsplit).symm y) = y.2 := by
    rw [← extensionCoordinatesMulEquiv_snd D hsplit, hy]
  simp only [h1, h2]

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

/-- A Haar measure on the group of the test datum giving the extension level volume one is the
transport of the product of Haar measures on the factors that give the factor levels volume one. -/
theorem eq_map_extensionCoordinates_symm
    (F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))
    (μ : ∀ w : UpperPlace E K p, Measure (GeneralLinear (r + 1)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)))
    [∀ w, (μ w).IsHaarMeasure]
    (hμ : ∀ w, μ w (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc' ⁻¹'
      Set.pi Set.univ fun _ => (Correspondence.sphericalSubgroup
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r : Set _)) = 1)
    (μ₁ : Measure (GeneralLinear 1 D.extension.field.Carrier)) [μ₁.IsHaarMeasure]
    (hμ₁ : μ₁ (Correspondence.sphericalSubgroup D.extension.field 0 :
      Set (GeneralLinear 1 D.extension.field.Carrier)) = 1)
    (hopen : IsOpen (D.extensionSubgroup : Set D.ExtensionPoints))
    (mU : Measure D.ExtensionPoints) [mU.IsHaarMeasure]
    (hU : mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1) :
    mU = Measure.map (extensionCoordinates D hsplit).symm ((Measure.pi μ).prod μ₁) := by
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
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  have := fun w : UpperPlace E K p => (factorGeneralLinear_locallyCompact_t2 D w.1 (r + 1)).1
  have := D.extension.localData.generalLinearLocallyCompactSpace 1
  have hscK : ∀ w : UpperPlace E K p, SecondCountableTopology (splitPlaceField w.1).Carrier := by
    intro w
    have := (splitPlaceField w.1).canonicalTopologicalData.moduleTopology
    have := (splitPlaceField w.1).finiteDimensional
    exact secondCountable_of_isModuleTopology ℚ_[p] (splitPlaceField w.1).Carrier
  have hscKL : ∀ w : UpperPlace E K p, SecondCountableTopology
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) := by
    intro w
    have := hscK w
    have := factor_moduleFinite D w.1
    have : IsTopologicalRing (splitPlaceField w.1).Carrier := splitPlaceField_isTopologicalRing w.1
    exact secondCountable_of_isModuleTopology (splitPlaceField w.1).Carrier _
  have := fun w : UpperPlace E K p =>
    @Langlands.Automorphic.generalLinear_secondCountableTopology _ _ _ _ (hscKL w) (r + 1)
  have := Langlands.Automorphic.generalLinear_secondCountableTopology
    D.extension.field.Carrier 1
  refine eq_map_symm_of_measure_eq_one (extensionCoordinates D hsplit) mU _ _
    hopen.measurableSet hU ?_
  rw [extensionCoordinates_symm_preimage_level D hsplit F, Measure.prod_prod, Measure.pi_pi]
  simp [hμ, hμ₁]

end ExtensionLevelPreimage

end Langlands.Shimura.KottwitzLocal

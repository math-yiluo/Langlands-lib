import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Radical.Basic
import Langlands.BaseChange.SemisimpleOrbitalVanishing
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts
import Langlands.TraceFormula.PiOrbitalProductFormula
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Orbital vanishing at semisimple non-norms of the split unramified charts -/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem lmul_isSemisimple_of_map_conj_diagonal {F L : Type*} [Field F] [Field L]
    {n : ℕ} (ι : F →+* L) (x : Matrix (Fin n) (Fin n) F) (z : GeneralLinear n L)
    (a : Fin n → L)
    (h : (z⁻¹ : GeneralLinear n L).val * x.map ι * z.val = Matrix.diagonal a) :
    (Algebra.lmul F _ x).IsSemisimple := by
  let : Algebra F L := ι.toAlgebra
  let e₀ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) L :=
    { toRingHom := ι.mapMatrix
      commutes' := fun t => Matrix.map_algebraMap t ι (map_zero _) rfl }
  let c := MulSemiringAction.toAlgEquiv F (Matrix (Fin n) (Fin n) L) (ConjAct.toConjAct z⁻¹)
  let e := c.toAlgHom.comp e₀
  have he : Function.Injective e := c.injective.comp (fun M N heq => by
    ext i k
    exact ι.injective (congrArg (fun m : Matrix (Fin n) (Fin n) L => m i k) heq))
  let d : (Fin n → L) →ₐ[F] Matrix (Fin n) (Fin n) L := Matrix.diagonalAlgHom F
  let : StrongNormalizationMonoid (Polynomial F) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let q := UniqueFactorizationMonoid.radical x.charpoly
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := q)
    UniqueFactorizationMonoid.squarefree_radical
  have hn : IsNilpotent (Polynomial.aeval x q) := by
    obtain ⟨k, hk⟩ :=
      UniqueFactorizationMonoid.exists_dvd_radical_self_pow (Matrix.charpoly_monic x).ne_zero
    refine ⟨k, ?_⟩
    rw [← map_pow]
    simpa [q, Matrix.aeval_self_charpoly] using Polynomial.aeval_dvd (x := x) hk
  have hmap : e (Polynomial.aeval x q) = d (Polynomial.aeval a q) := by
    calc
      _ = Polynomial.aeval (e x) q := (Polynomial.aeval_algHom_apply e x q).symm
      _ = Polynomial.aeval (d a) q := congrArg (fun y => Polynomial.aeval y q) h
      _ = _ := Polynomial.aeval_algHom_apply d a q
  have hdiag : IsNilpotent (Polynomial.aeval a q) := by
    have h' := hn.map e
    rw [hmap] at h'
    obtain ⟨k, hk⟩ := h'
    refine ⟨k, Matrix.diagonal_injective ?_⟩
    change d ((Polynomial.aeval a q) ^ k) = d 0
    simpa only [map_pow, map_zero] using hk
  rw [Polynomial.aeval_algHom_apply]
  have hq : Polynomial.aeval x q = 0 := he (hmap.trans (by rw [hdiag.eq_zero, map_zero, map_zero]))
  rw [hq, map_zero]

section Coordinates

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

omit [IsScalarTower E K A] in
private theorem factor_lmul_isSemisimple (C : GeometricChart c θ)
    (hsplit : IsSplitAbovePrime E K p) {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hs : IsSemisimple C gamma) (hx : IsStablyConjugate gamma x) (w : UpperPlace E K p) :
    (Algebra.lmul (splitPlaceField w.1).Carrier _ ((baseCoordinates c hsplit x).1 w).val).IsSemisimple := by
  classical
  obtain ⟨w, hw⟩ := w
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ w
  obtain ⟨g, hg⟩ := hs
  obtain ⟨k, hk⟩ := hx
  let b := k * g
  have hb : b⁻¹ * baseGeometricPoints x * b = g⁻¹ * baseGeometricPoints gamma * g := by
    rw [← hk]
    dsimp [b]
    group
  let ev : (PadicAlgCl p ⊗[ℚ] A) →+* Matrix (Fin (r + 1)) (Fin (r + 1)) (PadicAlgCl p) :=
    (Pi.evalRingHom _ i).comp C.coordinates.toRingHom
  let z := Units.map ev.toMonoidHom b.1.1
  let M := pointMatrices C (AlgHom.id ℚ _) (b⁻¹ * baseGeometricPoints x * b) i
  have hd : M = Matrix.diagonal (fun l => M l l) := by
    ext l m
    by_cases h : l = m
    · subst m
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h]
      change pointMatrices C (AlgHom.id ℚ _) (b⁻¹ * baseGeometricPoints x * b) i l m = 0
      rw [hb]
      exact hg i l m h
  have he : M = (z⁻¹).val * pointMatrices C (AlgHom.id ℚ _) (baseGeometricPoints x) i * z.val := by
    simp only [M, pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    change ev ((b⁻¹ * baseGeometricPoints x * b).1.1 : PadicAlgCl p ⊗[ℚ] A) = _
    change ev ((b.1.1⁻¹).val * (baseGeometricPoints x).1.1.val * b.1.1.val) = _
    rw [map_mul, map_mul]
    rfl
  rw [pointMatrices_baseGeometricPoints] at he
  exact lmul_isSemisimple_of_map_conj_diagonal (C.placeEmbedding i) _ z _ (he.symm.trans hd)

end Coordinates

attribute [local instance] padicFieldCharZero
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n F.Carrier) :=
  padicGeneralLinear_secondCountable F n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearLocallyCompactSpace n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (r : ℕ) :
    (sphericalHaar F r).IsMulRightInvariant := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

private theorem exists_spherical_compatible {p : ℕ} [Fact p.Prime] (F : PadicField p) (r : ℕ)
    (x : GeneralLinear (r + 1) F.Carrier) :
    ∃ (m : Measure (twistedCentralizer (MonoidHom.id _) x)) (_ : m.IsHaarMeasure)
      (_ : m.IsMulRightInvariant)
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))),
      IsCompatible _ (sphericalHaar F r) m ν := by
  let H := twistedCentralizer (MonoidHom.id _) x
  have hH := isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id x
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let m : Measure H := Measure.haar
  have : m.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let M := Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier
  let : IsModuleTopology F.Carrier M :=
    inferInstanceAs (IsModuleTopology F.Carrier (Fin (r + 1) → Fin (r + 1) → F.Carrier))
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing F.Carrier M
  have hm : m.IsMulRightInvariant := ordinaryCentralizer_isMulRightInvariant F.Carrier x m
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH (sphericalHaar F r) m
  exact ⟨m, inferInstance, hm, ν, hν⟩

section SplitChart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower
attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
attribute [local instance] baseField_properSpace

private theorem singularOrbitalVanishingAt_of_split
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hs : IsSemisimple D.geometric gamma) :
    SingularOrbitalVanishingAt B gamma := by
  classical
  intro hnone x hx mF hF _ hmF mx _ _ nx hcx _
  let F (w : UpperPlace E K p) :
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1) :=
    (nonempty_splitFactorData D w.1 _ D.cmUnramified
      (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)).some
  have := nonempty_upperPlace hsplit
  choose b hb using fun w : UpperPlace E K p =>
    (unramifiedBaseChangeHom p (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r).exists
  obtain ⟨b₁, hb₁⟩ := (unramifiedBaseChangeHom p (PadicField.rational p) D.extension.field
    (localDegree p θ nfun * j) 0).exists
  let fw (w : UpperPlace E K p) : SchwartzBruhat (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) :=
    (b w (List.ofFn (factorTestFunction D hsplit F w)).prod).val
  let f₁ : SchwartzBruhat (GeneralLinear 1 (PadicField.rational p).Carrier) :=
    (b₁ (multiplierTestFunction D)).val
  let e := (baseCoordinates c hsplit).symm
  let y := e.symm x
  let Cw (w : UpperPlace E K p) := twistedCentralizer (MonoidHom.id _) (y.1 w)
  let Cπ := twistedCentralizer (MonoidHom.id _) y.1
  let C₁ := twistedCentralizer (MonoidHom.id _) y.2
  have hCw (w : UpperPlace E K p) :
      IsClosed (Cw w : Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) :=
    isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id (y.1 w)
  have hCπ := isClosed_of_forall_mem_iff Cw Cπ (mem_twistedCentralizer_pi y.1) hCw
  have hC₁ := isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id y.2
  choose mw hmw hmwR νw hνw using fun w : UpperPlace E K p =>
    exists_spherical_compatible (splitPlaceField w.1) r (y.1 w)
  let μw (w : UpperPlace E K p) := sphericalHaar (splitPlaceField w.1) r
  obtain ⟨mπ, hmπ, hmπR, _, νπ, hνπ, hprod⟩ :=
    exists_compatible_piLeftQuotient Cw Cπ (mem_twistedCentralizer_pi y.1) hCw μw mw hmw hmwR νw hνw
  obtain ⟨m₁, hm₁, hm₁R, ν₁, hν₁⟩ := exists_spherical_compatible (PadicField.rational p) 0 y.2
  have : ∀ w, SigmaFinite (νw w) := fun w => by
    let : (νw w).Regular := (hνw w).regular
    let := leftQuotient_locallyCompactSpace (Cw w)
    let := (leftQuotient_isOpenQuotientMap (Cw w)).secondCountableTopology
    infer_instance
  have hπ := orbitalIntegral_piTensor y.1 νπ νw hprod fw
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  let : LocallyCompactSpace Cπ := hCπ.locallyCompactSpace
  let : SecondCountableTopology Cπ := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace C₁ := hC₁.locallyCompactSpace
  let : SecondCountableTopology C₁ := IsEmbedding.subtypeVal.secondCountableTopology
  let hθ : ∀ z, MonoidHom.id _ (e z) = e (MonoidHom.id _ z.1, MonoidHom.id _ z.2) :=
    fun _ => rfl
  have hP := twistedOrbitalProduct e (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) hθ x
    (Measure.pi μw) (sphericalHaar (PadicField.rational p) 0) mπ m₁ νπ ν₁ hCπ hC₁ hνπ hν₁
  let m₀ := twistedCentralizerProductMeasure e (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
    hθ x mπ m₁
  let ν₀ := twistedOrbitProductMeasure e (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
    hθ x νπ ν₁
  have hν₀ : IsCompatible _ mF m₀ ν₀ := by
    rw [eq_map_baseCoordinates_symm D.geometric hsplit D.baseOpen mF hmF]
    exact hP.1
  have htest : complexHeckeFunction B.fj = fun g =>
      SchwartzBruhat.piTensor fw (e.symm g).1 * f₁ (e.symm g).2 := by
    funext g
    have h := complexHeckeFunction_fj_eq_splitProductBaseChange D hsplit F B b hb b₁ hb₁ (e.symm g)
    change complexHeckeFunction B.fj (e (e.symm g)) = _ at h
    rw [e.apply_symm_apply] at h
    exact h
  have hzero : twistedOrbitalIntegral (MonoidHom.id _) x ν₀ (complexHeckeFunction B.fj) = 0 := by
    rw [htest, hP.2 (SchwartzBruhat.piTensor fw) f₁]
    change orbitalIntegral y.1 νπ (SchwartzBruhat.piTensor fw) * orbitalIntegral y.2 ν₁ f₁ = 0
    rw [hπ]
    by_cases h₁ : IsNorm D.extension.frobenius (localDegree p θ nfun * j) y.2
    · have hnotAll : ¬ ∀ w : UpperPlace E K p, IsNorm (factorFrobeniusOver D w.1)
          (localDegree p θ nfun * j) (y.1 w) :=
        fun h => hnone (exists_isNormOf_of_isNorm_baseCoordinates D hsplit hx h h₁)
      obtain ⟨w, hn⟩ := not_forall.mp hnotAll
      have hcyc := isCyclicAlgebra_factorFrobeniusOver D w.1
      have hss := factor_lmul_isSemisimple D.geometric hsplit hs hx w
      have hvan := ((F w).concord r (b w) (hb w) (factorTestFunction D hsplit F w)).1
      have : (mw w).IsHaarMeasure := hmw w
      have : (mw w).IsMulRightInvariant := hmwR w
      have hw := generalLinear_semisimpleOrbitalIntegral_eq_zero_of_regular_nonNorm hcyc
        (y.1 w) hss hn (fw w) (μw w) hvan (mw w) (νw w) (hνw w)
      change orbitalIntegral (y.1 w) (νw w) (fw w) = 0 at hw
      rw [Finset.prod_eq_zero (Finset.mem_univ w) hw, zero_mul]
    · let : Algebra (PadicField.rational p).Carrier D.extension.field.Carrier :=
        D.extension.field.algebra
      have : IsScalarTower (Padic p) (PadicField.rational p).Carrier D.extension.field.Carrier :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hσ : IsCyclicAlgebra D.extension.frobenius (localDegree p θ nfun * j) := D.extension.cyclic
      have hram : D.extension.field.canonicalTopologicalData.ramificationIndex =
          (PadicField.rational p).canonicalTopologicalData.ramificationIndex := by
        rw [extension_canonical_ramificationIndex, rational_canonical_ramificationIndex]
      have hv := (fundamentalLemma p (PadicField.rational p) D.extension.field
        D.extension.frobenius (localDegree p θ nfun * j) 0 hσ hram b₁ hb₁
        (multiplierTestFunction D)).1 y.2 (isRegularSemisimple_generalLinear_one y.2) h₁ m₁ ν₁ hν₁
      rw [show orbitalIntegral y.2 ν₁ f₁ = 0 from hv, mul_zero]
  let C := twistedCentralizer (MonoidHom.id _) x
  have hC := isClosed_twistedCentralizer_of_continuous (MonoidHom.id _) continuous_id x
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  have : m₀.IsMulRightInvariant := by dsimp [m₀]; infer_instance
  have : IsFiniteMeasureOnCompacts m₀ := by dsimp [m₀]; infer_instance
  have : m₀.IsOpenPosMeasure := by dsimp [m₀]; infer_instance
  obtain ⟨a, _, ha⟩ := exists_eq_smul_of_isMulRightInvariant mx m₀
  have hn := hcx.smul_eq_smul hC hν₀ (a := 1) (one_smul _ _).symm ha
  rw [one_smul] at hn
  rw [← hn, twistedOrbitalIntegral, integral_smul_nnreal_measure]
  exact smul_eq_zero_of_right _ hzero

end SplitChart

/-- At every semisimple non-norm of a split chart, all orbital integrals of the base
change test function on its stable class vanish. -/
theorem splitChartSingularOrbitalVanishing :
    SplitChartSingularOrbitalVanishingStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B _ _ _ gamma hs
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos D.rank_pos).symm⟩
  exact singularOrbitalVanishingAt_of_split D hsplit B hs

end Langlands.Shimura.KottwitzLocal

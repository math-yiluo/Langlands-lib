import Langlands.Shimura.Unitary.HarrisClozelAssociatedStableMatching
import Langlands.Shimura.Unitary.HarrisClozelSplitPlaceMatching
import Langlands.Shimura.Unitary.NonsplitCompletionChart
import Langlands.Shimura.Unitary.SplitSymmetricCondition

/-! # Stable matching of the Harris division datum at a nonsplit place

At a finite place `u` of the totally real field `E` that does not split in the CM field `F` and
at which the division datum `D` is quasi-split (`FiniteUnitary.IsQuasiSplitAt`), the algebra
`E_u ⊗_E A` with its involution is `M_n(F_w)` with `X ↦ J c(X)ᵀ J`, where `w` is the unique place
of `F` above `u` and `c` is the conjugation of `F_w / E_u`. This module builds that chart and
carries the association of functions in the matrix model (`ClozelPadicPlace.IsAssociated`) to
the stable matching `IsPlaceFactorStableMatching` of the datum at `u`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.ClozelPadicPlace Langlands.Shimura.FiniteUnitary
open scoped TensorProduct Matrix Langlands.Global.AdelicFunctoriality.FiniteExtension
open NumberField

namespace Langlands.Shimura.HarrisClozel

open scoped PlaceFactor

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

section MatrixModel

variable {R C L : Type*} [Field R] [CommRing C] [Algebra R C] [Field L] [Algebra R L] {n : ℕ}

/-- An isomorphism of coefficient algebras carries the Gram matrix of `maxWittAdjoint` to the
antidiagonal matrix `J`. -/
theorem mapMatrix_maxWittGram (Z : C ≃ₐ[R] L) :
    Z.mapMatrix (maxWittGram C n) = antidiagonal n := by
  ext i j
  simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, maxWittGram, antidiagonal,
    Matrix.of_apply]
  by_cases h : i.rev = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- An isomorphism of coefficient algebras `Z : C ≃ L` intertwining an involution `s` of `C`
with an automorphism `c` of `L` carries the adjoint `maxWittAdjoint s n` to the quasi-split
involution `X ↦ J c(X)ᵀ J`. -/
theorem mapMatrix_maxWittAdjoint (Z : C ≃ₐ[R] L) (s : AlgebraInvolution R C) (c : L ≃ₐ[R] L)
    (hc : ∀ x, c (c x) = x) (hZ : ∀ z, Z (s z) = c (Z z)) (M : Matrix (Fin n) (Fin n) C) :
    Z.mapMatrix (maxWittAdjoint s n M) = quasiSplitInvolution n c hc (Z.mapMatrix M) := by
  rw [maxWittAdjoint_formula, map_mul, map_mul, mapMatrix_maxWittGram]
  change _ = antidiagonal n * ((Z.mapMatrix M).map c)ᵀ * antidiagonal n
  congr 2
  ext i j
  simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
    matrixTranspose_apply, hZ]

end MatrixModel

section Nonsplit

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

variable (u : Langlands.Global.FinitePlace E) (hu : ¬ IsSplitPlace E F u)

/-- The conjugation of `F_w / E_u` at the unique place `w` of `F` above a place `u` of `E` that
does not split in `F`: the extension of the conjugation of `F / E`. -/
def nonsplitConj :
    FiniteCompletion F (placeAbove F u).val ≃ₐ[FiniteCompletion E u]
      FiniteCompletion F (placeAbove F u).val :=
  uniquePlaceCompletionAutEquiv (placeAbove F u) (eq_placeAbove_of_nonsplit u hu)
    (cmConjugation E F)

/-- Evaluation of the completed center at `w` carries the local conjugation to `nonsplitConj`. -/
theorem nonsplitConj_centerEquiv (z : LocalCenter E F u) :
    nonsplitConj u hu (nonsplitCompletionCenterEquiv u hu z) =
      nonsplitCompletionCenterEquiv u hu (localConjugation E F u z) :=
  (nonsplitCompletionCenterEquiv_conjugation u hu z).symm

theorem nonsplitConj_involutive (x : FiniteCompletion F (placeAbove F u).val) :
    nonsplitConj u hu (nonsplitConj u hu x) = x := by
  obtain ⟨z, rfl⟩ := (nonsplitCompletionCenterEquiv u hu).surjective x
  rw [nonsplitConj_centerEquiv, nonsplitConj_centerEquiv, AlgebraInvolution.apply_apply]

theorem nonsplitConj_ne_refl : nonsplitConj u hu ≠ AlgEquiv.refl := by
  intro h
  obtain ⟨z, hz⟩ := exists_localConjugation_ne (K := F) u
  apply hz
  apply (nonsplitCompletionCenterEquiv u hu).injective
  rw [← nonsplitConj_centerEquiv, h]
  rfl

variable (hqs : IsQuasiSplitAt D.toSecondKindInvolution n u)

/-- The chart `E_u ⊗_E A ≃ M_n(F_w)` at a place `u` of `E` not split in `F` at which `D` is
quasi-split: a chart given by `IsQuasiSplitAt` (chosen), followed by the evaluation
`nonsplitCompletionCenterEquiv` of the completed center at the place `w` above `u`. -/
def nonsplitPlaceChart :
    u.adicCompletion E ⊗[E] A ≃ₐ[u.adicCompletion E]
      Matrix (Fin n) (Fin n) (FiniteCompletion F (placeAbove F u).val) :=
  hqs.choose.trans (nonsplitCompletionCenterEquiv u hu).mapMatrix

/-- The chart carries the involution of `D` to the quasi-split involution `X ↦ J c(X)ᵀ J`. -/
theorem nonsplitPlaceChart_involution (x : u.adicCompletion E ⊗[E] A) :
    nonsplitPlaceChart D u hu hqs (D.involution.baseChange (u.adicCompletion E) x) =
      quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)
        (nonsplitPlaceChart D u hu hqs x) := by
  have h := hqs.choose_spec.2 x
  change (nonsplitCompletionCenterEquiv u hu).mapMatrix
    (hqs.choose (localInvolution D.toSecondKindInvolution u x)) = _
  rw [h]
  exact mapMatrix_maxWittAdjoint _ _ _ _ (nonsplitCompletionCenterEquiv_conjugation u hu) _

/-- The chart is the identity on the center `F`. -/
theorem nonsplitPlaceChart_center (k : F) :
    nonsplitPlaceChart D u hu hqs ((1 : u.adicCompletion E) ⊗ₜ[E] algebraMap F A k) =
      algebraMap (FiniteCompletion F (placeAbove F u).val)
        (Matrix (Fin n) (Fin n) (FiniteCompletion F (placeAbove F u).val))
        (algebraMap F (FiniteCompletion F (placeAbove F u).val) k) := by
  have h := hqs.choose_spec.1 ((1 : FiniteCompletion E u) ⊗ₜ[E] k)
  rw [localCenterMap_tmul] at h
  change (nonsplitCompletionCenterEquiv u hu).mapMatrix
    (hqs.choose ((1 : FiniteCompletion E u) ⊗ₜ[E] algebraMap F A k)) = _
  rw [h]
  refine Matrix.ext fun i j => ?_
  simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
    Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  split_ifs
  · rw [nonsplitCompletionCenterEquiv_apply, completedCenterMap_tmul, map_one, one_mul]
  · exact map_zero _

/-- `F_w` has the module topology over `E_u`. -/
theorem nonsplitCompletion_isModuleTopology :
    IsModuleTopology (u.adicCompletion E) (FiniteCompletion F (placeAbove F u).val) := by
  have : FiniteDimensional (u.adicCompletion E) (FiniteCompletion F (placeAbove F u).val) :=
    FiniteExtension.local_finite u (placeAbove F u).val
  let : NontriviallyNormedField (u.adicCompletion E) :=
    Valued.toNontriviallyNormedField (u.adicCompletion E) (WithZero (Multiplicative ℤ))
  exact isModuleTopologyOfFiniteDimensional

theorem continuous_nonsplitPlaceChart [FiniteDimensional E A] :
    Continuous (nonsplitPlaceChart D u hu hqs) := by
  have := nonsplitCompletion_isModuleTopology (F := F) u
  have : IsModuleTopology (u.adicCompletion E)
      (Matrix (Fin n) (Fin n) (FiniteCompletion F (placeAbove F u).val)) :=
    inferInstanceAs (IsModuleTopology (u.adicCompletion E)
      (Fin n → Fin n → FiniteCompletion F (placeAbove F u).val))
  exact IsModuleTopology.continuous_of_linearMap
    (nonsplitPlaceChart D u hu hqs).toLinearEquiv.toLinearMap

theorem continuous_nonsplitPlaceChart_symm [FiniteDimensional E A] :
    Continuous (nonsplitPlaceChart D u hu hqs).symm := by
  have := nonsplitCompletion_isModuleTopology (F := F) u
  have : IsModuleTopology (u.adicCompletion E)
      (Matrix (Fin n) (Fin n) (FiniteCompletion F (placeAbove F u).val)) :=
    inferInstanceAs (IsModuleTopology (u.adicCompletion E)
      (Fin n → Fin n → FiniteCompletion F (placeAbove F u).val))
  exact IsModuleTopology.continuous_of_linearMap
    (nonsplitPlaceChart D u hu hqs).symm.toLinearEquiv.toLinearMap

/-- `GL_n(F_w) ≃ (E_u ⊗_E A)ˣ` as topological groups, from `nonsplitPlaceChart`. -/
def nonsplitPlaceUnitsEquiv [FiniteDimensional E A] :
    GeneralLinear n (FiniteCompletion F (placeAbove F u).val) ≃ₜ*
      (u.adicCompletion E ⊗[E] A)ˣ where
  toMulEquiv := Units.mapEquiv (nonsplitPlaceChart D u hu hqs).symm.toRingEquiv.toMulEquiv
  continuous_toFun := Continuous.units_map _ (continuous_nonsplitPlaceChart_symm D u hu hqs)
  continuous_invFun := Continuous.units_map _ (continuous_nonsplitPlaceChart D u hu hqs)

theorem nonsplitPlaceUnitsEquiv_val [FiniteDimensional E A]
    (x : GeneralLinear n (FiniteCompletion F (placeAbove F u).val)) :
    ((nonsplitPlaceUnitsEquiv D u hu hqs x : (u.adicCompletion E ⊗[E] A)ˣ) :
      u.adicCompletion E ⊗[E] A) = (nonsplitPlaceChart D u hu hqs).symm x.val :=
  rfl

theorem nonsplitPlaceUnitsEquiv_symm_val [FiniteDimensional E A]
    (y : (u.adicCompletion E ⊗[E] A)ˣ) :
    ((nonsplitPlaceUnitsEquiv D u hu hqs).symm y).val =
      nonsplitPlaceChart D u hu hqs y :=
  rfl

/-- The units chart carries the twist `g ↦ σ(g)⁻¹` of the quasi-split involution to the twist
`placeFactorTwist D u`. -/
theorem nonsplitPlaceUnitsEquiv_twist [FiniteDimensional E A]
    (x : GeneralLinear n (FiniteCompletion F (placeAbove F u).val)) :
    nonsplitPlaceUnitsEquiv D u hu hqs
        ((quasiSplitInvolution n (nonsplitConj u hu)
          (nonsplitConj_involutive u hu)).inverseUnits.toMonoidHom x) =
      placeFactorTwist D u (nonsplitPlaceUnitsEquiv D u hu hqs x) := by
  apply Units.ext
  rw [nonsplitPlaceUnitsEquiv_val]
  change (nonsplitPlaceChart D u hu hqs).symm
      (quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)
        (x⁻¹).val) =
    D.involution.baseChange (u.adicCompletion E)
      ((nonsplitPlaceUnitsEquiv D u hu hqs x⁻¹ : (u.adicCompletion E ⊗[E] A)ˣ) :
        u.adicCompletion E ⊗[E] A)
  rw [nonsplitPlaceUnitsEquiv_val]
  apply (nonsplitPlaceChart D u hu hqs).injective
  rw [AlgEquiv.apply_symm_apply, nonsplitPlaceChart_involution, AlgEquiv.apply_symm_apply]

/-- `U(E_u) ≃ U_J(F_w / E_u)`: the unitary group of the base change of the involution of `D` and
the quasi-split unitary group, as topological groups. -/
def nonsplitPlaceUnitaryEquiv [FiniteDimensional E A] :
    (quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)).unitary ≃ₜ*
      (D.involution.baseChange (u.adicCompletion E)).unitary :=
  fixedPointsContinuousEquiv
    (θ := (quasiSplitInvolution n (nonsplitConj u hu)
      (nonsplitConj_involutive u hu)).inverseUnits.toMonoidHom)
    (j := (quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)).unitary.subtype)
    (θ₂ := placeFactorTwist D u)
    (j₂ := (D.involution.baseChange (u.adicCompletion E)).unitary.subtype)
    (nonsplitPlaceUnitsEquiv D u hu hqs) (nonsplitPlaceUnitsEquiv_twist D u hu hqs)
    IsEmbedding.subtypeVal (fun c hc => ⟨⟨c, hc.symm⟩, rfl⟩) (fun v => v.2.symm)
    IsEmbedding.subtypeVal (exists_placeFactorUnitary_eq D u) (placeFactorTwist_unitary D u)

theorem nonsplitPlaceUnitaryEquiv_apply [FiniteDimensional E A]
    (v : (quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)).unitary) :
    ((nonsplitPlaceUnitaryEquiv D u hu hqs v :
      (D.involution.baseChange (u.adicCompletion E)).unitary) : (u.adicCompletion E ⊗[E] A)ˣ) =
      nonsplitPlaceUnitsEquiv D u hu hqs v :=
  fixedPointsContinuousEquiv_apply
    (θ := (quasiSplitInvolution n (nonsplitConj u hu)
      (nonsplitConj_involutive u hu)).inverseUnits.toMonoidHom)
    (j := (quasiSplitInvolution n (nonsplitConj u hu) (nonsplitConj_involutive u hu)).unitary.subtype)
    (θ₂ := placeFactorTwist D u)
    (j₂ := (D.involution.baseChange (u.adicCompletion E)).unitary.subtype)
    (nonsplitPlaceUnitsEquiv D u hu hqs) (nonsplitPlaceUnitsEquiv_twist D u hu hqs)
    IsEmbedding.subtypeVal (fun c hc => ⟨⟨c, hc.symm⟩, rfl⟩) (fun v => v.2.symm)
    IsEmbedding.subtypeVal (exists_placeFactorUnitary_eq D u) (placeFactorTwist_unitary D u) v

/-- The image of the point `1 ⊗ a` of a regular `a` in `GL_n(F_w)` is regular semisimple: its
characteristic polynomial is the reduced characteristic polynomial of `a`. -/
theorem isRegularSemisimple_nonsplitPlacePoint [FiniteDimensional E A] {a : Aˣ}
    (hreg : JacquetLanglands.IsRegular F A a) :
    JacquetLanglands.IsRegularSemisimple
      ((nonsplitPlaceUnitsEquiv D u hu hqs).symm (placeFactorPoint u a)) := by
  have h := reducedCharpoly_eq_of_centerCompatibleChart (K := F) D.dimension
    (nonsplitPlaceChart D u hu hqs).toAlgHom (nonsplitPlaceChart D u hu hqs).surjective
    (nonsplitPlaceChart_center D u hu hqs) (a : A)
  change ((nonsplitPlaceChart D u hu hqs).toAlgHom
    ((1 : u.adicCompletion E) ⊗ₜ[E] (a : A))).charpoly.Separable
  rw [← h]
  exact hreg.map

/-- The twist of `(E_u ⊗_E A)ˣ` is continuous. -/
theorem continuous_placeFactorTwist [FiniteDimensional E A] :
    Continuous (placeFactorTwist D u) := by
  have hσ : Continuous (D.involution.baseChange (u.adicCompletion E)) :=
    IsModuleTopology.continuous_of_linearMap (D.involution.baseChange (u.adicCompletion E)).linear
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact hσ.comp Units.continuous_coe_inv
  · exact hσ.comp Units.continuous_val

/-- **Stable matching at a nonsplit quasi-split place.** Let `v` be a place of `E` above the prime
`q` that does not split in `F`, at which `D` is quasi-split, and let `w` be the place of `F` above
`v`. If `φ` on `GL_n(F_w)` and `f` on the quasi-split unitary group `U_J(F_w / E_v)` are associated
(`ClozelPadicPlace.IsAssociated`, Clozel 1991, (4.15)(i)) for Haar measures `μG` and `μU`, then
`φ` and `f`, carried to `(E_v ⊗_E A)ˣ` and to the unitary group of `D` at `v` by the chart
`nonsplitPlaceChart`, match stably for the image measures, for every point of the fibre and all
representatives. -/
theorem isPlaceFactorStableMatching_nonsplit [FiniteDimensional E A] {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    (q : Langlands.Global.FinitePlace ℚ) (v : FinitePlacesAbove E q)
    (hv : ¬ IsSplitPlace E F v.1) (hqsv : IsQuasiSplitAt D.toSecondKindInvolution n v.1)
    [MeasurableSpace (GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val))]
    [BorelSpace (GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val))]
    {μG : Measure (GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val))}
    [μG.IsHaarMeasure]
    {μU : Measure (quasiSplitInvolution n (nonsplitConj v.1 hv)
      (nonsplitConj_involutive v.1 hv)).unitary} [μU.IsHaarMeasure]
    {φ : GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val) → ℂ}
    {f : (quasiSplitInvolution n (nonsplitConj v.1 hv) (nonsplitConj_involutive v.1 hv)).unitary →
      ℂ}
    (hA : IsAssociated (quasiSplitInvolution n (nonsplitConj v.1 hv)
      (nonsplitConj_involutive v.1 hv)) μG μU φ f) :
    IsPlaceFactorStableMatching D ha hreg q v
      (Measure.map (nonsplitPlaceUnitsEquiv D v.1 hv hqsv) μG)
      (Measure.map (nonsplitPlaceUnitaryEquiv D v.1 hv hqsv) μU)
      (φ ∘ (nonsplitPlaceUnitsEquiv D v.1 hv hqsv).symm)
      (f ∘ (nonsplitPlaceUnitaryEquiv D v.1 hv hqsv).symm) := by
  intro y₂ hy₂ rD₂ rU₂ gU₂ hgU₂
  have : LocallyCompactSpace (v.1.adicCompletion E) :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace E v.1
  have : SecondCountableTopology (v.1.adicCompletion E) :=
    finiteCompletion_secondCountableTopology E v.1
  obtain ⟨h1, h2, h3⟩ := finiteAlgebraUnits_topology (P := v.1.adicCompletion E)
    (B := v.1.adicCompletion E ⊗[E] A)
  let σq := quasiSplitInvolution n (nonsplitConj v.1 hv) (nonsplitConj_involutive v.1 hv)
  let eG := nonsplitPlaceUnitsEquiv D v.1 hv hqsv
  let eH := nonsplitPlaceUnitaryEquiv D v.1 hv hqsv
  let p : GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val) :=
    eG.symm (placeFactorPoint v.1 a)
  have hθe : ∀ x, eG (σq.inverseUnits.toMonoidHom x) = placeFactorTwist D v.1 (eG x) :=
    nonsplitPlaceUnitsEquiv_twist D v.1 hv hqsv
  have hpe : eG p = placeFactorPoint v.1 a := eG.apply_symm_apply _
  have hje : ∀ g, eG (σq.unitary.subtype g) =
      (D.involution.baseChange (v.1.adicCompletion E)).unitary.subtype (eH g) :=
    fun g => (nonsplitPlaceUnitaryEquiv_apply D v.1 hv hqsv g).symm
  have hθe' : ∀ x, eG.symm (placeFactorTwist D v.1 x) = σq.inverseUnits.toMonoidHom (eG.symm x) :=
    fun x => eG.injective (by rw [hθe, eG.apply_symm_apply, eG.apply_symm_apply])
  have hje' : ∀ g, eG.symm ((D.involution.baseChange (v.1.adicCompletion E)).unitary.subtype g) =
      σq.unitary.subtype (eH.symm g) :=
    fun g => eG.injective (by rw [eG.apply_symm_apply, hje, eH.apply_symm_apply])
  have hθ : ∀ c, σq.inverseUnits.toMonoidHom (σq.inverseUnits.toMonoidHom c) = c :=
    fun c => eG.injective (by rw [hθe, hθe, placeFactorTwist_involutive])
  have hp : σq.inverseUnits.toMonoidHom p = p :=
    eG.injective (by rw [hθe, hpe, placeFactorTwist_point D ha v.1])
  have hC : ∀ c d : GeneralLinear n (FiniteCompletion F (placeAbove F v.1).val),
      Commute c p → Commute d p → Commute c d := by
    intro c d hc hd
    have hc' : Commute (eG c) (placeFactorPoint v.1 a) := by rw [← hpe]; exact hc.map eG
    have hd' : Commute (eG d) (placeFactorPoint v.1 a) := by rw [← hpe]; exact hd.map eG
    have hcd := (commute_placeFactorPoint D hreg q v (eG c) (eG d) hc' hd').map eG.symm
    rwa [eG.symm_apply_apply, eG.symm_apply_apply] at hcd
  have hy₀ : eG.symm y₂ ∈ twistedNormFibre σq.inverseUnits.toMonoidHom p :=
    (mem_twistedNormFibre_map_iff eG.symm.toMulEquiv hθe' rfl y₂).1 hy₂
  let rD := mapFibreRepresentatives eG.symm.toMulEquiv hθe' (p₂ := p) rfl rD₂
  let rU := mapStableRepresentatives eG.symm.toMulEquiv eH.symm.toMulEquiv hje' (p₂ := p) rfl rU₂
  have hgU := mapStableRepresentatives_conj eG.symm.toMulEquiv eH.symm.toMulEquiv hje'
    (p₂ := p) rfl rU₂ gU₂ hgU₂
  have h := isStableFibreMatching_of_isAssociated σq hA (hθ := hθ) (hp := hp) (hC := hC)
    (hj := IsEmbedding.subtypeVal) (hrange := fun c hc => ⟨⟨c, hc.symm⟩, rfl⟩)
    (hjθ := fun g => g.2.symm) (isRegularSemisimple_nonsplitPlacePoint D v.1 hv hqsv hreg)
    hy₀ rD rU (fun l => eG.symm (gU₂ l)) hgU
  have hφ : φ = (φ ∘ eG.symm) ∘ eG := by
    funext x
    simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
  have hf : f = (f ∘ eH.symm) ∘ eH := by
    funext x
    simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [hφ, hf] at h
  exact h.of_equiv (continuous_placeFactorTwist D v.1) eG eH hθe hpe hje
    (placeFactorTwist_involutive D v.1) (placeFactorTwist_point D ha v.1)
    (commute_placeFactorPoint D hreg q v) IsEmbedding.subtypeVal
    (exists_placeFactorUnitary_eq D v.1) (placeFactorTwist_unitary D v.1) hy₂ rD₂ rU₂ gU₂ hgU₂

end Nonsplit

end Langlands.Shimura.HarrisClozel

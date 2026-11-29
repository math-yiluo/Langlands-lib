import Langlands.BaseChange.CommonShintaniLiftNonvanishing
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.SigmaDiscreteRegularDescentStatement
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedLocalGroupTransport
import Mathlib.RingTheory.Norm.Basic

/-! # Transport and rescaling of regular σ-lifts

The identity `IsRegularSigmaLift` is carried along equivalences of the two representations,
along a nonzero rescaling of the σ-intertwiner, and back along a compatible pair of
bicontinuous ring isomorphisms of the coefficient rings.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uF' uE' uV uV' uW uW'

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

section Equivalence

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type uE} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ}
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {W' : Type uW'} [AddCommGroup W'] [Module ℂ W']

/-- The regular σ-lift identity transports through independent equivalences of the
representations of both groups, with the same constant. -/
theorem IsRegularSigmaLift.transport
    {σ : E ≃ₐ[F] E} {l : ℕ} {c : ℂ}
    {π : Representation ℂ (GeneralLinear n F) V} {hπ : IsAdmissible π}
    {τ : Representation ℂ (GeneralLinear n E) W} {hτ : IsAdmissible τ}
    {A : SigmaIntertwiner σ n τ} (h : IsRegularSigmaLift σ l π hπ τ hτ A c)
    {π' : Representation ℂ (GeneralLinear n F) V'} (hπ' : IsAdmissible π') (eF : π.Equiv π')
    {τ' : Representation ℂ (GeneralLinear n E) W'} (hτ' : IsAdmissible τ') (eE : τ.Equiv τ') :
    IsRegularSigmaLift σ l π' hπ' τ' hτ' (A.transport eE) c := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  refine ⟨h.1, ?_⟩
  intro μF _ μE _ φ f hmatch hφ hf hdet
  rw [SigmaIntertwiner.transport_toLinearMap, twistedDistribution_eq_of_equivalent μE hτ hτ' eE,
    ← Character.distribution_eq_of_equivariant μF π hπ π' hπ' eF.toLinearEquiv
      (Representation.IntertwiningMap.isIntertwining _ _ eF.toIntertwiningMap)]
  exact h.2 μF μE φ f hmatch hφ hf hdet

/-- Replacing the σ-intertwiner by a nonzero multiple `a • A` multiplies the constant
by `a`. -/
theorem IsRegularSigmaLift.of_toLinearMap_eq_smul
    {σ : E ≃ₐ[F] E} {l : ℕ} {c : ℂ}
    {π : Representation ℂ (GeneralLinear n F) V} {hπ : IsAdmissible π}
    {τ : Representation ℂ (GeneralLinear n E) W} {hτ : IsAdmissible τ}
    {A : SigmaIntertwiner σ n τ} (h : IsRegularSigmaLift σ l π hπ τ hτ A c)
    (A' : SigmaIntertwiner σ n τ) {a : ℂ} (ha : a ≠ 0)
    (hA : A'.toLinearMap = a • A.toLinearMap) :
    IsRegularSigmaLift σ l π hπ τ hτ A' (a * c) := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  refine ⟨mul_ne_zero ha h.1, ?_⟩
  intro μF _ μE _ φ f hmatch hφ hf hdet
  rw [hA, twistedDistribution_smul, LinearMap.smul_apply, h.2 μF μE φ f hmatch hφ hf hdet,
    smul_eq_mul, mul_assoc]

/-- For an irreducible admissible upper representation, a regular σ-lift for one
σ-intertwiner gives a regular σ-lift for every σ-intertwiner, with a rescaled constant. -/
theorem IsRegularSigmaLift.exists_of_isIrreducible
    {σ : E ≃ₐ[F] E} {l : ℕ} {c : ℂ}
    {π : Representation ℂ (GeneralLinear n F) V} {hπ : IsAdmissible π}
    {τ : Representation ℂ (GeneralLinear n E) W} {hτ : IsAdmissible τ}
    {A : SigmaIntertwiner σ n τ} (h : IsRegularSigmaLift σ l π hπ τ hτ A c)
    (hI : τ.IsIrreducible) (A' : SigmaIntertwiner σ n τ) :
    ∃ c' : ℂ, IsRegularSigmaLift σ l π hπ τ hτ A' c' := by
  obtain ⟨a, ha, hA⟩ := A.exists_smul_toLinearMap A' hτ hI
  exact ⟨a * c, h.of_toLinearMap_eq_smul A' ha hA⟩

end Equivalence

section RingEquiv

variable {F : Type uF} {E : Type uE} {F' : Type uF'} {E' : Type uE'}
  [Field F] [CommRing E] [Algebra F E] [Field F'] [CommRing E'] [Algebra F' E']
  [TopologicalSpace E] [TopologicalSpace E'] {n : ℕ}

/-- A σ'-intertwiner of `τ'` is a σ-intertwiner of the entrywise pullback of `τ'` along a
bicontinuous ring isomorphism `b` carrying `σ` to `σ'`, with the same linear map. The
automorphisms `σ` of `E` over `F` and `σ'` of `E'` over `F'` may have different base
fields. -/
def SigmaIntertwiner.pullbackCrossBaseRingEquiv (b : E ≃+* E') (hb : Continuous b)
    (hb' : Continuous b.symm) {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'}
    (hσ : ∀ x : E, b (σ x) = σ' (b x)) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ' : Representation ℂ (GeneralLinear n E') W} (A' : SigmaIntertwiner σ' n τ') :
    SigmaIntertwiner σ n (τ'.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom) :=
  Representation.Equiv.mk A'.toLinearEquiv (fun g => by
    change A'.toLinearMap ∘ₗ τ' (generalLinearRingEquiv b hb hb' g) =
      τ' (generalLinearRingEquiv b hb hb' (entrywiseAut σ n g)) ∘ₗ A'.toLinearMap
    rw [generalLinearRingEquiv_entrywiseAut b hb hb' hσ]
    exact A'.isIntertwining' (generalLinearRingEquiv b hb hb' g))

@[simp]
theorem SigmaIntertwiner.pullbackCrossBaseRingEquiv_toLinearMap (b : E ≃+* E')
    (hb : Continuous b) (hb' : Continuous b.symm) {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'}
    (hσ : ∀ x : E, b (σ x) = σ' (b x)) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ' : Representation ℂ (GeneralLinear n E') W} (A' : SigmaIntertwiner σ' n τ') :
    (A'.pullbackCrossBaseRingEquiv b hb hb' hσ).toLinearMap = A'.toLinearMap := rfl

variable [TopologicalSpace F] [TopologicalSpace F']

/-- The determinant commutes with the entrywise map of a ring isomorphism. -/
theorem determinant_generalLinearRingEquiv (a : F ≃+* F') (ha : Continuous a)
    (ha' : Continuous a.symm) (g : GeneralLinear n F) :
    GeneralLinear.determinant (generalLinearRingEquiv (n := n) a ha ha' g) =
      Units.map a.toMonoidHom (GeneralLinear.determinant g) := by
  apply Units.ext
  change (Matrix.map (g : Matrix (Fin n) (Fin n) F) a).det = a (g : Matrix (Fin n) (Fin n) F).det
  exact (RingHom.map_det a.toRingHom _).symm

omit [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace F'] [TopologicalSpace E'] in
/-- A compatible pair of ring isomorphisms carries the norm subgroup onto the norm
subgroup. -/
theorem units_map_mem_normRange_of_ringEquiv (a : F ≃+* F') (b : E ≃+* E')
    (hab : ∀ x : F, b (algebraMap F E x) = algebraMap F' E' (a x)) (x : Fˣ)
    (hx : x ∈ (Units.map (Algebra.norm F : E →* F)).range) :
    Units.map a.toMonoidHom x ∈ (Units.map (Algebra.norm F' : E' →* F')).range := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨Units.map b.toMonoidHom u, Units.ext ?_⟩
  have he : (algebraMap F' E').comp (a : F →+* F') = (b : E →+* E').comp (algebraMap F E) := by
    ext x
    exact (hab x).symm
  change Algebra.norm F' (b (u : E)) = a (Algebra.norm F (u : E))
  rw [Algebra.norm_eq_of_equiv_equiv a b he (u : E), a.apply_symm_apply]

variable [IsTopologicalRing F] [IsTopologicalRing E] [IsTopologicalRing F']
  [IsTopologicalRing E']
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  [T2Space (GeneralLinear n F')] [LocallyCompactSpace (GeneralLinear n F')]
  [TotallyDisconnectedSpace (GeneralLinear n F')]
  [T2Space (GeneralLinear n E')] [LocallyCompactSpace (GeneralLinear n E')]
  [TotallyDisconnectedSpace (GeneralLinear n E')]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A compatible pair of bicontinuous ring isomorphisms `a : F ≃+* F'` and `b : E ≃+* E'`,
carrying `σ` to `σ'`, pull back the regular σ'-lift identity: if `τ'` is a regular σ'-lift of
`π'`, then the entrywise pullback of `τ'` is a regular σ-lift of the entrywise pullback of `π'`,
with the same constant and the same intertwining linear map. -/
theorem IsRegularSigmaLift.pullbackRingEquiv
    (a : F ≃+* F') (b : E ≃+* E') (ha : Continuous a) (ha' : Continuous a.symm)
    (hb : Continuous b) (hb' : Continuous b.symm)
    (hab : ∀ x : F, b (algebraMap F E x) = algebraMap F' E' (a x))
    {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'} (hσ : ∀ x : E, b (σ x) = σ' (b x))
    (hF : Continuous (algebraMap F E)) (hF' : Continuous (algebraMap F' E'))
    {l : ℕ} {c : ℂ}
    {π' : Representation ℂ (GeneralLinear n F') V} {hπ' : IsAdmissible π'}
    {τ' : Representation ℂ (GeneralLinear n E') W} {hτ' : IsAdmissible τ'}
    {A' : SigmaIntertwiner σ' n τ'} (h : IsRegularSigmaLift σ' l π' hπ' τ' hτ' A' c)
    (hπ : IsAdmissible (π'.comp (generalLinearRingEquiv (n := n) a ha ha').toMonoidHom))
    (hτ : IsAdmissible (τ'.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom)) :
    IsRegularSigmaLift σ l (π'.comp (generalLinearRingEquiv (n := n) a ha ha').toMonoidHom) hπ
      (τ'.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom) hτ
      (A'.pullbackCrossBaseRingEquiv b hb hb' hσ) c := by
  let κF := generalLinearRingEquiv (n := n) a ha ha'
  let κE := generalLinearRingEquiv (n := n) b hb hb'
  let κF' := generalLinearRingEquiv (n := n) a.symm ha' ha
  let κE' := generalLinearRingEquiv (n := n) b.symm hb' hb
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n F') := borel _
  have : BorelSpace (GeneralLinear n F') := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E') := borel _
  have : BorelSpace (GeneralLinear n E') := ⟨rfl⟩
  refine ⟨h.1, ?_⟩
  intro μF _ μE _ φ f hm hφ hf hdet
  let μF' := μF.map κF
  let μE' := μE.map κE
  let : μF'.IsHaarMeasure := κF.isHaarMeasure_map μF
  let : μE'.IsHaarMeasure := κE.isHaarMeasure_map μE
  let f' := Hecke.TestFunction.pullback κF.symm.toHomeomorph f
  let φ' := Hecke.TestFunction.pullback κE.symm.toHomeomorph φ
  have hκF (g : GeneralLinear n F') : κF' g = κF.symm g := by
    ext i j
    rfl
  have hκE (g : GeneralLinear n E') : κE' g = κE.symm g := by
    ext i j
    rfl
  have hab' (x : F') : b.symm (algebraMap F' E' x) = algebraMap F E (a.symm x) := by
    apply b.injective
    rw [b.apply_symm_apply, hab, a.apply_symm_apply]
  have hσ' (x : E') : b.symm (σ' x) = σ (b.symm x) := by
    apply b.injective
    rw [b.apply_symm_apply, hσ, b.apply_symm_apply]
  have hFμ : μF'.map κF' = μF := by
    rw [Measure.map_map (map_continuous κF').measurable (map_continuous κF).measurable]
    convert Measure.map_id
    funext g
    rw [Function.comp_apply, hκF, ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hEμ : μE'.map κE' = μE := by
    rw [Measure.map_map (map_continuous κE').measurable (map_continuous κE).measurable]
    convert Measure.map_id
    funext g
    rw [Function.comp_apply, hκE, ContinuousMulEquiv.symm_apply_apply]
    rfl
  have hm' : AreConcordant σ' l μF' μE' φ' f' := by
    have h0 := areConcordant_pullback_ringEquiv a.symm b.symm ha' ha hb' hb hab' hσ' hF' hF
      μF' μE' φ f (by rw [hFμ, hEμ]; exact hm)
    convert h0 using 1
    · funext g
      change φ (κE.symm g) = φ (κE' g)
      rw [hκE]
    · funext g
      change f (κF.symm g) = f (κF' g)
      rw [hκF]
  have hφ' : IsSigmaRegularSupported σ' l (φ' : GeneralLinear n E' → ℂ) := by
    intro δ hδ
    obtain ⟨γ, hγ, hreg⟩ := hφ (κE.symm δ) hδ
    refine ⟨κF γ, ?_, (generalLinearRingEquiv_isRegularSemisimple_iff a ha ha' γ).2 hreg⟩
    have := (generalLinearRingEquiv_isNormAssociated_iff (l := l) a b ha ha' hb hb' hab hσ
      (κE.symm δ) γ).2 hγ
    rwa [ContinuousMulEquiv.apply_symm_apply] at this
  have hf' : IsRegularSupported (f' : GeneralLinear n F' → ℂ) := by
    intro g hg
    have := (generalLinearRingEquiv_isRegularSemisimple_iff a ha ha' (κF.symm g)).2 (hf _ hg)
    rwa [ContinuousMulEquiv.apply_symm_apply] at this
  have hdet' : ∀ g : GeneralLinear n F', f' g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F' : E' →* F')).range := by
    intro g hg
    have h1 := units_map_mem_normRange_of_ringEquiv a b hab _ (hdet (κF.symm g) hg)
    rwa [← determinant_generalLinearRingEquiv a ha ha', ContinuousMulEquiv.apply_symm_apply]
      at h1
  change twistedDistribution μE (τ'.comp κE.toMonoidHom) hτ A'.toLinearMap φ =
    c * Character.distribution μF (π'.comp κF.toMonoidHom) hπ f
  exact (twistedDistribution_comp_equiv κE μE τ' hτ' hτ A'.toLinearMap φ).trans
    ((h.2 μF' μE' φ' f' hm' hφ' hf' hdet').trans
      (congrArg (c * ·) (distribution_comp_equiv κF μF π' hπ' hπ f).symm))

end RingEquiv

end Langlands.BaseChange

import Langlands.BaseChange.Unitary.SimilitudeSplitLinear
import Langlands.BaseChange.ExactNormTwistedMatching

/-! # General linear regular norm orbits over unramified coefficient algebras -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)

namespace Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F) {r d : ℕ}
  {σ : E.L ≃ₐ[F] E.L}

private theorem continuous_cyclicNorm (σ : E.L ≃ₐ[F] E.L) (d : ℕ) :
    Continuous (cyclicNorm (n := r) σ d) := by
  let := E.isModuleTopology
  change Continuous (fun x : GeneralLinear r E.L => cyclicNorm σ d x)
  induction d with
  | zero => simpa only [cyclicNorm_zero] using
      (continuous_const : Continuous (fun _ : GeneralLinear r E.L => (1 : GeneralLinear r E.L)))
  | succ d ih =>
      simp only [cyclicNorm_succ]
      exact ih.mul (continuous_entrywiseAut_of_isModuleTopology (σ ^ d) r)

private theorem isClosed_linearOrbit {g : GeneralLinear r F} (hg : IsRegularSemisimple g)
    {N : GeneralLinear r E.L} (z : GeneralLinear r E.L)
    (hz : z⁻¹ * N * z = baseChange F E.L r g) :
    IsClosed (MulAction.orbit (ConjAct (GeneralLinear r E.L)) N) := by
  let e := E.linearEquivPi r
  let O (i : E.I) := MulAction.orbit (ConjAct (GeneralLinear r (E.B i))) (e N i)
  have ho : MulAction.orbit (ConjAct (GeneralLinear r E.L)) N =
      e ⁻¹' Set.univ.pi O := by
    rw [Langlands.HarmonicAnalysis.Distribution.conjAct_orbit_eq]
    ext w
    change (∃ h : GeneralLinear r E.L, h * N * h⁻¹ = w) ↔ ∀ i, i ∈ Set.univ → e w i ∈ O i
    simp only [Set.mem_univ, true_imp_iff, O,
      Langlands.HarmonicAnalysis.Distribution.conjAct_orbit_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩ i
      exact ⟨e h i, by simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]⟩
    · intro h
      choose b hb using h
      refine ⟨e.symm b, e.injective (funext fun i => ?_)⟩
      simpa only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, Pi.mul_apply,
        Pi.inv_apply] using hb i
  rw [ho]
  apply IsClosed.preimage e.continuous
  apply isClosed_set_pi
  intro i _
  let := (E.localData i).fieldT2
  apply isClosed_regularSemisimpleOrbit
  apply (isRegularSemisimple_conj_iff (e z i) (e N i)).mp
  have h := congrArg (fun w : GeneralLinear r E.L => e w i) hz
  rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply] at h
  rw [h]
  exact hg.baseChange (E := E.B i)

/-- At a norm associated to a regular semisimple element, the cyclic twisted orbit
map is a closed embedding. -/
theorem isClosedEmbedding_regularNormOrbit (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L}
    (hg : IsRegularSemisimple g) (hn : IsNormAssociated σ d δ g) :
    IsClosedEmbedding (twistedOrbitFunction (entrywiseAut σ r).toMonoidHom δ id) := by
  let := E.isModuleTopology
  let := E.linear_locallyCompactSpace r
  let := E.linear_secondCountableTopology r
  let T (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
  let : T2Space E.L := inferInstanceAs (T2Space (∀ i, E.B i))
  let θ := (entrywiseAut σ r).toMonoidHom
  let N := cyclicNorm (n := r) σ d
  refine isClosedEmbedding_twistedOrbitFunction_id θ
    (continuous_entrywiseAut_of_isModuleTopology σ r) δ ?_
  have he : Set.range (fun x : GeneralLinear r E.L => twistedConj θ x δ) =
      N ⁻¹' MulAction.orbit (ConjAct (GeneralLinear r E.L)) (N δ) := by
    rw [Langlands.HarmonicAnalysis.Distribution.conjAct_orbit_eq]
    ext x
    change (∃ u : GeneralLinear r E.L, twistedConj θ u δ = x) ↔
      ∃ u : GeneralLinear r E.L, u * N δ * u⁻¹ = N x
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u⁻¹, ?_⟩
      change u⁻¹ * N δ * u⁻¹⁻¹ = N (u⁻¹ * δ * entrywiseAut σ r u)
      simp only [N, cyclicNorm_twistedConj, hσ.pow_eq_one, entrywiseAut_one_apply, inv_inv]
    · rintro ⟨u, hu⟩
      obtain ⟨v, hv⟩ := (cyclicNormLemma F E.L σ d r hσ).2.2 δ x
        ⟨u⁻¹, by simpa only [inv_inv] using hu⟩
      exact ⟨v, hv⟩
  obtain ⟨z, hz⟩ := hn
  rw [he]
  exact (E.isClosed_linearOrbit hg z hz).preimage (E.continuous_cyclicNorm σ d)

section Centralizers

local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
local instance (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
local instance : T2Space E.L := inferInstanceAs (T2Space (∀ i, E.B i))
local instance : LocallyCompactSpace (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace F r
local instance : SecondCountableTopology (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F r
local instance : LocallyCompactSpace (GeneralLinear r E.L) := E.linear_locallyCompactSpace r
local instance : IsModuleTopology F E.L := E.isModuleTopology

private theorem cyclicNorm_twistedConj_eq (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L} (z : GeneralLinear r E.L)
    (hz : z⁻¹ * cyclicNorm σ d δ * z = baseChange F E.L r g) :
    cyclicNorm σ d (twistedConj (entrywiseAut σ r).toMonoidHom z δ) = baseChange F E.L r g := by
  change cyclicNorm σ d (z⁻¹ * δ * entrywiseAut σ r z) = _
  rwa [cyclicNorm_twistedConj, hσ.pow_eq_one, entrywiseAut_one_apply]

private theorem injective_algebraMap : Function.Injective (algebraMap F E.L) := by
  intro x y he
  let i : E.I := Classical.choice inferInstance
  exact (algebraMap F (E.B i)).injective (congrFun he i)

private def exactCentralizerEquiv (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L} (hg : IsRegularSemisimple g)
    (hn : cyclicNorm σ d δ = baseChange F E.L r g) :
    glCentralizer g ≃ₜ* twistedCentralizer (entrywiseAut σ r).toMonoidHom δ :=
  exactNormGLCentralizerEquiv (F := F) (S := E.L) (n := r) E.continuous_algebraMap
    (continuous_entrywiseAut_of_isModuleTopology σ r) E.injective_algebraMap
    (fun s => ⟨fun h => RingHom.mem_range.mp (hσ.2.2.2.2 s h),
      fun ⟨k, hk⟩ => hk ▸ σ.commutes k⟩) hσ.pow_eq_one hg hn

/-- The centralizer isomorphism associated to a specified norm conjugator. -/
def normAssociatedCentralizerEquiv (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L} (hg : IsRegularSemisimple g)
    (z : GeneralLinear r E.L) (hz : z⁻¹ * cyclicNorm σ d δ * z = baseChange F E.L r g) :
    glCentralizer g ≃ₜ* twistedCentralizer (entrywiseAut σ r).toMonoidHom δ := by
  let θ := (entrywiseAut σ r).toMonoidHom
  let δ₀ := twistedConj θ z δ
  have hn : cyclicNorm σ d δ₀ = baseChange F E.L r g := E.cyclicNorm_twistedConj_eq hσ z hz
  let e : glCentralizer g ≃ₜ* twistedCentralizer θ δ₀ := E.exactCentralizerEquiv hσ hg hn
  let c : twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ δ₀ :=
    TraceFormula.twistedCentralizerConj θ z δ
  exact e.trans c.symm

theorem normAssociatedCentralizerEquiv_apply (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L} (hg : IsRegularSemisimple g)
    (z : GeneralLinear r E.L) (hz : z⁻¹ * cyclicNorm σ d δ * z = baseChange F E.L r g)
    (t : glCentralizer g) :
    (E.normAssociatedCentralizerEquiv hσ hg z hz t : GeneralLinear r E.L) =
      z * baseChange F E.L r t.val * z⁻¹ := rfl

variable [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
  [MeasurableSpace (GeneralLinear r E.L)] [BorelSpace (GeneralLinear r E.L)]

/-- Factor concordance gives twisted matching through the specified norm conjugator. -/
theorem twistedMatchingVia_of_areConcordant (hσ : IsCyclicAlgebra σ d)
    {g : GeneralLinear r F} {δ : GeneralLinear r E.L} (hg : IsRegularSemisimple g)
    (z : GeneralLinear r E.L) (hz : z⁻¹ * cyclicNorm σ d δ * z = baseChange F E.L r g)
    {μF : Measure (GeneralLinear r F)} {μE : Measure (GeneralLinear r E.L)}
    [μE.IsMulLeftInvariant] {f : GeneralLinear r F → ℂ} {φ : GeneralLinear r E.L → ℂ}
    (hc : AreConcordant σ d μF μE φ f) (hf : Continuous f) (hf₀ : HasCompactSupport f)
    (hφ : Continuous φ) (hφ₀ : HasCompactSupport φ) :
    TwistedMatchingVia (MonoidHom.id _) (entrywiseAut σ r).toMonoidHom g δ
      (E.normAssociatedCentralizerEquiv hσ hg z hz) μF μE f φ := by
  let θ := (entrywiseAut σ r).toMonoidHom
  let δ₀ := twistedConj θ z δ
  have hn := E.cyclicNorm_twistedConj_eq hσ z hz
  have ha : IsNormAssociated σ d δ₀ g := ⟨1, by simpa only [inv_one, one_mul, mul_one] using hn⟩
  have h := twistedMatchingVia_of_concordAt (F := F) (S := E.L) (n := r) E.continuous_algebraMap
    (continuous_entrywiseAut_of_isModuleTopology σ r) E.injective_algebraMap
    (fun s => ⟨fun hs => RingHom.mem_range.mp (hσ.2.2.2.2 s hs),
      fun ⟨k, hk⟩ => hk ▸ σ.commutes k⟩) hσ.pow_eq_one hg hn
    (hc.2 δ₀ g ha hg) (isClosedEmbedding_glOrbit hg) (E.isClosedEmbedding_regularNormOrbit hσ hg ha)
    hf hf₀ hφ hφ₀
  exact TwistedMatchingVia.of_twistedConj_right z h

end Centralizers

end Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates

import Langlands.Covering.KazhdanPatterson.KPSimultaneousGlobalization
import Langlands.Covering.KazhdanPatterson.KPAdelicComparisonReduction
import Langlands.Covering.KazhdanPatterson.KPTracePlaceDeterminant
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport
import Langlands.JacquetLanglands.LocalGroupChange
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Classification.SupercuspidalTwist

/-! # Globalization in the local coordinates of the trace comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.Global Langlands.Automorphic Langlands.TraceFormula
open scoped KPTracePlace
open GlobalClassFieldTheory.Reciprocity GeneralLinear JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
local notation "Place" => HeightOneSpectrum (𝓞 K)

private theorem kpUnitTwist (v : Place) (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he' : Continuous e.symm) (χ : (FiniteCompletion K v)ˣ →* ℂˣ)
    (hχ : ∀ t : (FiniteCompletion K v)ˣ, Valued.v (t : FiniteCompletion K v) = 1 → χ t = 1) :
    let d := χ.comp (Units.map e.symm.toMonoidHom)
    IsOpen (d.ker : Set (HeightOneSpectrum.adicAbv K v).Completionˣ) ∧
    (∀ z : (HeightOneSpectrum.adicAbv K v).Completionˣ, z ^ n = 1 → d z = 1) ∧
    ∀ z : (FiniteCompletion K v)ˣ, Valued.v (z : FiniteCompletion K v) = 1 →
      d (Units.map e.toMonoidHom z) = 1 := by
  have ho : IsOpen (χ.ker : Set (FiniteCompletion K v)ˣ) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have h := (Valued.isOpen_sphere (FiniteCompletion K v) (r := 1) one_ne_zero).preimage
      Units.continuous_val
    refine Filter.mem_of_superset (h.mem_nhds ?_) (fun z hz => hχ z ?_)
    · exact map_one Valued.v.restrict
    · exact (Valued.v.restrict_eq_one_iff (x := z.val)).mp hz
  refine ⟨ho.preimage (he'.units_map e.symm.toMonoidHom), ?_, ?_⟩
  · intro z hz
    apply hχ
    have h : (Units.map e.symm.toMonoidHom z) ^ n = 1 := by rw [← map_pow, hz, map_one]
    apply (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n)).mp
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]
  · intro z hz
    exact (congrArg χ (Units.ext (e.symm_apply_apply z.val))).trans (hχ z hz)

variable [CompactSpace (AdeleQuotient K)]

private theorem kpLocalOccurrence (R : CuspidalOperatorRealization K r)
    (D : CuspidalSpectralPresentation.{0, 0} R) (v : Place)
    {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (FiniteLocalGL K (r+1) v) W)
    (E : τ.Equiv (D.localComponent v).representation) :
    IsCuspidalRealizationLocalComponent R v τ := by
  let j := R.realization.localSubspaceInclusion v _ (D.localComponent_le_full v)
  let f := j.comp E.toIntertwiningMap
  have hf : Function.Injective f :=
    (R.realization.localSubspaceInclusion_injective v _ (D.localComponent_le_full v)).comp E.injective
  have hn : (D.localComponent v).toSubmodule ≠ ⊥ := fun h =>
    D.localComponent_ne_bot v (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let y := E.symm ⟨x, hx⟩
  have hy : f y ≠ 0 := by
    intro heq
    have h := hf (heq.trans (map_zero f).symm)
    have h' : (⟨x, hx⟩ : (D.localComponent v).Space) = 0 := by
      rw [← E.toLinearEquiv.apply_symm_apply ⟨x, hx⟩]
      exact (congrArg E.toLinearEquiv h).trans (map_zero E.toLinearEquiv)
    exact hx0 (congrArg Subtype.val h')
  refine ⟨⟨f, fun h => hy (DFunLike.congr_fun h y)⟩, ?_⟩
  have : R.realization.IsIrreducible := R.irreducible
  apply R.realization.isotypicPart_eq_top_of_ne_bot v
  intro h
  have hm := CompactSplitting.range_le_isotypicPart τ (R.realization.localRepresentation v) f
    (show f y ∈ LinearMap.range f.toLinearMap from ⟨y, rfl⟩)
  rw [h, Submodule.mem_bot] at hm
  exact hy hm

namespace KPTraceCoverData
variable {c : ℤ} {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)

/-- A determinant twist in completion coordinates, realizing the local component
and retaining the scalar and discrete series conditions for the trace formula. -/
def RealizedTwist (R : CuspidalOperatorRealization K r) {v : Place}
    (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (a : C.Component v) (s : (C.tracePlace a).TwistedModel) : Prop :=
  (∀ z : (FiniteCompletion K v)ˣ, Valued.v (z : FiniteCompletion K v) = 1 →
    s.χ (Units.map e.toMonoidHom z) = 1) ∧
  s.τ.representation.IsIrreducible ∧ IsSquareIntegrable s.τ.representation ∧
  (IsSupercuspidal a.π.representation → IsSupercuspidal s.τ.representation) ∧
  IsCuspidalRealizationLocalComponent R v
    (s.τ.representation.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
  ∃ ω : (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ, HasScalarCharacter s.τ.representation scalar ω ∧
    (∀ z : rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion, ω z.val = 1) ∧ ∀ z, ω z = s.χ (z ^ (r+1)) * a.ω z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem realizeTwist (R : CuspidalOperatorRealization K r)
    (D : CuspidalSpectralPresentation.{0, 0} R) (v : Place)
    (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) (he : Continuous e) (he' : Continuous e.symm)
    (a : C.Component v) (χ : (FiniteCompletion K v)ˣ →* ℂˣ)
    (hχ : ∀ t : (FiniteCompletion K v)ˣ, Valued.v (t : FiniteCompletion K v) = 1 → χ t = 1)
    (hu : ∀ t, ‖(χ t : ℂ)‖ = 1)
    (E : (twist (χ.comp determinant) (a.π.representation.comp
      (fieldEquiv (r+1) e he he').toMonoidHom)).Equiv (D.localComponent v).representation) :
    ∃ s, C.RealizedTwist R e a s := by
  let d := χ.comp (Units.map e.symm.toMonoidHom)
  obtain ⟨ho, hroots, hunr⟩ := kpUnitTwist (n := n) v e he' χ hχ
  let b : GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion →* ℂˣ := d.comp determinant
  have hb : IsOpen (b.ker : Set (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)) :=
    ho.preimage (GeneralLinear.determinantContinuous (n := r+1) (R := (HeightOneSpectrum.adicAbv K v).Completion)).continuous
  let τ := a.π.twist b hb
  have ha := (isAdmissible_twist_iff b a.π.representation hb).mpr a.hs.isAdmissible
  let s : (C.tracePlace a).TwistedModel :=
    ⟨τ, ha, d, ho, fun _ => hu _, hroots, Representation.Equiv.refl _⟩
  refine ⟨s, hunr, (isIrreducible_twist_iff b a.π.representation).mpr a.hi, ?_, ?_, ?_, ?_⟩
  · change IsSquareIntegrable (twist b a.π.representation)
    let := centralQuotientMeasurableSpace (HeightOneSpectrum.adicAbv K v).Completion (r+1)
    let := centralQuotientBorelSpace (HeightOneSpectrum.adicAbv K v).Completion (r+1)
    intro ν _
    exact isSquareIntegrableModCenter_unitaryTwist b hb (fun _ => hu _) ν (a.hs ν)
  · apply (isSupercuspidal_twist_iff b hb _ a.π.representation).mpr
    intro g hg
    change d (determinant g) = 1
    rw [show determinant g = 1 from hg, map_one]
  · have heq : τ.representation.comp (Matrix.GeneralLinearGroup.map e.toRingHom) =
        twist (χ.comp determinant) (a.π.representation.comp (fieldEquiv (r+1) e he he').toMonoidHom) := by
      apply MonoidHom.ext
      intro g
      have hdet : b (Matrix.GeneralLinearGroup.map e.toRingHom g) = χ (determinant g) := by
        change d (Matrix.GeneralLinearGroup.det _) = _
        rw [Matrix.GeneralLinearGroup.map_det]
        exact congrArg χ (Units.ext (e.symm_apply_apply (determinant g).val))
      change (b (Matrix.GeneralLinearGroup.map e.toRingHom g) : ℂ) •
        a.π.representation (Matrix.GeneralLinearGroup.map e.toRingHom g) = _
      rw [hdet]
      rfl
    exact (congrArg (IsCuspidalRealizationLocalComponent R v) heq).mpr (kpLocalOccurrence R D v _ E)
  · let ω := b.comp scalar * a.ω
    refine ⟨ω, ?_, ?_, ?_⟩
    · intro z x
      change (b (scalar z) : ℂ) • a.π.representation (scalar z) x = _
      rw [a.hact, smul_smul]
      rfl
    · intro z
      change d (determinant (scalar z.val)) * a.ω z.val = 1
      rw [a.hω, mul_one]
      apply hroots
      rw [← map_pow, ← map_pow, show z.val ^ n = 1 from z.property, map_one, map_one]
    · intro z
      change d (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin (r+1)) z)) *
        a.ω z = d _ * _
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

end KPTraceCoverData

/-- Prescribed trace data admit simultaneous unramified twists forming the
finite components of one cuspidal realization, integral elsewhere. -/
def KPGlobalizeComponentsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] (c : ℤ) {hζ : (primitiveRoots n K).Nonempty}
    (C : KPTraceCoverData hζ (r+1) c)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion),
    (∀ w, Continuous (e w) ∧ Continuous (e w).symm) →
    ∀ {J : Type} [Fintype J] (v : J → Global.FinitePlace K), Function.Injective v →
    ∀ a : ∀ j, C.Component (v j), (∃ j, IsSupercuspidal (a j).π.representation) →
      ∃ (R : CuspidalOperatorRealization K r) (s : ∀ j, (C.tracePlace (a j)).TwistedModel),
        HasUnitaryCentralCharacter R ∧ CuspidalPairPoles.IsTrivialOnSplitCentre R ∧
        (∀ w ∉ Set.range v, ∃ φ : R.realization.Space, φ ≠ 0 ∧
          ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w, R.realization.localRepresentation w k φ = φ) ∧
        ∀ j, C.RealizedTwist R (e (v j)) (a j) (s j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem kpGlobalizeComponents : KPGlobalizeComponentsStatement := by
  intro K _ _ _ r n _ c hζ C e he J _ v hv a hsc
  let E := fun j => fieldEquiv (r+1) (e (v j)) (he (v j)).1 (he (v j)).2
  let ρ := fun j => (a j).π.representation.comp (E j).toMonoidHom
  have hi (j) : Representation.IsIrreducible (ρ j) :=
    (isIrreducible_comp_continuousMulEquiv_iff (a j).π.representation (E j)).mpr (a j).hi
  have hs (j) :
      letI : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
      haveI : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
        (CompletionPadic.topologicalData (v j)).localField
      IsSquareIntegrable (ρ j) := by
    let : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
    have : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
      (CompletionPadic.topologicalData (v j)).localField
    exact (a j).hs.comp_equiv (E j)
  obtain ⟨j₀, hj₀⟩ := hsc
  have h₀ : IsSupercuspidal (ρ j₀) := isSupercuspidal_comp_fieldEquiv _ _ (he _).1 (he _).2 _ hj₀
  obtain ⟨R, D, _, hR, hsplit, hfix, hloc⟩ :=
    kpSimultaneousGlobalization K r v hv _ ρ hi hs ⟨j₀, h₀⟩
  have h (j) : ∃ s, C.RealizedTwist R (e (v j)) (a j) s := by
    obtain ⟨χ, hχ, hu, ⟨f⟩⟩ := hloc j
    exact C.realizeTwist R D (v j) (e (v j)) (he _).1 (he _).2 (a j) χ hχ hu f
  choose s hs using h
  exact ⟨R, s, hR, hsplit, hfix, hs⟩

end Langlands.KazhdanPatterson

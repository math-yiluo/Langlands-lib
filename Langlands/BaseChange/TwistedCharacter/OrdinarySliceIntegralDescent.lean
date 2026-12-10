import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixOrbitalDescent
import Langlands.BaseChange.TwistedCharacter.SliceCentralizerMeasures
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.BaseChange.CyclicAlgebraTopology
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition

/-! # Ordinary orbital integrals near a semisimple matrix as orbital integrals on its commutant

Let `x ∈ GL_n(K)` be semisimple, with commutant `S[x]`. Near `u = 1`, the ordinary orbital
integral at `u x` of a test function `f` on `GL_n(K)` is the orbital integral at `u - 1` of a
single test function `b` on `S[x]`, for the adjoint action of `S[x]ˣ`. Here the centralizer
measure of `u x` is the image of the centralizer measure of `u - 1` in `S[x]ˣ`, which is
possible since near `1` the centralizer of `u x` in `GL_n(K)` is the image of the centralizer of
`u - 1` in `S[x]ˣ`. -/

noncomputable section

open MeasureTheory Topology Langlands.HarmonicAnalysis.UnitConjugation Langlands.TraceFormula
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients continuous_coefficients)

namespace Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace₃ {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (J : Subgroup X) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- If the units of `S` form an open subspace, a property of units holding on an open set
containing `1` holds for all units `u` with `u - 1` in some open neighborhood of `0`. -/
theorem exists_nhds_zero_of_isOpen_units {S : Type*} [Ring S] [TopologicalSpace S]
    [ContinuousAdd S] (hS : IsOpenEmbedding (Units.val : Sˣ → S)) {P : Set Sˣ} (hP : IsOpen P)
    (h1 : (1 : Sˣ) ∈ P) :
    ∃ V : Set S, IsOpen V ∧ (0 : S) ∈ V ∧ ∀ u : Sˣ, (u : S) - 1 ∈ V → u ∈ P := by
  refine ⟨(fun X : S => 1 + X) ⁻¹' (Units.val '' P),
    (hS.isOpenMap P hP).preimage (continuous_const.add continuous_id), ⟨1, h1, by simp⟩, ?_⟩
  rintro u ⟨v, hv, hvu⟩
  have : v = u := Units.ext (by simpa using hvu)
  exact this ▸ hv

section Descent

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}

local notation "G" => GeneralLinear n K
local notation "S[" x "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : K ≃ₐ[K] K) x)

/-- **Slice descent of ordinary orbital integrals near `x`.** For an open set `V` of the
commutant `S[x]` of `x ∈ GL_n(K)` and a test function `b` on `S[x]`: for every unit `u` of
`S[x]` with `u - 1 ∈ V`, every right Haar measure `μT` on the centralizer of `u - 1` in `S[x]ˣ`
and every quotient measure `νS` compatible with `μS` and `μT` for which the orbital integrals at
`u - 1` converge, there is a regular right Haar measure `μH` on the centralizer of `u x` in
`GL_n(K)` whose image in `GL_n(K)` is the image of `μT`; quotient measures `νG` compatible with
`μG` and `μH` exist, and for each of them the orbital integral of `f` at `u x` equals the
orbital integral of `b` at `u - 1`. -/
def HasOrdinarySliceIntegralDescent (x : G) [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (S[x])ˣ] [BorelSpace (S[x])ˣ] (μG : Measure G) (μS : Measure (S[x])ˣ)
    (f : SchwartzBruhat G) (V : Set (S[x])) (b : SchwartzBruhat (S[x])) : Prop :=
  letI : IsTopologicalRing (S[x]) := inferInstanceAs (IsTopologicalRing (S[x]).toSubring)
  ∀ u : (S[x])ˣ, u.val - 1 ∈ V →
    ∀ (μT : Measure (conjugationCentralizer (u.val - 1))) [μT.IsHaarMeasure]
      [μT.IsMulRightInvariant]
      (νS : Measure (LeftQuotient (conjugationCentralizer (u.val - 1)))),
      IsCompatible _ μS μT νS → OrbitalIntegralConverges (u.val - 1) νS →
      ∃ (μH : Measure (glCentralizer (Units.map (S[x]).val.toMonoidHom u * x)))
        (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant) (_ : μH.Regular),
        μH.map Subtype.val = μT.map (fun t => Units.map (S[x]).val.toMonoidHom t.val) ∧
        (∃ νG, IsCompatible _ μG μH νG) ∧
        ∀ νG, IsCompatible _ μG μH νG →
          orbitalIntegral (Units.map (S[x]).val.toMonoidHom u * x) νG f =
            ∫ q, orbitalIntegrand (u.val - 1) b q ∂νS

end Descent

section AtIdentity

variable {X : Type*} [Group X]

/-- The coset space by a subgroup containing every element has at most one point. -/
theorem subsingleton_leftQuotient_of_forall_mem {T : Subgroup X} (hT : ∀ g, g ∈ T) :
    Subsingleton (LeftQuotient T) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (hT _))⟩

variable [TopologicalSpace X] [IsTopologicalGroup X]

/-- A subgroup containing every element is isomorphic to the group, as a topological group. -/
def continuousMulEquivOfForallMem (T : Subgroup X) (hT : ∀ g, g ∈ T) : X ≃ₜ* T where
  toFun g := ⟨g, hT g⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

variable [MeasurableSpace X] [BorelSpace X]

/-- For a subgroup `T` containing every element and a measure `μT` on `T` with image `μS`, the
point mass on the one-point coset space is compatible with `μS` and `μT`. -/
theorem isCompatible_dirac_of_forall_mem (T : Subgroup X) (hT : ∀ g, g ∈ T)
    [MeasurableSpace T] [BorelSpace T] [MeasurableMul T]
    (μS : Measure X) (μT : Measure T) [μT.IsMulRightInvariant]
    (hμT : μT.map Subtype.val = μS) :
    IsCompatible T μS μT (Measure.dirac (Quotient.mk _ 1 : LeftQuotient T)) := by
  have := subsingleton_leftQuotient_of_forall_mem hT
  have hconst (φ : LeftQuotient T → ℂ) : φ = fun _ => φ (Quotient.mk _ 1) :=
    funext fun q => congrArg φ (Subsingleton.elim q _)
  refine
    { nonzero := IsProbabilityMeasure.ne_zero _
      regular := inferInstance
      right_invariant := fun g => ?_
      averaging_integrable := fun f _ _ => ?_
      integral_formula := fun f hf _ => ?_ }
  · have hid : (rightTranslate T g : LeftQuotient T → LeftQuotient T) = id :=
      funext fun q => Subsingleton.elim _ _
    rw [hid]
    exact MeasurePreserving.id _
  · rw [hconst (quotientAverage T μT f)]
    exact integrable_const _
  · rw [hconst (quotientAverage T μT f), integral_const, quotientAverage_mk, ← hμT,
      integral_map continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable]
    simp

/-- Twisted orbital integrals at equal points `δ' = δ` agree when the centralizer measures have
equal images under a measurable embedding `ι δ` of the centralizers: if the integral at `δ'` is
`c` for every quotient measure compatible with `μG` and `μH'`, then so is the integral at `δ` for
every quotient measure compatible with `μG` and `μH`. -/
theorem twistedOrbitalIntegral_eq_of_map_eq {Θ : Type*} [FunLike Θ X X] [MonoidHomClass Θ X X]
    (θ : Θ) {Y : Type*} [MeasurableSpace Y] (ι : ∀ δ : X, twistedCentralizer θ δ → Y)
    {δ δ' : X} (hδ : δ' = δ) (hι : MeasurableEmbedding (ι δ)) {μG : Measure X}
    {μH : Measure (twistedCentralizer θ δ)} [μH.IsMulRightInvariant]
    {μH' : Measure (twistedCentralizer θ δ')} [μH'.IsMulRightInvariant]
    (hmap : μH'.map (ι δ') = μH.map (ι δ)) {f : X → ℂ} {c : ℂ}
    (h : ∀ ν, IsCompatible _ μG μH' ν → twistedOrbitalIntegral θ δ' ν f = c)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (hν : IsCompatible _ μG μH ν) :
    twistedOrbitalIntegral θ δ ν f = c := by
  subst hδ
  have : μH' = μH := by rw [← hι.comap_map μH', hmap, hι.comap_map]
  subst this
  exact h ν hν

end AtIdentity

section Ordinary

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  [SecondCountableTopology K] [TotallyDisconnectedSpace K] {n : ℕ}

local notation "G" => GeneralLinear n K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "S[" x "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : K ≃ₐ[K] K) x)

omit [ProperSpace K] [CharZero K] [SecondCountableTopology K] [TotallyDisconnectedSpace K] in
/-- The cyclic norm of length one for the trivial automorphism is the identity. -/
theorem cyclicNorm_one_one (x : G) : cyclicNorm (1 : K ≃ₐ[K] K) 1 x = x := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, cyclicNorm_succ, cyclicNorm_zero, pow_zero,
    entrywiseAut_one_apply, one_mul]

omit [ProperSpace K] [CharZero K] [SecondCountableTopology K] [TotallyDisconnectedSpace K] in
/-- For the trivial automorphism, the twisted centralizer is the centralizer. -/
theorem twistedCentralizer_entrywiseAut_one (d : G) :
    twistedCentralizer (entrywiseAut (1 : K ≃ₐ[K] K) n) d = glCentralizer d := by
  ext g
  simp only [mem_twistedCentralizer, entrywiseAut_one_apply, MonoidHom.id_apply]

/-- **Ordinary orbital integrals as orbital integrals on the commutant.** Let `K` have
characteristic zero and let `x ∈ GL_n(K)` be semisimple with commutant `S[x]`. For a regular, inversion-invariant, right Haar measure `μG` on
`GL_n(K)` and a Haar measure `μS` on `S[x]ˣ` there are an open neighborhood `V` of `0` in
`S[x]`, on which `1 + X` is a unit, and a test function `b` on `S[x]` for which
`HasOrdinarySliceIntegralDescent` holds. -/
theorem exists_ordinarySliceIntegralDescent (x : G) (hx : Module.End.IsSemisimple x.val.toLin')
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (S[x])ˣ] [BorelSpace (S[x])ˣ]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsInvInvariant] [μG.IsMulRightInvariant]
    [μG.Regular] (μS : Measure (S[x])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat G) :
    ∃ V : Set (S[x]), IsOpen V ∧ 0 ∈ V ∧ (∀ X ∈ V, IsUnit (1 + X)) ∧
      ∃ b : SchwartzBruhat (S[x]), HasOrdinarySliceIntegralDescent x μG μS f V b := by
  let : IsTopologicalRing (S[x]) := inferInstanceAs (IsTopologicalRing (S[x]).toSubring)
  let : LocallyCompactSpace G :=
    (generalLinear_isLocallyProfinite_of_finiteAlgebra (F := K) (E := K) n).locallyCompactSpace
  let : SecondCountableTopology G :=
    generalLinear_secondCountable_of_finiteAlgebra (F := K) (E := K) n
  have hN : HasSemisimpleCyclicNorm (1 : K ≃ₐ[K] K) 1 x := by
    unfold HasSemisimpleCyclicNorm
    rwa [cyclicNorm_one_one]
  have hδ := isSemisimple_twistedAdjoint_of_cyclicNorm isCyclicAlgebra_one x hN
  obtain ⟨V₁, hV₁, hV₁0, hVu, W, hW, hWx, b, hb⟩ :=
    exists_ordinarySliceOrbitalDescent x hx μG μS f
  obtain ⟨V₂, hV₂, hV₂0, hV₂eq⟩ := exists_twistedSliceCentralizer (1 : K ≃ₐ[K] K) x hδ
  let j := Units.map (S[x]).val.toMonoidHom
  have hj := isClosedEmbedding_fixedUnits (1 : K ≃ₐ[K] K) x
  have hcont : Continuous fun u : (S[x])ˣ => coefficients (j u * x) :=
    continuous_coefficients.comp (hj.continuous.mul continuous_const)
  let : IsModuleTopology K M := inferInstanceAs (IsModuleTopology K (Fin n → Fin n → K))
  let : IsModuleTopology K (S[x]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (S[x]))
  let : Module.Finite K (S[x]) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (S[x]))
  have hunits : IsOpenEmbedding (Units.val : (S[x])ˣ → S[x]) :=
    finiteAlgebra_isOpenEmbedding_unitsVal (F := K)
  have h1 : (1 : (S[x])ˣ) ∈ (fun u : (S[x])ˣ => coefficients (j u * x)) ⁻¹' W := by
    show coefficients (j 1 * x) ∈ W
    rw [map_one, one_mul]
    exact hWx
  obtain ⟨V₃, hV₃, hV₃0, hV₃W⟩ :=
    exists_nhds_zero_of_isOpen_units hunits (hW.isOpen.preimage hcont) h1
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁.inter hV₂).inter hV₃, ⟨⟨hV₁0, hV₂0⟩, hV₃0⟩,
    fun X hX => hVu X hX.1.1, b, ?_⟩
  unfold HasOrdinarySliceIntegralDescent
  intro u hu μT _ _ νS hS hconv
  have hWu : coefficients (j u * x) ∈ W := hV₃W u hu.2
  have hcomp := hb u hu.1.1 hWu
  have hH : glCentralizer (j u * x) = (conjugationCentralizer (u.val - 1)).map j := by
    rw [← twistedCentralizer_entrywiseAut_one]
    exact hV₂eq u hu.1.2
  let Ψ : conjugationCentralizer (u.val - 1) ≃ₜ* glCentralizer (j u * x) :=
    (subgroupMapContinuousMulEquiv j hj.isEmbedding _).trans
      (subgroupContinuousMulEquivOfEq hH.symm)
  let μH : Measure (glCentralizer (j u * x)) := μT.map Ψ
  have hμH : μH.IsHaarMeasure := Ψ.isHaarMeasure_map μT
  have hμH' : μH.IsMulRightInvariant := isMulRightInvariant_map Ψ μT
  have hclosed : IsClosed ((glCentralizer (j u * x) : Subgroup G) : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  let : LocallyCompactSpace (glCentralizer (j u * x)) := hclosed.locallyCompactSpace
  let : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (glCentralizer (j u * x)) :=
    hclosed.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
  have hμHr : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  have hmap : μH.map Subtype.val = μT.map (fun t => j t.val) := by
    rw [Measure.map_map continuous_subtype_val.measurable (map_continuous Ψ).measurable]
    rfl
  refine ⟨μH, hμH, hμH', hμHr, hmap, compatibleMeasureExists _ hclosed μG μH, ?_⟩
  intro νG hG
  exact (hcomp μH μT νG νS hG hS hmap hconv).2

omit [ProperSpace K] [CharZero K] [SecondCountableTopology K] [TotallyDisconnectedSpace K] in
/-- **The slice descent at the identity.** If `HasOrdinarySliceIntegralDescent` holds on a
neighborhood `V` of `0` with test function `b`, for a right Haar measure `μS` on `S[x]ˣ`, then
for the centralizer measure `μH` of `x` whose image in `GL_n(K)` is the image of `μS`, and every
quotient measure compatible with `μG` and `μH`, the orbital integral of `f` at `x` is `b(0)`. -/
theorem HasOrdinarySliceIntegralDescent.orbitalIntegral_eq {x : G} [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace (S[x])ˣ] [BorelSpace (S[x])ˣ] {μG : Measure G}
    {μS : Measure (S[x])ˣ} {f : SchwartzBruhat G} {V : Set (S[x])} {b : SchwartzBruhat (S[x])}
    (hD : HasOrdinarySliceIntegralDescent x μG μS f V b) (hV : (0 : S[x]) ∈ V)
    [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (μH : Measure (glCentralizer x)) [μH.IsMulRightInvariant]
    (hμH : μH.map Subtype.val = μS.map (Units.map (S[x]).val.toMonoidHom))
    (νG : Measure (LeftQuotient (glCentralizer x))) (hνG : IsCompatible _ μG μH νG) :
    orbitalIntegral x νG f = b 0 := by
  let : IsTopologicalRing (S[x]) := inferInstanceAs (IsTopologicalRing (S[x]).toSubring)
  let j := Units.map (S[x]).val.toMonoidHom
  have hj := isClosedEmbedding_fixedUnits (1 : K ≃ₐ[K] K) x
  have hT : ∀ g, g ∈ conjugationCentralizer ((1 : (S[x])ˣ).val - 1) := by
    intro g
    rw [Units.val_one, sub_self, conjugationCentralizer_zero]
    exact Subgroup.mem_top g
  let e := continuousMulEquivOfForallMem _ hT
  let μT := μS.map e
  have : μT.IsHaarMeasure := e.isHaarMeasure_map μS
  have : μT.IsMulRightInvariant := isMulRightInvariant_map e μS
  have hμT : μT.map Subtype.val = μS := by
    rw [Measure.map_map continuous_subtype_val.measurable (map_continuous e).measurable]
    exact Measure.map_id
  have := subsingleton_leftQuotient_of_forall_mem hT
  have hconv : OrbitalIntegralConverges ((1 : (S[x])ˣ).val - 1)
      (Measure.dirac (Quotient.mk _ 1)) := fun φ => by
    rw [show orbitalIntegrand ((1 : (S[x])ˣ).val - 1) φ =
        fun _ => orbitalIntegrand ((1 : (S[x])ˣ).val - 1) φ (Quotient.mk _ 1) from
      funext fun q => congrArg _ (Subsingleton.elim q _)]
    exact integrable_const _
  obtain ⟨μH', _, _, _, hmap, -, hint⟩ := hD 1 (by simpa using hV) μT _
    (isCompatible_dirac_of_forall_mem _ hT μS μT hμT) hconv
  have hclosed : IsClosed ((glCentralizer x : Subgroup G) : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  refine twistedOrbitalIntegral_eq_of_map_eq (MonoidHom.id G) (fun _ => Subtype.val)
    (μH' := μH') ?_ (MeasurableEmbedding.subtype_coe hclosed.measurableSet) ?_
    (fun ν hν => ?_) νG hνG
  · rw [map_one, one_mul]
  · rw [hmap, hμH]
    change (μS.map e).map _ = _
    rw [Measure.map_map (show Measurable fun t : conjugationCentralizer
        ((1 : (S[x])ˣ).val - 1) => j t.val from
          (hj.continuous.comp continuous_subtype_val).measurable)
      (map_continuous e).measurable]
    rfl
  · refine (hint ν hν).trans ?_
    rw [show orbitalIntegrand ((1 : (S[x])ˣ).val - 1) ⇑b =
        fun _ => orbitalIntegrand ((1 : (S[x])ˣ).val - 1) ⇑b (Quotient.mk _ 1) from
      funext fun q => congrArg _ (Subsingleton.elim q _), integral_const, orbitalIntegrand_mk]
    simp

end Ordinary

end Langlands.BaseChange

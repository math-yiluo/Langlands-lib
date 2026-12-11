import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.BaseChange.Unitary.ElementaryOrbitMatching
import Langlands.BaseChange.Unitary.SimilitudeSplitOrbital
import Langlands.BaseChange.Unitary.SimilitudeRegularClasses
import Langlands.BaseChange.Unitary.SimilitudeHaarUnimodular
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrability
import Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Batteries.Tactic.OpenPrivate

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Labesse's matching of elementary functions on regular stable classes -/

noncomputable section

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

namespace Langlands.BaseChange.Unitary

/-- Two finite sums agree when a relation matches their nonzero terms one to one and
related terms are equal. -/
theorem sum_eq_of_matchingRel {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (f : ι → M) (g : κ → M) (R : ι → κ → Prop)
    (hf : ∀ i, f i ≠ 0 → ∃ j, R i j) (hg : ∀ j, g j ≠ 0 → ∃ i, R i j)
    (hl : ∀ i i' j, R i j → R i' j → i = i') (hr : ∀ i j j', R i j → R i j' → j = j')
    (he : ∀ i j, R i j → f i = g j) : ∑ i, f i = ∑ j, g j := by
  classical
  refine Finset.sum_bij_ne_zero (fun i _ hi => (hf i hi).choose)
    (fun _ _ _ => Finset.mem_univ _) (fun i₁ _ h₁ i₂ _ h₂ heq => ?_) (fun j _ hj => ?_)
    (fun i _ hi => he _ _ (hf i hi).choose_spec)
  · have h1 := (hf i₁ h₁).choose_spec
    have h2 := (hf i₂ h₂).choose_spec
    rw [heq] at h1
    exact hl _ _ _ h1 h2
  · obtain ⟨i, hi⟩ := hg j hj
    have hfi : f i ≠ 0 := by rw [he i j hi]; exact hj
    exact ⟨i, Finset.mem_univ _, hfi, hr _ _ _ (hf i hfi).choose_spec hi⟩

/-- A nonzero orbit mass sum has a point to act on. -/
theorem nonempty_of_orbitMassSum_ne_zero {P X : Type*} [Group P] [MulAction P X]
    [MeasurableSpace P] (m : Measure P) (h : orbitMassSum X m ≠ 0) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  have : IsEmpty (Quotient (MulAction.orbitRel P X)) :=
    ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
  exact h (by unfold orbitMassSum; exact tsum_empty)

/-- A nonzero orbit mass sum of saturated cosets has a twisted conjugate in the set. -/
theorem exists_twistedConj_mem_of_orbitMassSum_ne_zero {G : Type*} [Group G] (θ : G →* G)
    (δ : G) (K : Subgroup G) (S : Set G) [MeasurableSpace (twistedCentralizer θ δ)]
    (m : Measure (twistedCentralizer θ δ))
    (h : orbitMassSum (saturatedFixedCosets θ δ K S) m ≠ 0) :
    ∃ y : G, twistedConj θ y δ ∈ S := by
  obtain ⟨⟨q, y, -, hy⟩⟩ := nonempty_of_orbitMassSum_ne_zero m h
  exact ⟨y, hy⟩

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- Compatible quotient measures exist for prescribed right-invariant Haar measures on
closed twisted centralizers. -/
theorem exists_regularOrbitalMeasures {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (τ : G →* G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {X : Set G} (m : ∀ x : X, Measure (twistedCentralizer τ (x : G)))
    (hClosed : ∀ x : X, IsClosed (twistedCentralizer τ x.val : Set G))
    (hHaar : ∀ x, (m x).IsHaarMeasure) (hRight : ∀ x, (m x).IsMulRightInvariant) :
    ∃ o : RegularOrbitalMeasures τ μ X, o.centralizer = m := by
  have hquot (x : X) : let _ := hRight x
      CompatibleMeasureExists (twistedCentralizer τ x.val) μ (m x) := by
    let H := twistedCentralizer τ x.val
    let : LocallyCompactSpace H := (hClosed x).locallyCompactSpace
    let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
    have := hHaar x
    have := hRight x
    exact compatibleMeasureExists H (hClosed x) μ (m x)
  exact ⟨{ centralizer := m
           quotient := fun x => (hquot x).choose
           haar := hHaar
           rightInvariant := hRight
           compatible := fun x => (hquot x).choose_spec }, rfl⟩

attribute [local instance] subgroupBorelSpace

universe u v z w a b r c d e

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n}
  (p : SimilitudeElementaryParameter D)
  (KF : CompactOpenLevel D.base.G) (KL : CompactOpenLevel D.upper.G)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (i : D.extension.I) :
    T2Space (D.extension.B i) := (D.extension.localData i).fieldT2

/-- The ordinary orbital integral of the ordinary elementary function is the real orbit mass
sum of the cosets carrying the class into the elementary support. -/
theorem twistedOrbitalIntegral_elementaryFunction
    (hoF : IsOpen (elementarySupport KF p.leviF p.base.t.val 1)) {R : Set D.base.G}
    (o : RegularOrbitalMeasures (MonoidHom.id D.base.G) D.base.normalizedHaar R) (x : R) :
    twistedOrbitalIntegral (MonoidHom.id D.base.G) (x : D.base.G) (o.quotient x) (elementaryFunction p KF hoF) =
      ((orbitMassSum (saturatedFixedCosets (MonoidHom.id D.base.G) (x : D.base.G) KF.subgroup
        (elementarySupport KF p.leviF p.base.t.val 1)) (o.centralizer x)).toReal : ℂ) := by
  have := o.haar x
  have := o.rightInvariant x
  let : SecondCountableTopology D.base.G := D.base.secondCountableTopology_G
  have hC : IsClosed (twistedCentralizer (MonoidHom.id D.base.G) (x : D.base.G) : Set D.base.G) := by
    rw [twistedCentralizer_id]
    exact D.base.isClosed_centralizer (x : D.base.G)
  let : LocallyCompactSpace (twistedCentralizer (MonoidHom.id D.base.G) (x : D.base.G)) :=
    hC.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer (MonoidHom.id D.base.G) (x : D.base.G)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : D.base.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  have : (o.centralizer x).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact twistedOrbitalIntegral_elementaryTest KF p.leviF p.base.t.val 1
    (MonoidHom.id D.base.G) (fun _ => rfl) (x : D.base.G) hC D.base.normalizedHaar (o.centralizer x)
    (o.quotient x) (o.compatible x) _ _ hoF

/-- The twisted orbital integral of the twisted elementary function is the real orbit mass
sum of the cosets carrying the twisted class into the elementary support. -/
theorem twistedOrbitalIntegral_twistedElementaryFunction (hσ : Continuous D.action)
    (hoL : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)) {R : Set D.upper.G}
    (o : RegularOrbitalMeasures D.action.toMonoidHom D.upper.normalizedHaar R) (δ : R)
    (hC : IsClosed (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G) : Set D.upper.G)) :
    twistedOrbitalIntegral D.action.toMonoidHom (δ : D.upper.G) (o.quotient δ)
        (twistedElementaryFunction p KL hσ hoL) =
      ((orbitMassSum (saturatedFixedCosets D.action.toMonoidHom (δ : D.upper.G) KL.subgroup
        (elementarySupport KL p.leviL p.upper.t.val D.action)) (o.centralizer δ)).toReal : ℂ) := by
  have := o.haar δ
  have := o.rightInvariant δ
  let : SecondCountableTopology D.upper.G := D.upper.secondCountableTopology_G
  let : LocallyCompactSpace (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G)) :=
    hC.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : D.upper.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  have : RegularSpace (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G)) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G)) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  have : SigmaCompactSpace (twistedCentralizer D.action.toMonoidHom (δ : D.upper.G)) := inferInstance
  have : (o.centralizer δ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact twistedOrbitalIntegral_elementaryTest KL p.leviL p.upper.t.val D.action
    D.action.toMonoidHom (fun _ => rfl) (δ : D.upper.G) hC D.upper.normalizedHaar (o.centralizer δ)
    (o.quotient δ) (o.compatible δ) _ hσ hoL

variable {p KF KL}

/-- A nonzero ordinary orbit mass sum comes from a class meeting `(K_F ∩ M_F) t`. -/
theorem exists_levi_of_orbitMassSum_ne_zero_base {x : D.base.G}
    (m : Measure (twistedCentralizer (MonoidHom.id D.base.G) x))
    (h : orbitMassSum (saturatedFixedCosets (MonoidHom.id D.base.G) x KF.subgroup
      (elementarySupport KF p.leviF p.base.t.val 1)) m ≠ 0) :
    ∃ m₀ : p.leviF, (m₀ : D.base.G) ∈ KF.subgroup ∧
      IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) ((m₀ : D.base.G) * p.base.t.val) x := by
  obtain ⟨y, hy⟩ := exists_twistedConj_mem_of_orbitMassSum_ne_zero _ _ _ _ m h
  obtain ⟨m', hm, hx⟩ := exists_isTwistedConjugate_of_mem_elementarySupport
    (σ := (1 : MulAut D.base.G)) (θ := MonoidHom.id D.base.G) (fun _ => rfl) hy
  exact ⟨⟨m', hm.2⟩, hm.1, hx.symm⟩

/-- A nonzero twisted orbit mass sum comes from a class meeting `(K_L ∩ M_L) u`. -/
theorem exists_levi_of_orbitMassSum_ne_zero_upper {δ : D.upper.G}
    (m : Measure (twistedCentralizer D.action.toMonoidHom δ))
    (h : orbitMassSum (saturatedFixedCosets D.action.toMonoidHom δ KL.subgroup
      (elementarySupport KL p.leviL p.upper.t.val D.action)) m ≠ 0) :
    ∃ m₁ : p.leviL, (m₁ : D.upper.G) ∈ KL.subgroup ∧
      IsTwistedConjugate ⊤ D.action.toMonoidHom ((m₁ : D.upper.G) * p.upper.t.val) δ := by
  obtain ⟨y, hy⟩ := exists_twistedConj_mem_of_orbitMassSum_ne_zero _ _ _ _ m h
  obtain ⟨m', hm, hx⟩ := exists_isTwistedConjugate_of_mem_elementarySupport
    (σ := D.action) (θ := D.action.toMonoidHom) (fun _ => rfl) hy
  exact ⟨⟨m', hm.2⟩, hm.1, hx.symm⟩

namespace ElementaryLeviLevel

variable {A : Type c} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (L : ElementaryLeviLevel.{u, v, z, w, a, b, r, c, d, e} (A := A) p KF KL)

attribute [local instance] ElementaryLeviLevel.field ElementaryLeviLevel.commRing

/-- An integral ordinary Levi component of a stable conjugate of a regular `γ` has a
corresponding integral twisted component whose product with `u` is a norm of `γ`. -/
theorem exists_correspond_isNormOf {γ x : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (hx : D.base.IsStablyConjugate γ x) {m₀ : p.leviF} (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup)
    (h : IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) ((m₀ : D.base.G) * p.base.t.val) x) :
    ∃ m₁ : p.leviL, L.ElementaryCorrespond m₀ m₁ ∧
      D.IsNormOf γ ((m₁ : D.upper.G) * p.upper.t.val) := by
  obtain ⟨m₁, hm⟩ := L.exists_correspond_of_base hm₀
  exact ⟨m₁, hm, (ElementaryCorrespond.isNormOf_iff L hm hγ).mpr
    (SimilitudeModel.isStablyConjugate_of_isTwistedConjugate hx h.symm)⟩

/-- An integral twisted Levi component of a norm of a regular `γ` has a corresponding
integral ordinary component whose product with `t` is stably conjugate to `γ`. -/
theorem exists_correspond_isStablyConjugate {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (hδ : D.IsNormOf γ δ) {m₁ : p.leviL}
    (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (h : IsTwistedConjugate ⊤ D.action.toMonoidHom ((m₁ : D.upper.G) * p.upper.t.val) δ) :
    ∃ m₀ : p.leviF, L.ElementaryCorrespond m₀ m₁ ∧
      D.base.IsStablyConjugate γ ((m₀ : D.base.G) * p.base.t.val) := by
  obtain ⟨m₀, hm⟩ := L.exists_correspond_of_upper hm₁
  exact ⟨m₀, hm, (ElementaryCorrespond.isNormOf_iff L hm hγ).mp
    (UnramifiedSimilitudeDatum.isNormOf_of_isTwistedConjugate hδ h.symm)⟩

set_option maxHeartbeats 1000000 in
/-- Orbit mass sums at classes through corresponding Levi components agree. -/
theorem orbitMassSum_eq_of_correspond {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (μ : Measure (D.base.centralizer γ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {x : D.base.G} {δ : D.upper.G} {m₀ : p.leviF} {m₁ : p.leviL}
    (hc : L.ElementaryCorrespond m₀ m₁)
    (hx : IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) ((m₀ : D.base.G) * p.base.t.val) x)
    (hδ : IsTwistedConjugate ⊤ D.action.toMonoidHom ((m₁ : D.upper.G) * p.upper.t.val) δ)
    (hX : D.base.H) (hhX : MulAut.conj hX (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hνX : D.base.multiplier γ = D.base.multiplier x)
    (hd : D.upper.H)
    (hhd : MulAut.conj hd (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hνd : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ))
    (mF : Measure (twistedCentralizer (MonoidHom.id D.base.G) x))
    (mL : Measure (twistedCentralizer D.action.toMonoidHom δ))
    (hmF : mF = μ.map ((D.base.centralizerConj hγ hX hhX hνX).trans
      (centralizerIdEquiv D.base x) : D.base.centralizer γ → _))
    (hmL : mL = μ.map (D.twistedCentralizerConj hγ hd hhd hνd : D.base.centralizer γ → _)) :
    orbitMassSum (saturatedFixedCosets (MonoidHom.id D.base.G) x KF.subgroup
        (elementarySupport KF p.leviF p.base.t.val 1)) mF =
      orbitMassSum (saturatedFixedCosets D.action.toMonoidHom δ KL.subgroup
        (elementarySupport KL p.leviL p.upper.t.val D.action)) mL := by
  obtain ⟨c, hc'⟩ := hc.2.2
  obtain ⟨g, -, hg⟩ := hx
  obtain ⟨g', -, hg'⟩ := hδ
  exact L.orbitMassSum_eq_of_correspondsThrough hc.1 hc.2.1 hc' hγ μ g hg hX hhX hνX g' hg'
    hd hhd hνd mF mL hmF hmL

end ElementaryLeviLevel

set_option maxHeartbeats 2000000 in
/-- Labesse's Proposition 3 on regular stable classes, from the class description, the
unimodularity of both similitude groups and the convergence of regular orbital integrals:
the elementary functions attached to a cyclic Levi level have matching regular stable
orbital integrals. -/
theorem regularStableMatching_elementaryFunctions
    (hClass : UnramifiedSimilitudeRegularClassDescription D)
    (hU : UnramifiedSimilitudeHaarUnimodular D)
    (hI : UnramifiedSimilitudeRegularOrbitalIntegrability D)
    {A : Type c} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (L : ElementaryLeviLevel.{u, v, z, w, a, b, r, c, d, e} (A := A) p KF KL)
    (hσ : Continuous D.action)
    (hoF : IsOpen (elementarySupport KF p.leviF p.base.t.val 1))
    (hoL : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)) :
    RegularStableMatching D (elementaryFunction p KF hoF)
      (twistedElementaryFunction p KL hσ hoL) := by
  intro γ hγ X Y idG σ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrF, hrL⟩ := hClass γ hγ
  refine ⟨hrF, hrL, fun rF rL μ hμ hF hL => ?_⟩
  intro transports
  have hμR : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm μ (D.base.centralizer_mul_comm hγ)
  have hregF (x : X) : D.base.IsRegularSemisimple x.val := by
    obtain ⟨h, hh⟩ := x.property.2
    change D.base.unitary.IsRegularSemisimple _
    rw [← hh]
    exact D.base.unitary.isRegularSemisimple_conj hγ h
  have hregL (δ : Y) : D.upper.IsRegularSemisimple (D.norm δ.val) := by
    obtain ⟨h, hh⟩ := δ.property.2
    change D.upper.unitary.IsRegularSemisimple _
    rw [← hh]
    exact D.upper.unitary.isRegularSemisimple_conj (D.regular_baseChange hγ) h
  have hCF (x : X) : IsClosed (twistedCentralizer idG x.val : Set D.base.G) := by
    rw [twistedCentralizer_id]
    exact D.base.isClosed_centralizer x.val
  have hCL (δ : Y) : IsClosed (twistedCentralizer σ δ.val : Set D.upper.G) :=
    D.isClosed_normTwistedCentralizer hγ (hL δ).val (hL δ).property δ.property.1
  refine ⟨?_, fun oF oL hT => ⟨fun i => ?_, fun j => ?_, ?_⟩⟩
  · let : SecondCountableTopology D.base.G := D.base.secondCountableTopology_G
    let : SecondCountableTopology D.upper.G := D.upper.secondCountableTopology_G
    have : D.base.normalizedHaar.IsHaarMeasure := by
      unfold SimilitudeModel.normalizedHaar; infer_instance
    have : D.upper.normalizedHaar.IsHaarMeasure := by
      unfold SimilitudeModel.normalizedHaar; infer_instance
    have := hU.1
    have := hU.2
    let eF (x : X) := (D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
      (centralizerIdEquiv D.base x.val)
    let eL (δ : Y) : D.base.centralizer γ ≃ₜ* twistedCentralizer σ δ.val :=
      D.twistedCentralizerConj hγ (hL δ).val (hL δ).property δ.property.1
    obtain ⟨oF, hoF'⟩ := exists_regularOrbitalMeasures idG D.base.normalizedHaar
      (fun x : X => μ.map (eF x)) hCF (fun x => (eF x).isHaarMeasure_map μ)
      (fun x => isMulRightInvariant_map (eF x) μ)
    obtain ⟨oL, hoL'⟩ := exists_regularOrbitalMeasures σ D.upper.normalizedHaar
      (fun δ : Y => μ.map (eL δ)) hCL (fun δ => (eL δ).isHaarMeasure_map μ)
      (fun δ => isMulRightInvariant_map (eL δ) μ)
    exact ⟨oF, oL, fun x => congrFun hoF' x, fun δ => congrFun hoL' δ⟩
  · exact hI.1 _ (hregF (rF.rep i)) _ _ (oF.haar _) (oF.rightInvariant _) _ (oF.compatible _)
  · exact hI.2 _ (hregL (rL.rep j)) _ _ (oL.haar _) (oL.rightInvariant _) _ (oL.compatible _)
  · obtain ⟨hTF, hTL⟩ := hT
    unfold ConjugacyRepresentatives.signedOrbitalIntegral
    simp only [one_mul]
    rw [Finset.sum_congr rfl fun i _ => twistedOrbitalIntegral_elementaryFunction p KF hoF oF
        (rF.rep i),
      Finset.sum_congr rfl fun j _ => twistedOrbitalIntegral_twistedElementaryFunction p KL hσ hoL
        oL (rL.rep j) (hCL _)]
    refine sum_eq_of_matchingRel _ _ (fun i j => ∃ (m₀ : p.leviF) (m₁ : p.leviL),
        L.ElementaryCorrespond m₀ m₁ ∧
        IsTwistedConjugate ⊤ idG ((m₀ : D.base.G) * p.base.t.val) (rF.rep i : D.base.G) ∧
        IsTwistedConjugate ⊤ σ ((m₁ : D.upper.G) * p.upper.t.val) (rL.rep j : D.upper.G))
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have hne : orbitMassSum (saturatedFixedCosets (MonoidHom.id D.base.G) (rF.rep i : D.base.G) KF.subgroup
          (elementarySupport KF p.leviF p.base.t.val 1)) (oF.centralizer (rF.rep i)) ≠ 0 := by
        intro h0
        apply hi
        simp only [h0, ENNReal.toReal_zero, Complex.ofReal_zero]
      obtain ⟨m₀, hm₀, hx⟩ := exists_levi_of_orbitMassSum_ne_zero_base _ hne
      obtain ⟨m₁, hc, hN⟩ := L.exists_correspond_isNormOf hγ (rF.rep i).property hm₀ hx
      obtain ⟨j, hj⟩ := rL.covers ⟨_, hN⟩
      exact ⟨j, m₀, m₁, hc, hx, hj.symm⟩
    · intro j hj
      have hne : orbitMassSum (saturatedFixedCosets D.action.toMonoidHom (rL.rep j : D.upper.G) KL.subgroup
          (elementarySupport KL p.leviL p.upper.t.val D.action)) (oL.centralizer (rL.rep j)) ≠ 0 := by
        intro h0
        apply hj
        simp only [h0, ENNReal.toReal_zero, Complex.ofReal_zero]
      obtain ⟨m₁, hm₁, hδ⟩ := exists_levi_of_orbitMassSum_ne_zero_upper _ hne
      obtain ⟨m₀, hc, hS⟩ := L.exists_correspond_isStablyConjugate hγ (rL.rep j).property hm₁ hδ
      obtain ⟨i, hi⟩ := rF.covers ⟨_, hS⟩
      exact ⟨i, m₀, m₁, hc, hi.symm, hδ⟩
    · rintro i i' j ⟨m₀, m₁, hc, hi, hj⟩ ⟨m₀', m₁', hc', hi', hj'⟩
      have h₁ := (L.isTwistedConjugate_iff hc hc').mpr (hj.trans hj'.symm)
      exact rF.distinct i i' (hi.symm.trans (h₁.trans hi'))
    · rintro i j j' ⟨m₀, m₁, hc, hi, hj⟩ ⟨m₀', m₁', hc', hi', hj'⟩
      have h₁ := (L.isTwistedConjugate_iff hc hc').mp (hi.trans hi'.symm)
      exact rL.distinct j j' (hj.symm.trans (h₁.trans hj'))
    · rintro i j ⟨m₀, m₁, hc, hi, hj⟩
      rw [L.orbitMassSum_eq_of_correspond hγ μ hc hi hj (hF (rF.rep i)).val
        (hF (rF.rep i)).property (rF.rep i).property.1 (hL (rL.rep j)).val
        (hL (rL.rep j)).property (rL.rep j).property.1 _ _ (hTF (rF.rep i)) (hTL (rL.rep j))]

variable (D) in
/-- Labesse's matching of elementary functions follows from the description of the regular
classes, the unimodularity of the two similitude groups and the convergence of regular
orbital integrals. -/
def UnramifiedSimilitudeRegularElementaryMatchingReduction : Prop :=
  UnramifiedSimilitudeRegularClassDescription D → UnramifiedSimilitudeHaarUnimodular D →
    UnramifiedSimilitudeRegularOrbitalIntegrability D →
      UnramifiedSimilitudeRegularElementaryMatching.{u, v, z, w, a, b, r, c, d, e} D

variable (D) in
/-- Proof of `UnramifiedSimilitudeRegularElementaryMatchingReduction`. -/
theorem unramifiedSimilitudeRegularElementaryMatchingReduction :
    UnramifiedSimilitudeRegularElementaryMatchingReduction.{u, v, z, w, a, b, r, c, d, e} D :=
  fun hClass hU hI _ _ _ _ _ _ _ _ L _ _ hσ hoF hoL =>
    regularStableMatching_elementaryFunctions hClass hU hI L hσ hoF hoL

end Langlands.BaseChange.Unitary

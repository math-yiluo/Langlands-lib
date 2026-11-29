import Langlands.BaseChange.SupercuspidalCuspFormStatement
import Langlands.BaseChange.RankOneCyclicOrbitalGeometry
import Langlands.Representation.Hecke.ActionProjection
import Langlands.Representation.OrbitSpan

/-! # Supercuspidal cusp-form pseudo-coefficients in ranks zero and one -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis QuotientIntegration TraceFormula JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u uV uW

private theorem finrank_eq_one_of_central
    {G : Type u} [Group G] (hZ : Subgroup.center G = ⊤)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hirr : π.IsIrreducible)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep π χ) :
    Module.finrank ℂ V = 1 := by
  let := hirr
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : (ℂ ∙ v : Submodule ℂ V) = ⊤ := by
    apply top_unique
    rw [← span_range_orbit_eq_top hirr hv, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    let z : Subgroup.center G := ⟨g, hZ.symm ▸ Subgroup.mem_top g⟩
    exact Submodule.mem_span_singleton.mpr ⟨(χ z : ℂ), (hχ z v).symm⟩
  rw [← finrank_top, ← hspan, finrank_span_singleton hv]

private theorem equiv_of_same_centralCharacter
    {G : Type u} [Group G] (hZ : Subgroup.center G = ⊤)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W)
    (hirr : π.IsIrreducible) (hρ : ρ.IsIrreducible)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep π χ)
    (hρχ : HasCentralCharacterRep ρ χ) : Nonempty (ρ.Equiv π) := by
  have hV := finrank_eq_one_of_central hZ π hirr hχ
  have hW := finrank_eq_one_of_central hZ ρ hρ hρχ
  let : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [hV]; decide)
  let : FiniteDimensional ℂ W := FiniteDimensional.of_finrank_pos (by rw [hW]; decide)
  let e : W ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ (hW.trans hV.symm)
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  ext w
  let z : Subgroup.center G := ⟨g, hZ.symm ▸ Subgroup.mem_top g⟩
  change e (ρ (z : G) w) = π (z : G) (e w)
  rw [hρχ, hχ, map_smul]

private theorem center_eq_top_of_rank_le_one {F : Type u} [Field F]
    {n : ℕ} (hn : n ≤ 1) : Subgroup.center (GeneralLinear n F) = ⊤ := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · have : Subsingleton (GeneralLinear 0 F) :=
      ⟨fun a b => Units.ext (Matrix.ext fun i _ => Fin.elim0 i)⟩
    exact top_unique fun _ _ => Subgroup.mem_center_iff.mpr fun _ => Subsingleton.elim _ _
  · exact top_unique fun x _ => Subgroup.mem_center_iff.mpr fun g => by
      have hx : x ∈ glCentralizer g := glCentralizer_rankOne g ▸ Subgroup.mem_top x
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
      exact hx.symm

private theorem orbitalIntegral_eq_of_central
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {γ : G} (hγ : γ ∈ Subgroup.center G)
    {μγ : Measure (twistedCentralizer (MonoidHom.id G) γ)} [μγ.IsMulRightInvariant]
    {νγ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))}
    (hν : IsCompatible _ μ μγ νγ) (f : G → ℂ) (hf : f γ ≠ 0) :
    orbitalIntegral γ νγ f ≠ 0 := by
  let H := twistedCentralizer (MonoidHom.id G) γ
  have hH (x : G) : x ∈ H := by
    rw [show H = Subgroup.centralizer {γ} from twistedCentralizer_id γ,
      Subgroup.mem_centralizer_singleton_iff]
    exact Subgroup.mem_center_iff.mp hγ x
  have : Subsingleton (LeftQuotient H) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (hH (y * x⁻¹)))⟩
  have : Finite (LeftQuotient H) := Finite.of_subsingleton
  have : CompactSpace (LeftQuotient H) := Finite.compactSpace
  let := hν.regular
  have hmass : νγ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨Measure.measure_univ_eq_zero.not.mpr hν.nonzero, isCompact_univ.measure_ne_top⟩
  have heq (q : LeftQuotient H) : twistedOrbitFunction (MonoidHom.id G) γ f q = f γ := by
    have hq : q = Quotient.mk _ 1 := Subsingleton.elim _ _
    rw [hq, twistedOrbitFunction_mk]
    simp
  unfold orbitalIntegral twistedOrbitalIntegral
  simp_rw [heq, integral_const]
  exact smul_ne_zero hmass hf

/-- The normalized indicator of a compact open subgroup fixing the representation
has the cusp-form, trace and orbital properties in ranks zero and one. The
representation is irreducible with a central character. -/
def SupercuspidalCuspFormSmallRankStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ}
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] : Prop :=
  n ≤ 1 → π.IsIrreducible → HasCentralCharacterRep π χ →
    ∃ f : SchwartzBruhat (GeneralLinear n F),
      HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
      IsPseudoCoefficient μ χ π hπ f ∧
      (∀ (V' : Type uV) [AddCommGroup V'] [Module ℂ V']
        (ρ : Representation ℂ (GeneralLinear n F) V') (hρ : IsAdmissible ρ),
        ρ.IsIrreducible → HasCentralCharacterRep ρ χ → IsEmpty (ρ.Equiv π) →
        Character.distribution μ ρ hρ f = 0) ∧
      ∃ U ∈ nhds (1 : GeneralLinear n F), ∀ γ ∈ U, IsRegularElliptic γ →
        ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ μγ νγ →
          orbitalIntegral γ νγ (f : GeneralLinear n F → ℂ) ≠ 0

/-- The compact-open indicator construction in ranks zero and one. -/
theorem exists_supercuspidalCuspForm_of_rank_le_one
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ}
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] :
    SupercuspidalCuspFormSmallRankStatement π hπ χ μ := by
  intro hn hirr hχ
  have hZ := center_eq_top_of_rank_le_one (F := F) hn
  have hd := finrank_eq_one_of_central hZ π hirr hχ
  let : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    let := hirr
    let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
    exact exists_ne 0
  obtain ⟨L, hL⟩ := hπ.1 v
  obtain ⟨K, hK, hKL⟩ :=
    LocalFieldTopology.generalLinear_compactOpen F n (L : Set (GeneralLinear n F))
      (L.isOpen.mem_nhds L.one_mem)
  let f : SchwartzBruhat (GeneralLinear n F) := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  have hfix (w : V) : w ∈ fixedVectors π K.toSubgroup := by
    have hw : w ∈ (ℂ ∙ v : Submodule ℂ V) := by
      have htop : (ℂ ∙ v : Submodule ℂ V) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hd])
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    intro k
    change π (k : GeneralLinear n F) (a • v) = a • v
    have hk : π (k : GeneralLinear n F) v = v := hL ⟨k, hKL k.property⟩
    rw [map_smul, hk]
  have htrace : Character.distribution μ π hπ f = 1 := by
    rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient,
      Character.finiteRankIntegratedAction_coe]
    have hact : Hecke.integratedAction μ π hπ.1 f = LinearMap.id :=
      LinearMap.ext fun w => Hecke.heckeAction_normalizedIndicator_of_fixed μ π hπ.1 K hK (hfix w)
    rw [hact, LinearMap.trace_id, hd, Nat.cast_one]
  have hzero (W : Type uV) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n F) W) (hρ : IsAdmissible ρ)
      (hρirr : ρ.IsIrreducible) (hρχ : HasCentralCharacterRep ρ χ)
      (hne : IsEmpty (ρ.Equiv π)) : Character.distribution μ ρ hρ f = 0 :=
    (equiv_of_same_centralCharacter hZ π ρ hirr hρirr hχ hρχ).elim
      fun e => (hne.false e).elim
  refine ⟨f, hasVanishingConstantTerms_of_le_one hn _, ⟨hχ, htrace, ?_⟩, hzero, ?_⟩
  · intro W _ _ ρ hρ hρirr _ hρχ hne
    exact hzero W ρ hρ hρirr hρχ hne
  · refine ⟨K, K.isOpen.mem_nhds K.one_mem, ?_⟩
    intro γ hγ _ μγ _ _ νγ hν
    apply orbitalIntegral_eq_of_central (hZ.symm ▸ Subgroup.mem_top γ) hν
    change Hecke.HeckeAlgebra.normalizedIndicator μ K hK γ ≠ 0
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_mem hγ, mul_one]
    exact inv_ne_zero (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK)

end Langlands.BaseChange

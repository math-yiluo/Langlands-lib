import Langlands.BaseChange.Unitary.ElementaryClassRelation
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Orbit masses of the elementary functions at corresponding elements -/

noncomputable section

open Langlands.Shimura (CompactOpenLevel)
open Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.BaseChange.Unitary

section Shortcut

/-- The group structure of a similitude group, as a direct instance. -/
instance (priority := high) SimilitudeModel.groupG {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) : Group C.G := inferInstance

/-- The group structure of the ambient unit group of a similitude model, as a direct
instance. -/
instance (priority := high) SimilitudeModel.groupH {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) : Group C.H := inferInstance

variable {G : Type*} [Group G]

/-- The action of a twisted centralizer on the cosets of a subgroup, as a direct instance. -/
instance (priority := high) twistedCentralizer.smulQuotient (θ : G →* G) (δ : G)
    (K : Subgroup G) : SMul (twistedCentralizer θ δ) (G ⧸ K) := inferInstance

/-- The action of a twisted centralizer on the cosets of a subgroup, as a direct instance. -/
instance (priority := high) twistedCentralizer.mulActionQuotient (θ : G →* G) (δ : G)
    (K : Subgroup G) : MulAction (twistedCentralizer θ δ) (G ⧸ K) := inferInstance

/-- The action of a twisted centralizer on its saturated cosets, as a direct instance. -/
instance (priority := high) saturatedFixedCosets.mulAction (θ : G →* G) (δ : G)
    (K : Subgroup G) (S : Set G) :
    MulAction (twistedCentralizer θ δ) (saturatedFixedCosets θ δ K S) := inferInstance

/-- The action of a twisted centralizer on its fixed cosets, as a direct instance. -/
instance (priority := high) twistedFixedCosets.mulAction (θ : G →* G) (δ : G)
    (K : Subgroup G) : MulAction (twistedCentralizer θ δ) (twistedFixedCosets θ δ K) :=
  inferInstance

end Shortcut

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The twisted orbital integral of an elementary test function is the orbit mass sum of the
cosets carrying the orbit into the support: the factor `μ(K)` of the double coset masses
cancels the normalization of the test function. -/
theorem twistedOrbitalIntegral_elementaryTest (K : CompactOpenLevel G) (M : Subgroup G) (t : G)
    (σ : MulAut G) (θ : G →* G) (hθ : ∀ g, θ g = σ g) (δ : G)
    [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
    (hC : IsClosed (twistedCentralizer θ δ : Set G))
    (μ : Measure G) [IsHaarMeasure μ]
    (m : Measure (twistedCentralizer θ δ)) [IsHaarMeasure m] [m.Regular] [m.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible (twistedCentralizer θ δ) μ m ν)
    (hM : IsClosed (M : Set G)) (hσ : Continuous σ)
    (hopen : IsOpen (elementarySupport K M t σ)) :
    twistedOrbitalIntegral θ δ ν (elementaryTest K M t σ μ hM hσ hopen) =
      ((orbitMassSum (saturatedFixedCosets θ δ K.subgroup (elementarySupport K M t σ))
        m).toReal : ℂ) := by
  have hS := elementarySupport_saturated K M t σ θ hθ
  have hf : (elementaryTest K M t σ μ hM hσ hopen : G → ℂ) =
      ((μ (K.subgroup : Set G)).toReal : ℂ)⁻¹ •
        (elementarySupport K M t σ).indicator (fun _ => (1 : ℂ)) := by
    funext x
    rw [elementaryTest_apply]
    rfl
  have hpos : μ (K.subgroup : Set G) ≠ 0 :=
    (K.openSubgroup.isOpen.measure_pos μ ⟨1, K.subgroup.one_mem⟩).ne'
  have hfin : μ (K.subgroup : Set G) ≠ ∞ := K.isCompact.measure_lt_top.ne
  have hreal : ((μ (K.subgroup : Set G)).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hpos hfin).ne'
  rw [hf, twistedOrbitalIntegral_const_smul,
    twistedOrbitalIntegral_saturated θ δ K.openSubgroup _ hS ν,
    measure_saturatedPiece_eq θ δ hC K.openSubgroup K.isCompact _ hS μ m ν hν,
    ENNReal.toReal_mul, Complex.ofReal_mul, ← mul_assoc]
  have h1 : ((μ (K.subgroup : Set G)).toReal : ℂ)⁻¹ * ((μ (K.openSubgroup : Set G)).toReal : ℂ) =
      1 := inv_mul_cancel₀ hreal
  rw [h1, one_mul]

end Generic

section Matrix

variable {k : Type*} [Field k] {n : ℕ}

/-- Two conjugations of units agreeing on a regular semisimple unit agree on its commutant. -/
theorem units_conj_eq_of_commute_regular {a a' b Q₁ Q₂ : Matrix.GeneralLinearGroup (Fin n) k}
    (ha : (a : Matrix (Fin n) (Fin n) k).charpoly.Separable) (hb : Commute b a)
    (h₁ : Q₁ * a * Q₁⁻¹ = a') (h₂ : Q₂ * a * Q₂⁻¹ = a') :
    Q₁ * b * Q₁⁻¹ = Q₂ * b * Q₂⁻¹ := by
  apply Units.ext
  have h₁' := congrArg Units.val h₁
  have h₂' := congrArg Units.val h₂
  simp only [Units.val_mul] at h₁' h₂' ⊢
  exact conj_eq_of_commute_regular ha hb.units_val h₁' h₂'

end Matrix

section LeviKottwitz

variable {G G' A : Type*} [Group G] [Group G'] [Group A]
  {K M : Subgroup G} {t : G} {θ' : G' →* G'} {K' M' : Subgroup G'} {u : G'}
  (ht : ∀ z ∈ M, MonoidHom.id G z * t = t * MonoidHom.id G z)
  (hL : LeviDescent (MonoidHom.id G) K M t)
  (hθ'M' : ∀ z ∈ M', θ' z ∈ M') (hu : ∀ z ∈ M', θ' z * u = u * θ' z)
  (hL' : LeviDescent θ' K' M' u)
  {Dk : KottwitzLevel A} (tw : KottwitzTwist Dk.l)
  (φ : M ≃* Dk.G) (φ' : M' ≃* Dk.GE)
  (hφ : ∀ z, φ (leviTwist (θ := MonoidHom.id G) (M := M) (fun _ hz => hz) z) =
    MonoidHom.id Dk.G (φ z))
  (hφ' : ∀ z, φ' (leviTwist hθ'M' z) = (Dk.theta tw).toMonoidHom (φ' z))
  (hK : ∀ z, φ z ∈ Dk.K ↔ z ∈ K.comap M.subtype)
  (hK' : ∀ z, φ' z ∈ Dk.KE ↔ z ∈ K'.comap M'.subtype)
  {m₀ : M} {m₁ : M'} (hm₀ : (m₀ : G) ∈ K) (hm₁ : (m₁ : G') ∈ K') {c : A}
  (hc : Dk.correspondsThrough tw (φ m₀) (φ' m₁) c) (g : G) (g' : G')

/-- The composite of the conjugation to `m₀ t`, Labesse's descent to the Levi, its
fixed-point presentation, Kottwitz's fixed-point transport, the presentation and descent on
the twisted side and the twisted conjugation from `m₁ u`. -/
def leviKottwitzTransport :
    ActionTransport
      (twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) g ((m₀ : G) * t)))
      (saturatedFixedCosets (MonoidHom.id G) (twistedConj (MonoidHom.id G) g ((m₀ : G) * t)) K
        (elementarySet (MonoidHom.id G) K M t))
      (twistedCentralizer θ' (twistedConj θ' g' ((m₁ : G') * u)))
      (saturatedFixedCosets θ' (twistedConj θ' g' ((m₁ : G') * u)) K'
        (elementarySet θ' K' M' u)) :=
  (saturatedConjTransport (MonoidHom.id G) ((m₀ : G) * t) g K
    (elementarySet (MonoidHom.id G) K M t)).trans
  ((leviTransport (fun _ hz => hz) ht hL m₀ hm₀).symm.trans
  ((fixedCosetsMulEquivTransport φ hφ hK (δ := m₀) (δ' := φ m₀) rfl).trans
  ((Dk.exists_actionTransport tw hc).choose.trans
  ((fixedCosetsMulEquivTransport φ' hφ' hK' (δ := m₁) (δ' := φ' m₁) rfl).symm.trans
  ((leviTransport hθ'M' hu hL' m₁ hm₁).trans
  (saturatedConjTransport θ' ((m₁ : G') * u) g' K' (elementarySet θ' K' M' u)).symm)))))

/-- The centralizer part of the composite transport: conjugation by `g`, the fixed-point
presentations and conjugation by the witness `c`, then conjugation by `g'⁻¹`. -/
theorem leviKottwitzTransport_spec
    (z : twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) g ((m₀ : G) * t))) :
    ∃ (x : M) (y : M'), (x : G) = g * z * g⁻¹ ∧
      (y : G') = g' * ((leviKottwitzTransport ht hL hθ'M' hu hL' tw φ φ' hφ hφ' hK hK' hm₀ hm₁
        hc g g').f z : G') * g'⁻¹ ∧
      ((φ' y : Dk.GE) : A) = c * ((φ x : Dk.G) : A) * c⁻¹ := by
  have hT4 := (Dk.exists_actionTransport tw hc).choose_spec
  set T4 := (Dk.exists_actionTransport tw hc).choose
  let T1 := saturatedConjTransport (MonoidHom.id G) ((m₀ : G) * t) g K
    (elementarySet (MonoidHom.id G) K M t)
  let T2 := leviTransport (fun _ hz => hz) ht hL m₀ hm₀
  let T3 := fixedCosetsMulEquivTransport φ hφ hK (δ := m₀) (δ' := φ m₀) rfl
  let T5 := fixedCosetsMulEquivTransport φ' hφ' hK' (δ := m₁) (δ' := φ' m₁) rfl
  let x' := T2.f.symm (T1.f z)
  let v := T4.f (T3.f x')
  let y' := T5.f.symm v
  refine ⟨(x' : M), (y' : M'), ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (T2.f.apply_symm_apply (T1.f z))
  · have hfin : ((leviKottwitzTransport ht hL hθ'M' hu hL' tw φ φ' hφ hφ' hK hK' hm₀ hm₁
        hc g g').f z : G') = g'⁻¹ * ((y' : M') : G') * g' := rfl
    rw [hfin]
    group
  · have e5 : T5.f y' = v := T5.f.apply_symm_apply v
    have e3 : ((T5.f y' : Dk.GE)) = φ' (y' : M') := rfl
    rw [← e3, e5]
    exact hT4 _

end LeviKottwitz


section OrbitMassMap

variable {C P X Q Y : Type*} [Group C] [Group P] [Group Q] {_ : MulAction P X}
  {_ : MulAction Q Y} [TopologicalSpace C] [TopologicalSpace P] [TopologicalSpace Q]
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace P] [BorelSpace P]
  [MeasurableSpace Q] [BorelSpace Q] [MeasurableMul Q]

/-- Orbit mass sums agree along a transport whose group isomorphism carries one
parametrization of the acting groups to the other, for the two image measures. -/
theorem orbitMassSum_map_eq (T : ActionTransport P X Q Y) (μ : Measure C) (Φ : C ≃ₜ* P)
    (Ψ : C ≃ₜ* Q) (m : Measure P) (m' : Measure Q) (hm : m = μ.map Φ) (hm' : m' = μ.map Ψ)
    [m'.IsMulLeftInvariant] [m'.IsMulRightInvariant] (h : ∀ z, T.hom (Φ z) = Ψ z) :
    orbitMassSum X m = orbitMassSum Y m' := by
  have hΨ : MeasurableEmbedding (Ψ : C → Q) := Ψ.toHomeomorph.measurableEmbedding
  have hΦ : MeasurableEmbedding (Φ : C → P) := Φ.toHomeomorph.measurableEmbedding
  refine T.orbitMassSum_eq m m' fun S => ?_
  rw [hm, hm', hΨ.map_apply, hΦ.map_apply]
  congr 1
  ext z
  simp only [Set.mem_preimage]
  rw [← T.hom_apply, h]

end OrbitMassMap

namespace ElementaryLeviLevel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  {p : SimilitudeElementaryParameter D}
  {KF : CompactOpenLevel D.base.G} {KL : CompactOpenLevel D.upper.G}
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (L : ElementaryLeviLevel (A := A) p KF KL)

attribute [local instance] ElementaryLeviLevel.field ElementaryLeviLevel.commRing

theorem fixedF_leviTwist (z : p.leviF) :
    L.fixedF.toMulEquiv (leviTwist (θ := MonoidHom.id D.base.G) (M := p.leviF) (fun _ hz => hz) z) =
      MonoidHom.id L.level.G (L.fixedF.toMulEquiv z) := by
  rw [MonoidHom.id_apply]
  congr 1

theorem leviTwist_action_eq (z : p.leviL) :
    leviTwist (θ := D.action.toMonoidHom) L.action_mem_leviL z = L.leviAction z :=
  Subtype.ext rfl

theorem fixedL_leviTwist (z : p.leviL) :
    L.fixedL.toMulEquiv (leviTwist (θ := D.action.toMonoidHom) L.action_mem_leviL z) =
      (L.level.theta L.twist).toMonoidHom (L.fixedL.toMulEquiv z) := by
  rw [L.leviTwist_action_eq]
  exact L.fixedL_leviAction z

set_option maxHeartbeats 1000000 in
/-- The composite transport for the presentation `L`, at Levi points `m₀`, `m₁` related by
the witness `c`, conjugated by `g` and twisted-conjugated by `g'`. -/
def elementaryTransport {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    (g : D.base.G) (g' : D.upper.G) :=
  leviKottwitzTransport (G := D.base.G) (G' := D.upper.G) (K := KF.subgroup) (M := p.leviF)
    (t := p.base.t.val) (θ' := D.action.toMonoidHom) (K' := KL.subgroup) (M' := p.leviL)
    (u := p.upper.t.val) (fun z hz => p.commute_base z hz) (p.leviDescent_base KF)
    L.action_mem_leviL (fun z hz => p.commute_upper _ (L.action_mem_leviL z hz))
    L.leviDescent_upper L.twist L.fixedF.toMulEquiv L.fixedL.toMulEquiv L.fixedF_leviTwist
    L.fixedL_leviTwist (fun _ => ⟨L.mem_KF_of_fixedF, L.fixedF_mem_K⟩)
    (fun _ => ⟨L.mem_KL_of_fixedL, L.fixedL_mem_KE⟩) hm₀ hm₁ hc g g'

end ElementaryLeviLevel

end Langlands.BaseChange.Unitary

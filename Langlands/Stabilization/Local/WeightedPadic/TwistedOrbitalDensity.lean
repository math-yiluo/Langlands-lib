import Langlands.Stabilization.Local.WeightedPadic.OrbitDensity
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassLocallyClosed

/-! # Twisted invariant distributions from all rational orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private Twisted.smooth_source from Langlands.Stabilization.Local.TwistedDimensionProof
open private orbit_value from Langlands.Stabilization.Local.WeightedPadic.TwistedDensityReduction
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

/-- A single test killed by a convergent orbital integral on each relevant
rational orbit is killed by every twisted covariant distribution. -/
def TwistedOrbitalDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ T : Distribution (rationalPoints M.G),
    (∀ (x : rationalPoints M.G) (f : SchwartzBruhat (rationalPoints M.G)),
      T (Hecke.TestFunction.pullback
        (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f) =
          (M.D.ω x : ℂ) * T f) →
    ∀ f : SchwartzBruhat (rationalPoints M.G),
      (∀ x : rationalPoints M.G, (rationalTwist M.α).centralizer x ≤ M.D.ω.ker →
        ∃ (H : Subgroup (rationalPoints M.G)) (h : H ≤ (rationalTwist M.α).centralizer x)
          (m : OrbitMeasure M.D.dg H),
          (∀ k : SchwartzBruhat (rationalPoints M.G),
            Integrable (weightedOrbit (rationalTwist M.α) x h M.D.ω k) m.ν) ∧
          orbital (rationalTwist M.α) x h m M.D.ω f = 0) → T f = 0

section Support

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [TotallyDisconnectedSpace X] [MeasurableSpace G] [BorelSpace G] in
private theorem orbit_patch {ω : G →* ℂˣ} (hw : IsLocallyConstant ω) {x : X}
    (ho : IsLocallyClosed (orbit G x)) (hx : ∀ g : G, g • x = x → ω g = 1) :
    ∃ U ∈ 𝓝 x, ∀ g : G, g • x ∈ U → ω g = 1 := by
  let : LocallyCompactSpace (orbit G x) := ho.locallyCompactSpace
  let : ContinuousSMul G (orbit G x) :=
    IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let x' : orbit G x := ⟨x, mem_orbit_self x⟩
  obtain ⟨U,hU,heq⟩ := isOpen_induced_iff.mp
    (isOpenMap_smul_of_sigmaCompact (G := G) x' _ (hw.isOpen_fiber 1))
  have hxU : x' ∈ Subtype.val ⁻¹' U := by
    rw [heq]
    exact ⟨1, map_one _, one_smul _ _⟩
  refine ⟨U, hU.mem_nhds hxU, fun g hg => ?_⟩
  have hm : g • x' ∈ Subtype.val ⁻¹' U := hg
  rw [heq] at hm
  obtain ⟨k,hk,he⟩ := hm
  have he' : k • x = g • x := congrArg Subtype.val he
  have h := hx (k⁻¹ * g) (by rw [mul_smul, ← he', inv_smul_smul])
  simpa only [map_mul, map_inv, show ω k = 1 from hk, inv_one, one_mul] using h

private theorem orbital_support (B : TwistedSpace G X) (ha : ∀ (g : G) (x : X),
    g • x = B.conj g⁻¹ x) {ω : G →* ℂˣ} (hw : IsLocallyConstant ω) (x : X)
    (ho : IsLocallyClosed (orbit G x)) (hk : B.centralizer x ≤ ω.ker)
    {H : Subgroup G} (h : H ≤ B.centralizer x) {dg : Measure G} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg H) (hi : ∀ f : SchwartzBruhat X, Integrable (weightedOrbit B x h ω f) m.ν)
    (L : Distribution X) (hl : ∀ f, L f = orbital B x h m ω f) :
    L ∈ Distribution.supportedOn (orbit G x) ∧ x ∈ Distribution.support L := by
  have hconj (g : G) : B.conj g x = g⁻¹ • x := by rw [ha, inv_inv]
  have he (f : SchwartzBruhat X) (g : G) : weightedOrbit B x h ω f (Quotient.mk _ g) =
      (ω g : ℂ) * f (g⁻¹ • x) := by
    unfold weightedOrbit
    rw [dite_eq_left (h.trans hk), descend_mk, hconj]
  constructor
  · intro f hf
    have hz : weightedOrbit B x h ω f = 0 := by
      funext q
      obtain ⟨g,rfl⟩ := Quotient.exists_rep q
      rw [he, hf _ (mem_orbit _ _), mul_zero, Pi.zero_apply]
    rw [hl, orbital, hz]
    exact integral_zero _ _
  · by_contra hn
    obtain ⟨U,hU,hω⟩ := orbit_patch hw ho fun g hg => hk ((B.centralizer x).inv_mem_iff.mp
      (show B.conj g⁻¹ x = x by rwa [← ha]))
    obtain ⟨C,hc,hcl,hxC,hC⟩ := exists_compact_clopen
      (inter_mem hU ((Distribution.isClosed_support L).isOpen_compl.mem_nhds hn))
    let f := Hecke.TestFunction.characteristic hcl hc
    have hz : L f = 0 := by
      apply Distribution.mem_supportedOn_support L
      intro y hy
      rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_notMem
        (show y ∉ C from fun hyC => (hC hyC).2 hy)]
    let a := cosetOrbit B x h
    have ha' (g : G) : a (leftQuotientMap H g) = g⁻¹ • x := hconj g
    have hcont : Continuous a := by
      apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
      rw [show a ∘ leftQuotientMap H = fun g => g⁻¹ • x from funext ha']
      exact continuous_id.inv.smul continuous_const
    let S := a ⁻¹' C
    have hS : IsOpen S := hcl.isOpen.preimage hcont
    have hne : S.Nonempty := ⟨leftQuotientMap H 1, by
      change a (leftQuotientMap H 1) ∈ C
      simpa only [ha', inv_one, one_smul] using hxC⟩
    let : m.ν.IsOpenPosMeasure := m.compat.isOpenPosMeasure
    have hpos := hS.measure_pos m.ν hne
    have hval : weightedOrbit B x h ω f = S.indicator (fun _ => (1 : ℂ)) := by
      funext q
      obtain ⟨g,rfl⟩ := Quotient.exists_rep q
      rw [he, Hecke.TestFunction.characteristic_apply]
      by_cases hg : g⁻¹ • x ∈ C
      · have hg1 := hω g⁻¹ (hC hg).1
        rw [map_inv, inv_eq_one] at hg1
        have hgS : Quotient.mk _ g ∈ S := show B.conj g x ∈ C by rwa [hconj]
        rw [Set.indicator_of_mem hg, hg1, Units.val_one, one_mul, Set.indicator_of_mem hgS]
      · have hgS : Quotient.mk _ g ∉ S := show B.conj g x ∉ C by rwa [hconj]
        rw [Set.indicator_of_notMem hg, mul_zero, Set.indicator_of_notMem hgS]
    have hfin := hi f
    rw [hval, integrable_indicator_iff hS.measurableSet, integrableOn_const_iff] at hfin
    have hlt : m.ν S < ⊤ := hfin.resolve_left (by simp)
    have hr : 0 < m.ν.real S := ENNReal.toReal_pos hpos.ne' hlt.ne
    rw [hl, orbital, hval, integral_indicator hS.measurableSet, setIntegral_const] at hz
    exact smul_ne_zero hr.ne' one_ne_zero hz

end Support

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem orbital_pull (x : rationalPoints M.G) {H : Subgroup (rationalPoints M.G)}
    (h : H ≤ (rationalTwist M.α).centralizer x) (m : OrbitMeasure M.D.dg H)
    (g : rationalPoints M.G) (f f' : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ y, f' y = f ((rationalTwist M.α).conj g⁻¹ y)) :
    orbital (rationalTwist M.α) x h m M.D.ω f' =
      (M.D.ω g : ℂ) * orbital (rationalTwist M.α) x h m M.D.ω f := by
  let B := rationalTwist M.α
  let r := rightTranslate H g⁻¹
  let W := weightedOrbit B x h M.D.ω
  have hW : W f' = fun q => (M.D.ω g : ℂ) * W f (r q) := by
    unfold W weightedOrbit
    split
    · funext q
      obtain ⟨a,rfl⟩ := Quotient.exists_rep q
      change _ = _ * descend _ _ _ (Quotient.mk _ (a * g⁻¹))
      rw [descend_mk, descend_mk, hf, ← B.conj_mul, map_mul, map_inv]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    · funext q
      exact (mul_zero _).symm
  have hr : (∫ q, W f (r q) ∂m.ν) = ∫ q, W f q ∂m.ν :=
    MeasurePreserving.integral_comp' (f := r.toMeasurableEquiv)
      (m.compat.right_invariant g⁻¹) (W f)
  change (∫ q, W f' q ∂m.ν) = _ * (∫ q, W f q ∂m.ν)
  rw [hW, integral_const_mul, hr]

set_option maxHeartbeats 700000 in
/-- Density on a fixed test, using all relevant rational twisted orbits. -/
theorem twistedOrbitalDensity : TwistedOrbitalDensityStatement := by
  intro F _ _ _ _ _ M hu T ht f hf
  let _ : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  let B := rationalTwist M.α
  let act : MulAction (rationalPoints M.G) (rationalPoints M.G) :=
    { smul := fun g x => B.conj g⁻¹ x
      one_smul := fun x => by
        change B.conj (1 : rationalPoints M.G)⁻¹ x = x
        rw [inv_one]
        exact (B.centralizer x).one_mem
      mul_smul := fun g h x => by
        change B.conj (g * h)⁻¹ x = B.conj g⁻¹ (B.conj h⁻¹ x)
        rw [mul_inv_rev, B.conj_mul] }
  let _ : SMul (rationalPoints M.G) (rationalPoints M.G) := act.toSMul
  let hcAct : ContinuousSMul (rationalPoints M.G) (rationalPoints M.G) := by
    constructor
    have hc : Continuous (rationalPoints.mapEquiv M.α) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
    change Continuous fun z : rationalPoints M.G × rationalPoints M.G =>
      (z.1⁻¹)⁻¹ * z.2 * rationalPoints.mapEquiv M.α z.1⁻¹
    exact (continuous_fst.inv.inv.mul continuous_snd).mul (hc.comp continuous_fst.inv)
  have ho (x : rationalPoints M.G) : IsLocallyClosed (orbit (rationalPoints M.G) x) := by
    have he : orbit (rationalPoints M.G) x = Set.range (fun g => B.conj g x) := by
      ext y
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨g⁻¹,rfl⟩
      · rintro ⟨g,rfl⟩
        exact ⟨g⁻¹, by change B.conj (g⁻¹)⁻¹ x = _; rw [inv_inv]⟩
    rw [he]
    exact rationalClassLocallyClosed M.G M.D.reductive M.α x
  have hw := Twisted.smooth_source M
  let cov (S : Distribution (rationalPoints M.G)) := ∀ g : rationalPoints M.G,
    ∀ k : SchwartzBruhat (rationalPoints M.G),
      S (Hecke.TestFunction.pullback (Homeomorph.smul g) k) = (M.D.ω g : ℂ) * S k
  let R : Submodule ℂ (SchwartzBruhat (rationalPoints M.G)) :=
    { carrier := {k | ∀ S, cov S → S f = 0 → S k = 0}
      zero_mem' := fun S _ _ => map_zero S
      add_mem' := fun {k l} hk hl S hS hz => by rw [map_add, hk S hS hz, hl S hS hz, add_zero]
      smul_mem' := fun c k hk S hS hz => by rw [map_smul, hk S hS hz, smul_zero] }
  refine Distribution.orbitDensity (rationalPoints M.G) (rationalPoints M.G) ho M.D.ω hw R
    ?_ ?_ T ?_ f (fun _ _ hz => hz)
  · intro g k S hs _
    rw [map_sub, map_smul, hs g k, smul_eq_mul, sub_self]
  · intro x hpos
    have hk : B.centralizer x ≤ M.D.ω.ker := by
      intro g hg
      obtain ⟨q,hq,he⟩ := hpos g (show B.conj g⁻¹ x = x from (B.centralizer x).inv_mem hg)
      have hn := hu.1 g
      rw [he, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hq)] at hn
      have hq1 : q = 1 := by exact_mod_cast hn
      change M.D.ω g = 1
      apply Units.ext
      simp [he, hq1]
    obtain ⟨H,h,m,hi,hz⟩ := hf x hk
    let L : Distribution (rationalPoints M.G) :=
      integrateForms m.ν (weightedRestriction B x h M.D.ω) hi
    have hs := orbital_support B (fun _ _ => rfl) hw x (ho x) hk h m hi L (fun _ => rfl)
    have hcov : cov L := fun g k => orbital_pull (M := M) x h m g k
      (Hecke.TestFunction.pullback (Homeomorph.smul g) k) (fun _ => rfl)
    exact ⟨L, hs.1, hs.2, fun _ hmem => hmem L hcov hz⟩
  · intro g
    ext k
    have he : Homeomorph.smul (α := rationalPoints M.G) g =
        BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g := by
      apply Homeomorph.ext
      intro x
      change (g⁻¹)⁻¹ * x * rationalPoints.mapEquiv M.α g⁻¹ = _
      rw [inv_inv, map_inv]
      rfl
    rw [he]
    exact ht g k

/-- Regular orbital density follows from the singular orbital descent alone. -/
theorem twistedDensity_of_singular (sing : TwistedSingularOrbitalStatement) :
    TwistedDensityStatement := by
  intro F _ _ _ _ _ M hu T ht f hf
  apply twistedOrbitalDensity M hu T ht f
  intro x hk
  obtain ⟨H,h,m,hm⟩ := orbit_value sing hu x hk
  refine ⟨H,h,m,fun k => (hm k).1, (hm f).2 ?_⟩
  let k : M.tests.Test := f
  change k ∈ M.tests.kernel
  rw [Tests.kernel, Submodule.mem_iInf]
  exact fun p => (TraceCriterion.normalized_zero_iff (M := M) p f).mpr (hf p)

universe u

/-- The forward kernel implication for tempered traces with the neutral normalization. -/
theorem trace_eq_zero_of_singular (sing : TwistedSingularOrbitalStatement)
    [CharZero F] (M : SourceSpace F) (hu : AdmissibleCharacter M)
    (f : SchwartzBruhat (rationalPoints M.G)) (hf : ∀ p : Regular M.α, M.D.normalized M.d p f = 0)
    (τ : TemperedOmega.{u} M) : τ.trace f = 0 :=
  trace_eq_zero_of_fullIntegral_eq_zero (twistedDensity_of_singular sing) M hu f
    (fun p => (TraceCriterion.normalized_zero_iff (M := M) p f).mp (hf p)) τ

end Langlands.Stabilization.Local.WeightedPadic

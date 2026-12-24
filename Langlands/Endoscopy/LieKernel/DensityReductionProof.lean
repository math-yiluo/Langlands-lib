import Langlands.Endoscopy.LieKernel.DensityReduction
import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.Endoscopy.LieTrace.ColumnSpan
import Langlands.HarmonicAnalysis.Distribution.WeightedDensity
import Langlands.HarmonicAnalysis.Bicharacter.FourierRestriction

/-! # Joint Fourier densities from the densities of single orbits: the proof -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.DensityReduction

open MeasureTheory Filter Function
open Langlands.HarmonicAnalysis
open scoped _root_.Topology

section Abstract

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A function whose products with all Schwartz–Bruhat tests are integrable is locally
integrable: test with the characteristic function of a compact clopen neighbourhood. -/
theorem locallyIntegrable_of_integrable_mul {μ : Measure X} {θ : X → ℂ}
    (h : ∀ f : SchwartzBruhat X, Integrable (fun z => f.val z * θ z) μ) :
    LocallyIntegrable θ μ := by
  intro x
  obtain ⟨K, hKc, hK, hxK, -⟩ := exists_compact_clopen (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  refine ⟨K, hK.isOpen.mem_nhds hxK, ?_⟩
  rw [← integrable_indicator_iff hK.isOpen.measurableSet]
  refine (h (Hecke.TestFunction.characteristic hK hKc)).congr (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · simp [Hecke.TestFunction.characteristic_apply, hz]
  · simp [Hecke.TestFunction.characteristic_apply, hz]

omit [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
/-- Two functions that agree almost everywhere on an open set and are locally constant at
a point of it agree at that point, for a measure positive on open sets. -/
theorem eq_of_ae_eq_of_eventually {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X}
    (hU : IsOpen U) {θ ρ : X → ℂ} (h : θ =ᵐ[μ.restrict U] ρ) {w : X} (hw : w ∈ U)
    (hθ : ∀ᶠ v in 𝓝 w, θ v = θ w) (hρ : ∀ᶠ v in 𝓝 w, ρ v = ρ w) : θ w = ρ w := by
  by_contra hne
  have hU' : ∀ᵐ v ∂μ, v ∈ U → θ v = ρ v := (ae_restrict_iff' hU.measurableSet).mp h
  have hS : {v | v ∈ U ∧ θ v = θ w ∧ ρ v = ρ w} ∈ 𝓝 w :=
    (hU.eventually_mem hw).and (hθ.and hρ)
  have hpos := Measure.measure_pos_of_mem_nhds μ hS
  have hzero : μ {v | v ∈ U ∧ θ v = θ w ∧ ρ v = ρ w} = 0 := by
    apply measure_mono_null _ (ae_iff.mp hU')
    intro v hv
    simp only [Set.mem_ofPred_eq, not_imp]
    exact ⟨hv.1, fun h' => hne (by rw [← hv.2.1, h', hv.2.2])⟩
  exact hpos.ne' hzero

variable [SecondCountableTopology X]

/-- Uniqueness of densities that vanish off `R` and are locally constant at the points
of `R`: equal integrals against all tests supported in an open set `U` force pointwise
equality on `U`. -/
theorem eqOn_of_integral_eq {μ : Measure X} [μ.IsOpenPosMeasure] {U R : Set X}
    (hU : IsOpen U) {θ ρ : X → ℂ} (hθi : LocallyIntegrable θ μ) (hρi : LocallyIntegrable ρ μ)
    (hθ0 : ∀ v, v ∉ R → θ v = 0) (hρ0 : ∀ v, v ∉ R → ρ v = 0)
    (hθc : ∀ v ∈ R, ∀ᶠ y in 𝓝 v, θ y = θ v) (hρc : ∀ v ∈ R, ∀ᶠ y in 𝓝 v, ρ y = ρ v)
    (h : ∀ f : SchwartzBruhat X, support (f : X → ℂ) ⊆ U →
      (∫ x, f.val x * θ x ∂μ) = ∫ x, f.val x * ρ x ∂μ) :
    ∀ w ∈ U, θ w = ρ w := by
  intro w hw
  by_cases hR : w ∈ R
  · have hae := Distribution.ae_eq_of_density_eq_on_open hU hθi hρi (fun f hf => by
      simpa only [mul_comm] using h f hf)
    exact eq_of_ae_eq_of_eventually hU hae hw (hθc w hR) (hρc w hR)
  · rw [hθ0 w hR, hρ0 w hR]

end Abstract

section Linear

variable {S : Type*} [AddCommGroup S] [Module ℂ S] {ι : Type*}

/-- Evaluation of a finite-dimensional space of linear forms at the points of the
underlying space is onto its dual. -/
theorem evaluation_surjective (W : Submodule ℂ (Module.Dual ℂ S)) [FiniteDimensional ℂ W] :
    Function.Surjective (W.subtype.dualMap ∘ₗ Module.Dual.eval ℂ S) := by
  rw [← LinearMap.range_eq_top]
  set R := LinearMap.range (W.subtype.dualMap ∘ₗ Module.Dual.eval ℂ S)
  have hR : R.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    have hval : (w : Module.Dual ℂ S) = 0 := by
      ext s
      exact hw _ ⟨s, rfl⟩
    rw [Submodule.mem_bot]
    exact Subtype.ext hval
  have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := R)
  rw [hR, Submodule.dualAnnihilator_bot] at this
  exact this.symm

/-- A family of linear forms spanning a finite-dimensional space is expanded in finitely
many of its members, with coefficients given by values at finitely many points. -/
theorem exists_generator_expansion (l : ι → Module.Dual ℂ S)
    (hl : FiniteDimensional ℂ (Submodule.span ℂ (Set.range l))) :
    ∃ (n : ℕ) (y : Fin n → ι) (f : Fin n → S),
      ∀ i s, l i s = ∑ k, l i (f k) * l (y k) s := by
  classical
  have := hl
  set W := Submodule.span ℂ (Set.range l)
  let lW : ι → W := fun i => ⟨l i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan : Submodule.span ℂ (Set.range lW) = ⊤ := by
    have h := Submodule.span_span_coe_preimage (R := ℂ) (s := Set.range l)
    convert h using 2
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  obtain ⟨t, ht, htspan, htli⟩ := exists_linearIndependent ℂ (Set.range lW)
  have htfin : t.Finite := htli.setFinite
  obtain ⟨n, ⟨e⟩⟩ := htfin.exists_equiv_fin
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → W)) := by
    rw [Subtype.range_coe, htspan, hspan]
  let b : Module.Basis t ℂ W := Module.Basis.mk htli htop
  let b' : Module.Basis (Fin n) ℂ W := b.reindex e
  have hgen : ∀ k, ∃ i, lW i = b' k := by
    intro k
    have hk : (b' k : W) ∈ t := by
      simp only [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact (e.symm k).property
    exact ht hk
  choose y hy using hgen
  have hsurj := evaluation_surjective (S := S) W
  have hpt : ∀ k, ∃ s : S, (W.subtype.dualMap ∘ₗ Module.Dual.eval ℂ S) s = b'.coord k :=
    fun k => hsurj _
  choose f hf using hpt
  refine ⟨n, y, f, fun i s => ?_⟩
  have hrepr := b'.sum_repr (lW i)
  have hcoord : ∀ k, b'.repr (lW i) k = l i (f k) := by
    intro k
    have := congrArg (fun φ : Module.Dual ℂ W => φ (lW i)) (hf k)
    simpa [lW] using this.symm
  have h1 : l i s = ((lW i : W) : Module.Dual ℂ S) s := rfl
  rw [h1, ← hrepr]
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hcoord]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hy k]

end Linear

section Kernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

/-- The normalized orbital integral vanishes at non-regular points. -/
theorem J_of_not_regular (P : Kernel G ψ) {x : Space G} (hx : ¬ Regular G x)
    (f : SchwartzBruhat (Space G)) : P.J x f = 0 := by
  simp [Kernel.J, hx]

/-- When the orbital integrals converge, the normalized orbital integral at a point is a
linear form on tests. -/
theorem exists_dual_J (P : Kernel G ψ) (hconv : P.Converges) (x : Space G) :
    ∃ D : Module.Dual ℂ (SchwartzBruhat (Space G)), ∀ f, D f = P.J x f := by
  by_cases hx : Regular G x
  · have hadd : ∀ (f g : SchwartzBruhat (Space G)) q,
        ActionOrbital.orbitFunction (rationalPoints G) x (f + g).val q =
          ActionOrbital.orbitFunction (rationalPoints G) x f.val q +
            ActionOrbital.orbitFunction (rationalPoints G) x g.val q := by
      intro f g q
      induction q using Quotient.inductionOn with
      | h y => rfl
    have hsmul : ∀ (a : ℂ) (f : SchwartzBruhat (Space G)) q,
        ActionOrbital.orbitFunction (rationalPoints G) x (a • f).val q =
          a * ActionOrbital.orbitFunction (rationalPoints G) x f.val q := by
      intro a f q
      induction q using Quotient.inductionOn with
      | h y => rfl
    have hJ : ∀ f : SchwartzBruhat (Space G), P.J x f = (lieDiscriminantFactor F x : ℂ) *
        ∫ q, ActionOrbital.orbitFunction (rationalPoints G) x f.val q ∂(P.measures x hx).ν := by
      intro f
      simp only [Kernel.J, hx, ↓reduceDIte]
      rfl
    refine ⟨{ toFun := P.J x, map_add' := fun f g => ?_, map_smul' := fun a f => ?_ },
      fun _ => rfl⟩
    · rw [hJ, hJ, hJ]
      simp_rw [hadd]
      rw [integral_add (hconv x hx f) (hconv x hx g), mul_add]
    · rw [hJ, hJ]
      simp_rw [hsmul]
      rw [integral_const_mul, RingHom.id_apply, smul_eq_mul]
      ring
  · exact ⟨0, fun f => (J_of_not_regular P hx f).symm⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- A choice of one point in each rational orbit. -/
theorem exists_orbit_rep : ∃ rep : Space G → Space G,
    (∀ x, ∃ g : rationalPoints G, g • x = rep x) ∧
      ∀ (g : rationalPoints G) x, rep (g • x) = rep x := by
  refine ⟨fun x => (Quotient.mk (MulAction.orbitRel (rationalPoints G) (Space G)) x).out,
    fun x => ?_, fun g x => ?_⟩
  · exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.mk_out x))
  · exact congrArg Quotient.out
      (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g)))

/-- **Howe expansion of densities.** Let `d x` be densities of the Fourier transforms of
the orbital integrals at all points, vanishing off the regular locus and locally constant on
it. On a compact set of first variables whose orbital integrals satisfy Howe finiteness, and
on a compact open subgroup of second variables, `d` is a finite sum of products of orbital
integrals in the first variable and densities at fixed points in the second. -/
theorem exists_expansion [IsTopologicalAddGroup (Space G)] [T2Space (Space G)]
    [LocallyCompactSpace (Space G)] [TotallyDisconnectedSpace (Space G)]
    [SecondCountableTopology (Space G)]
    (P : Kernel G ψ) (hconv : P.Converges)
    (he : IsSelfDualBicharacter (pairingCharacter ψ P.pairing.form)) [P.dx.IsAddHaarMeasure]
    {K : Set (Space G)}
    (hK : ∀ D : K → Module.Dual ℂ (SchwartzBruhat (Space G)),
      (∀ x f, D x f = P.J x.val f) → LieTrace.HoweFinite D)
    (d : Space G → Space G → ℂ) (hd0 : ∀ x z, ¬ Regular G z → d x z = 0)
    (hdc : ∀ x z, Regular G z → ∀ᶠ w in 𝓝 z, d x w = d x z)
    (hdint : ∀ x (f : SchwartzBruhat (Space G)),
      Integrable (fun z => f.val z * d x z) P.dx ∧ P.J x (P.hat f) = ∫ z, f.val z * d x z ∂P.dx)
    (r : AddSubgroup (Space G)) (hro : IsOpen (r : Set (Space G)))
    (hrc : IsCompact (r : Set (Space G))) :
    ∃ (n : ℕ) (y : Fin n → Space G) (f : Fin n → SchwartzBruhat (Space G)),
      ∀ x ∈ K, ∀ z ∈ r, d x z = ∑ k, P.J x (f k) * d (y k) z := by
  classical
  choose D hD using exists_dual_J P hconv
  have hLo : IsOpen (he.annihilator (r : Set (Space G)) : Set (Space G)) :=
    he.isOpen_annihilator hrc
  obtain ⟨n, y, f, hexp⟩ := exists_generator_expansion
    (S := latticeInvariantTests (he.annihilator (r : Set (Space G))))
    (fun c : K => (D c.val).comp (latticeInvariantTests (he.annihilator (r : Set (Space G)))).subtype)
    (hK (fun c => D c.val) (fun c f => hD c.val f) _ hLo)
  refine ⟨n, fun k => (y k).val, fun k => (f k).val, fun x hx z hz => ?_⟩
  have hJexp : ∀ s ∈ latticeInvariantTests (he.annihilator (r : Set (Space G))),
      P.J x s = ∑ k, P.J x (f k).val * P.J (y k).val s := by
    intro s hs
    simpa [hD] using hexp ⟨x, hx⟩ ⟨s, hs⟩
  have hhat : ∀ φ : SchwartzBruhat (Space G), support (φ : Space G → ℂ) ⊆ r →
      P.hat φ ∈ latticeInvariantTests (he.annihilator (r : Set (Space G))) :=
    fun φ hφ t ht w => bicharacterFourierSB_annihilatorInvariant P.dx he r φ hφ t ht w
  have hmul : ∀ φ : SchwartzBruhat (Space G),
      (fun w => φ.val w * ∑ k, P.J x (f k).val * d (y k).val w) =
        fun w => ∑ k, P.J x (f k).val * (φ.val w * d (y k).val w) := by
    intro φ
    funext w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ φ : SchwartzBruhat (Space G),
      Integrable (fun w => φ.val w * ∑ k, P.J x (f k).val * d (y k).val w) P.dx := by
    intro φ
    rw [hmul]
    exact integrable_finsetSum _ fun k _ => (hdint _ φ).1.const_mul _
  refine eqOn_of_integral_eq (R := {w | Regular G w}) (θ := d x)
    (ρ := fun w => ∑ k, P.J x (f k).val * d (y k).val w) hro
    (locallyIntegrable_of_integrable_mul fun φ => (hdint x φ).1)
    (locallyIntegrable_of_integrable_mul hint)
    (fun v hv => hd0 x v hv) (fun v hv => ?_) (fun v hv => hdc x v hv) (fun v hv => ?_)
    (fun φ hφ => ?_) z hz
  · exact Finset.sum_eq_zero fun k _ => by rw [hd0 _ v hv, mul_zero]
  · have hall : ∀ᶠ w in 𝓝 v, ∀ k, d (y k).val w = d (y k).val v :=
      Filter.eventually_all.mpr fun k => hdc _ v hv
    filter_upwards [hall] with w hw
    exact Finset.sum_congr rfl fun k _ => by rw [hw k]
  · rw [← (hdint x φ).2, hJexp _ (hhat φ hφ), hmul, integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, (hdint (y k).val φ).2]
    · exact fun k _ => (hdint _ φ).1.const_mul _

/-- **Reduction to single orbits.** The densities of the Fourier transforms of single regular
orbital integrals, together with the convergence, invariance, local constancy and
boundedness of orbital integrals and Howe finiteness, give a joint density with all the
properties of `DensityStatement`. -/
theorem densityReduction : DensityReductionStatement.{u} := by
  intro hO hH hJ F _ _ _ _ _ G _ _ hG ψ P hc
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have : NonarchimedeanAddGroup (Space G) :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallySeparatedSpace (Space G) := NonarchimedeanAddGroup.instTotallySeparated
  have : TotallyDisconnectedSpace (Space G) :=
    TotallySeparatedSpace.totallyDisconnectedSpace (Space G)
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have : P.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure he
  obtain ⟨hconv, hJf⟩ := hJ G hG ψ P hc
  have hHowe : ∀ K : Set (Space G), IsCompact K →
      ∀ D : K → Module.Dual ℂ (SchwartzBruhat (Space G)),
        (∀ x f, D x f = P.J x.val f) → LieTrace.HoweFinite D :=
    fun K hK D hD => hH G P hG hconv K ⟨K, hK, fun w hw => ⟨1, by rwa [one_smul]⟩⟩ D hD
  choose! θ hθ0 hθlc hθinv hθint hθbd using hO G hG ψ P hc
  obtain ⟨rep, hrep, hrepinv⟩ := exists_orbit_rep (G := G)
  obtain ⟨S, hS⟩ : ∃ S : Set (Space G), ∀ x, x ∈ S ↔ ∀ g : rationalPoints G, Regular G (g • x) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hS_reg : ∀ x ∈ S, Regular G x := fun x hx => by simpa using (hS x).mp hx 1
  have hS_rep : ∀ x ∈ S, Regular G (rep x) := fun x hx => by
    obtain ⟨g, hg⟩ := hrep x
    rw [← hg]
    exact (hS x).mp hx g
  have hS_smul : ∀ (g : rationalPoints G) x, g • x ∈ S ↔ x ∈ S := by
    intro g x
    rw [hS, hS]
    constructor
    · intro h k
      have := h (k * g⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at this
    · intro h k
      rw [smul_smul]
      exact h (k * g)
  have hJS : ∀ x f, x ∉ S → P.J x f = 0 := by
    intro x f hx
    rw [hS] at hx
    obtain ⟨g, hg⟩ := not_forall.mp hx
    rw [← (hJf f).1 g x]
    exact J_of_not_regular P hg f
  have hJrep : ∀ x f, P.J (rep x) f = P.J x f := by
    intro x f
    obtain ⟨g, hg⟩ := hrep x
    rw [← hg]
    exact (hJf f).1 g x
  obtain ⟨d, hdS, hdnS⟩ : ∃ d : Space G → Space G → ℂ,
      (∀ x ∈ S, ∀ z, d x z = θ (rep x) z) ∧ (∀ x ∉ S, ∀ z, d x z = 0) := by
    classical
    exact ⟨fun x z => if x ∈ S then θ (rep x) z else 0, fun x hx z => by simp [hx],
      fun x hx z => by simp [hx]⟩
  have hd0 : ∀ x z, ¬ Regular G z → d x z = 0 := by
    intro x z hz
    by_cases hx : x ∈ S
    · rw [hdS x hx]
      exact hθ0 _ (hS_rep x hx) z hz
    · exact hdnS x hx z
  have hdc : ∀ x z, Regular G z → ∀ᶠ w in 𝓝 z, d x w = d x z := by
    intro x z hz
    by_cases hx : x ∈ S
    · filter_upwards [hθlc _ (hS_rep x hx) z hz] with w hw
      rw [hdS x hx, hdS x hx, hw]
    · exact Eventually.of_forall fun w => by rw [hdnS x hx, hdnS x hx]
  have hdint : ∀ x (f : SchwartzBruhat (Space G)), Integrable (fun z => f.val z * d x z) P.dx ∧
      P.J x (P.hat f) = ∫ z, f.val z * d x z ∂P.dx := by
    intro x f
    by_cases hx : x ∈ S
    · simp only [hdS x hx]
      rw [← hJrep x]
      exact hθint _ (hS_rep x hx) f
    · simp [hdnS x hx, fun f => hJS x f hx]
  refine ⟨d, ?_, ?_, ?_, fun x _ f => hdint x f, ?_⟩
  · rintro x z (hx | hz)
    · exact hdnS x (fun h => hx (hS_reg x h)) z
    · exact hd0 x z hz
  · intro x z hx hz
    obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨r, hrc, hro, hzr⟩ :=
      CompactOpenExhaustion.exists_superset ({z} : Set (Space G)) isCompact_singleton
    obtain ⟨n, y, f, hexp⟩ := exists_expansion P hconv he (hHowe K hKc) d hd0 hdc hdint r hro hrc
    have hzr' : z ∈ (r : Set (Space G)) := hzr (Set.mem_singleton z)
    have h1 : ∀ᶠ w in 𝓝 x, w ∈ K ∧ ∀ k, P.J w (f k) = P.J x (f k) :=
      Filter.Eventually.and hKx (Filter.eventually_all.mpr fun k => (hJf (f k)).2.1 x hx)
    have h2 : ∀ᶠ w in 𝓝 z, w ∈ (r : Set (Space G)) ∧ ∀ k, d (y k) w = d (y k) z :=
      Filter.Eventually.and (hro.mem_nhds hzr') (Filter.eventually_all.mpr fun k => hdc (y k) z hz)
    filter_upwards [h1.prod_nhds h2] with p hp
    rw [hexp p.1 hp.1.1 p.2 hp.2.1, hexp x (mem_of_mem_nhds hKx) z hzr']
    exact Finset.sum_congr rfl fun k _ => by rw [hp.1.2 k, hp.2.2 k]
  · intro g h x z
    by_cases hx : x ∈ S
    · rw [hdS _ ((hS_smul g x).mpr hx), hdS x hx, hrepinv]
      exact hθinv _ (hS_rep x hx) h z
    · rw [hdnS _ (fun h' => hx ((hS_smul g x).mp h')), hdnS x hx]
  · intro K L hK hL
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Space G → ℝ, ∀ w, ℓ w = max 1 (-Real.log
        (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F w))) := ⟨_, fun _ => rfl⟩
    simp only [← hℓ]
    have hℓ1 : ∀ w, 1 ≤ ℓ w := fun w => by
      rw [hℓ]
      exact le_max_left _ _
    obtain ⟨r, hrc, hro, hLr⟩ := CompactOpenExhaustion.exists_superset L hL
    obtain ⟨n, y, f, hexp⟩ := exists_expansion P hconv he (hHowe K hK) d hd0 hdc hdint r hro hrc
    have hyb : ∀ k, ∃ (c : ℝ) (m : ℕ), 0 < c ∧ ∀ z ∈ L, Regular G z →
        lieDiscriminantFactor F z * ‖d (y k) z‖ ≤ c * ℓ z ^ m := by
      intro k
      by_cases hk : y k ∈ S
      · obtain ⟨c, m, hc, hb⟩ := hθbd _ (hS_rep _ hk) L hL
        exact ⟨c, m, hc, fun z hz hzr => by rw [hdS _ hk, hℓ]; exact hb z hz hzr⟩
      · exact ⟨1, 0, one_pos, fun z _ _ => by
          rw [hdnS _ hk, norm_zero, mul_zero, pow_zero, mul_one]
          exact zero_le_one⟩
    choose c m hc hcb using hyb
    choose a ha hab using fun k => (hJf (f k)).2.2.2
    have hD0 : ∀ w : Space G, 0 ≤ lieDiscriminantFactor F w := fun w => Real.sqrt_nonneg _
    have hs : 0 ≤ ∑ k, a k * c k := Finset.sum_nonneg fun k _ => (mul_pos (ha k) (hc k)).le
    refine ⟨1 + ∑ k, a k * c k, ∑ k, m k, by linarith, fun x hx z hz hxr hzr => ?_⟩
    rw [hexp x hx z (hLr hz)]
    have hX : 1 ≤ ℓ x ^ (∑ k, m k) := one_le_pow₀ (hℓ1 x)
    have hT : 0 ≤ ℓ z ^ (∑ k, m k) := pow_nonneg (zero_le_one.trans (hℓ1 z)) _
    calc lieDiscriminantFactor F z * ‖∑ k, P.J x (f k) * d (y k) z‖
        ≤ lieDiscriminantFactor F z * ∑ k, ‖P.J x (f k)‖ * ‖d (y k) z‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun k _ => norm_mul _ _)) (hD0 z)
      _ = ∑ k, ‖P.J x (f k)‖ * (lieDiscriminantFactor F z * ‖d (y k) z‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, a k * (c k * ℓ z ^ (∑ j, m j)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul (hab k x hxr)
            ((hcb k z hz hzr).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (hℓ1 z) (Finset.single_le_sum (f := m)
                (fun j _ => Nat.zero_le _) (Finset.mem_univ k))) (hc k).le))
            (mul_nonneg (hD0 z) (norm_nonneg _)) (ha k).le
      _ = (∑ k, a k * c k) * ℓ z ^ (∑ j, m j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 + ∑ k, a k * c k) * 1 * ℓ z ^ (∑ j, m j) := by nlinarith
      _ ≤ (1 + ∑ k, a k * c k) * ℓ x ^ (∑ j, m j) * ℓ z ^ (∑ j, m j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith)) hT

end Kernel

end Langlands.Endoscopy.LieKernel.DensityReduction

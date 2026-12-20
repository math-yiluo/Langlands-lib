import Langlands.Endoscopy.Weighted.OrbitValues
import Langlands.Endoscopy.Weighted.TwistedSpanningProof
import Langlands.HarmonicAnalysis.Distribution.FiniteOrbitVanishingProof
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Coverage by normalized orbital integrals -/

noncomputable section
open Filter Topology MeasureTheory MulAction Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted

universe u v s t l e

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

namespace OrbitalGerm

/-- The dense orbit is the relatively open stratum of its closure. -/
theorem OrbitalSpace.orbit_isLocallyClosed [T2Space Y] (P : OrbitalSpace A p) (x : P.X) :
    IsLocallyClosed (orbit P.G x) := by
  have hsub : closure (orbit P.G x) ⊆ P.π ⁻¹' {P.π x} := by
    apply closure_minimal _ (isClosed_singleton.preimage P.cont)
    rintro _ ⟨g, rfl⟩
    exact P.invariant g x
  have hinv (g : P.G) (y : P.X) (hy : y ∈ closure (orbit P.G x)) :
      g • y ∈ closure (orbit P.G x) :=
    smul_closure_orbit_subset g x ⟨y, hy, rfl⟩
  obtain ⟨y, hy, V, hV, hVo⟩ :=
    Distribution.FiniteOrbitVanishingProof.exists_relOpen_orbit_of_finite_image
      isClosed_closure hinv ((P.finite _).subset (Set.image_mono hsub))
      ⟨x, subset_closure (mem_orbit_self x)⟩
  have hyV : y ∈ V := (show y ∈ V ∩ closure (orbit P.G x) by
    rw [hVo]; exact mem_orbit_self y).1
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp hy V hV hyV
  have hzy : z ∈ orbit P.G y := hVo ▸ ⟨hzV, subset_closure hz⟩
  exact ⟨V, closure (orbit P.G x), hV, isClosed_closure,
    (orbit_eq_iff.mpr hz).symm.trans ((orbit_eq_iff.mpr hzy).trans hVo.symm)⟩

/-- The open kernel maps onto a relative neighborhood in the orbit. -/
theorem orbitNeighborhood : OrbitNeighborhoodStatement.{u,v,s} := by
  intro A Y _ _ p P x hx
  let : LocallyCompactSpace (orbit P.G x) := (P.orbit_isLocallyClosed x).locallyCompactSpace
  let : ContinuousSMul P.G (orbit P.G x) :=
    IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let x' : orbit P.G x := ⟨x, mem_orbit_self x⟩
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp
    (isOpenMap_smul_of_sigmaCompact (G := P.G) x' _ (P.smooth.isOpen_fiber 1))
  have hxU : x' ∈ Subtype.val ⁻¹' U := by
    rw [heq]
    exact ⟨1, map_one _, one_smul _ _⟩
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  intro g hg
  have hmem : g • x' ∈ Subtype.val ⁻¹' U := hg
  rw [heq] at hmem
  obtain ⟨k, hk, hkg⟩ := hmem
  have he : k • x = g • x := congrArg Subtype.val hkg
  have h := hx (k⁻¹ * g) (by rw [mul_smul, ← he, inv_smul_smul])
  simpa only [map_mul, map_inv, show P.ω k = 1 from hk, inv_one, one_mul] using h

namespace OrbitMeasure

variable {P : OrbitalSpace A p} {x : P.X} (L : OrbitMeasure P x)

/-- A convergent formula killing the test kernel descends uniquely. -/
theorem existsUnique_represents (hL : L.Descends) : ∃! τ, L.Represents τ := by
  let T : SchwartzBruhat P.X →ₗ[ℂ] ℂ :=
    { toFun := L.value
      map_add' := by
        intro f g
        have h : L.integrand (f + g) = fun q => L.integrand f q + L.integrand g q := by
          funext q
          simp [integrand, add_mul]
        unfold value
        rw [h, integral_add (hL f).1 (hL g).1, mul_add]
      map_smul' := by
        intro c f
        have h : L.integrand (c • f) = fun q => c * L.integrand f q := by
          funext q
          simp [integrand, mul_assoc]
        unfold value
        rw [h, integral_const_mul]
        exact mul_left_comm _ _ _ }
  have hker : LinearMap.ker P.test ≤ LinearMap.ker T := fun f hf => (hL f).2 hf
  let τ : Dist A := LinearMap.liftOfSurjective P.onto ⟨T, hker⟩
  have hτ : L.Represents τ := fun _ => LinearMap.equivOfSurjective_apply P.onto hker
  refine ⟨τ, hτ, fun σ hσ => LinearMap.ext fun a => ?_⟩
  obtain ⟨f, rfl⟩ := P.onto a
  exact (hσ f).trans (hτ f).symm

/-- On compact open tests near the base point the character disappears.
The remaining mass is positive by openness and finite by convergence. -/
private theorem value_characteristic_ne_zero (hL : L.Descends) {C : Set P.X}
    (hc : IsCompact C) (ho : IsClopen C) (hx : x ∈ C)
    (hω : ∀ g : P.G, g • x ∈ C → P.ω g = 1) :
    L.value (Hecke.TestFunction.characteristic ho hc) ≠ 0 := by
  let a : LeftQuotient L.Z → P.X := fun q => (L.e q.out)⁻¹ • x
  have ha (m : L.M) : a (leftQuotientMap L.Z m) = (L.e m)⁻¹ • x := by
    have hz : m * (leftQuotientMap L.Z m).out⁻¹ ∈ L.Z :=
      QuotientGroup.rightRel_apply.mp (Quotient.mk_out m)
    have h := L.fixes ⟨_, hz⟩
    change L.e (m * (leftQuotientMap L.Z m).out⁻¹) • x = x at h
    rw [map_mul, map_inv, mul_smul] at h
    exact (eq_inv_smul_iff.mpr h)
  have hcont : Continuous a := by
    apply (leftQuotient_isOpenQuotientMap L.Z).isQuotientMap.continuous_iff.mpr
    rw [show a ∘ leftQuotientMap L.Z = fun m => (L.e m)⁻¹ • x from funext ha]
    exact L.cont.inv.smul continuous_const
  let S := a ⁻¹' C
  have hS : IsOpen S := ho.isOpen.preimage hcont
  have hne : S.Nonempty := ⟨leftQuotientMap L.Z 1, by
    change a (leftQuotientMap L.Z 1) ∈ C
    simpa only [ha, map_one, inv_one, one_smul] using hx⟩
  let : L.ν.IsOpenPosMeasure := L.positive
  have hpos := hS.measure_pos L.ν hne
  have heq : L.integrand (Hecke.TestFunction.characteristic ho hc) =
      S.indicator (fun _ => (1 : ℂ)) := by
    funext q
    rw [integrand, Hecke.TestFunction.characteristic_apply]
    by_cases hq : a q ∈ C
    · have h := hω (L.e q.out)⁻¹ hq
      rw [map_inv, inv_eq_one] at h
      rw [Set.indicator_of_mem hq, h, Units.val_one, mul_one, Set.indicator_of_mem
        (show q ∈ S from hq)]
    · rw [Set.indicator_of_notMem hq, zero_mul, Set.indicator_of_notMem
        (show q ∉ S from hq)]
  have hi := (hL (Hecke.TestFunction.characteristic ho hc)).1
  rw [heq, integrable_indicator_iff hS.measurableSet, integrableOn_const_iff] at hi
  have hfin : L.ν S < ⊤ := hi.resolve_left (by simp)
  have hr : 0 < L.ν.real S := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [value, heq, integral_indicator hS.measurableSet, setIntegral_const]
  exact mul_ne_zero L.nonzero (smul_ne_zero hr.ne' one_ne_zero)

/-- Support after precomposition with the surjective test map. -/
theorem support_represents [T2Space Y] (hx : ∀ g : P.G, g • x = x → P.ω g = 1)
    (hL : L.Descends) {τ : Dist A} (hτ : L.Represents τ) :
    τ.comp P.test ∈ Distribution.supportedOn (closure (orbit P.G x)) ∧
    x ∈ Distribution.support (τ.comp P.test) := by
  constructor
  · intro f hf
    rw [LinearMap.comp_apply, hτ f, value]
    have heq : L.integrand f = fun _ => 0 := by
      funext q
      rw [integrand, hf _ (subset_closure (mem_orbit _ _)), zero_mul]
    rw [heq, integral_zero, mul_zero]
  · by_contra h
    obtain ⟨U, hU, hω⟩ := orbitNeighborhood A Y p P x hx
    obtain ⟨C, hc, ho, hxC, hC⟩ := exists_compact_clopen
      (inter_mem hU ((Distribution.isClosed_support (τ.comp P.test)).isOpen_compl.mem_nhds h))
    apply L.value_characteristic_ne_zero hL hc ho hxC (fun g hg => hω g (hC hg).1)
    rw [← hτ]
    apply Distribution.mem_supportedOn_support (τ.comp P.test)
    intro y hy
    rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_notMem
      (show y ∉ C from fun hyC => (hC hyC).2 hy)]

end OrbitMeasure

theorem orbitValue : OrbitValueStatement.{u,v,s} := by
  intro A Y _ _ p P x L hx hL
  exact ⟨L.existsUnique_represents hL, fun _ => L.support_represents hx hL⟩

/-- Under unitarity the positive rational obstruction means triviality. -/
theorem valueCoverage : ValueCoverageStatement.{u,v,s} := by
  intro A Y _ _ p P unitary c U hv x hxc hpos
  have hx (g : P.G) (hg : g • x = x) : P.ω g = 1 := by
    obtain ⟨q, hq, heq⟩ := hpos g hg
    have hn := unitary g
    rw [heq, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hq)] at hn
    have hq1 : q = 1 := by exact_mod_cast hn
    apply Units.ext
    simp [heq, hq1]
  obtain ⟨L, hL, hU⟩ := hv x hxc hx
  obtain ⟨hex, hs⟩ := orbitValue A Y p P x L hx hL
  obtain ⟨τ, hτ, -⟩ := hex
  exact ⟨τ, hU τ hτ, hs τ hτ⟩

end OrbitalGerm

namespace Unramified
open OrbitalGerm

/-- Use the Levi group itself in the orbit measure, so the quotient and
its measure in the two presentations of the integral are identical. -/
theorem LeviSlices.hasValues_of_pointFormulas {R : Ordinary A} {P : OrbitalSpace A p}
    (D : LeviSlices.{u,v,s,e} R P) (F : Type t) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (Δ : Y → F) (c : Y)
    (hD : D.PointFormulas.{u,v,s,t,l,e} F Δ c) :
    P.HasValues c {τ | D.Orbital.{u,v,s,e,t,l} F Δ c τ} := by
  obtain ⟨hinj, hcont, hpts⟩ := hD
  intro x hxc hx
  obtain ⟨H, hZ, hω, L, iL, mL, dL, N, iN, mN, dN, α, β, hdet, hα, hlevi, hamb⟩ :=
    hpts x hxc hx
  have hfix (z : H.Z.subgroupOf D.M) : D.groupEquiv.symm z.val • x = x := by
    apply hinj
    rw [D.conjugation, MulEquiv.apply_symm_apply]
    exact (R.space.centralizer (D.incl x)).inv_mem (hZ z.property)
  let B : OrbitMeasure P x :=
    { M := D.M
      e := D.groupEquiv.symm
      cont := hcont
      Z := H.Z.subgroupOf D.M
      fixes := hfix
      ν := H.νM
      positive := H.levi.isOpenPosMeasure
      scale := twistedDiscriminantFactor F α
      nonzero := Complex.ofReal_ne_zero.mpr hα }
  have heq (f : SchwartzBruhat P.X) : B.integrand f = D.leviOrbit H x f := by
    funext q
    change f ((D.groupEquiv.symm q.out)⁻¹ • x) * (P.ω (D.groupEquiv.symm q.out) : ℂ) = _
    rw [← D.restrict, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨B, ?_, ?_⟩
  · intro f
    rw [OrbitMeasure.value, heq]
    exact ⟨(hlevi f).1, fun hf => by rw [show B.ν = H.νM from rfl, (hlevi f).2 hf, mul_zero]⟩
  · intro τ hτ
    have heval (f : SchwartzBruhat P.X) : τ (P.test f) =
        (twistedDiscriminantFactor F α : ℂ) * ∫ q, D.leviOrbit H x f q ∂H.νM := by
      rw [hτ f, OrbitMeasure.value, heq]
    exact ⟨x, hxc, H, hZ, hω, L, iL, mL, dL, N, iN, mN, dN, α, β, hdet,
      fun f => ⟨(hlevi f).1, heval f⟩, hamb τ heval⟩

/-- Both conclusions use the same coverage result, for all classes in
the deformation space and for one class in the local dual. -/
theorem generatorCoverage_of_spanning (span : OrbitalSpanningStatement.{u,v,s}) :
    GeneratorCoverageStatement.{u,v,s,t,l,e} := by
  intro A Y _ _ _ _ p P hu
  constructor
  · intro I _ S W hw
    exact (span A Y p P W.generators).2 (fun c => valueCoverage A Y p P hu c _ (hw c))
  · intro F _ _ _ _ R D Δ c hd
    exact (span A Y p P _).1 c
      (valueCoverage A Y p P hu c _ (D.hasValues_of_pointFormulas F Δ c hd))

/-- Normalized twisted orbital integrals cover the geometric and local generators. -/
theorem orbitValues : OrbitValuesStatement.{u,v,s,t,l,e} :=
  ⟨orbitNeighborhood, orbitValue, valueCoverage, generatorCoverage_of_spanning orbitalSpanning⟩

end Unramified
end Langlands.Endoscopy.Weighted

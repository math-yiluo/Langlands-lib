import Langlands.Stabilization.Ordinary.Spectral.OrbitalPeriodization

/-! # The local correction as a central average of a difference of theta rows -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary Langlands.QuotientIntegration
open CompactSystem
open scoped SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z u v w r k t

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type n} {Z : Subgroup G}

section Chart

local instance orbitBorel (a : G) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) a)) := borel _

theorem orbitalTranslation_chart {B : Type*} [AddCommGroup B] (D : HeightChart G B)
    (haar : HaarFrame.{m}) (y : ι → G) (μ : ∀ i, OrbitalLift.QuotientMeasure (y i))
    (hint : ∀ i (f : SchwartzBruhat G),
      Integrable (twistedOrbitFunction (MonoidHom.id G) (y i) f) (μ i).ν) (Z : Subgroup G) :
    OrbitalTranslation (centralOrbitChart D haar y μ hint Z) Z where
  height z p := by
    rw [centralOrbitChart_ht, centralOrbitChart_ht, CentralTranslate.smul_def]
    change D.height ((z.val * p.z.val) * y p.t) = _
    rw [mul_assoc, height_mul_left]
  value z p f := by
    rw [centralOrbitChart_value, centralOrbitChart_value, CentralTranslate.smul_def]
    congr 1
    funext g
    change f (z.val⁻¹ * (z.val * p.z.val * g)) = f (p.z.val * g)
    rw [mul_assoc, inv_mul_cancel_left]

end Chart

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {D : HeightChart G L} (O : OrbitalChart D ι)
  (ω : SmoothUnitaryCharacter Z) (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))

/-- The two requirements on the ordinary lift of a correction. The estimates
are required only for forms matching the prescribed central character. -/
def periodizableClasses : Submodule ℂ O.almost.Q :=
  cosetClasses O (QuotientAddGroup.mk' (centralPeriods D Z)) ⊓
    heightClasses O (AddEquiv.refl L) (matchingForms O Z ω.toMonoidHom temp)

theorem weighted_mem_periodizableClasses {A : Type*} (p : L → A)
    (hinj : ∀ x, Set.InjOn p {b | QuotientAddGroup.mk' (centralPeriods D Z) x =
      QuotientAddGroup.mk' (centralPeriods D Z) b})
    (hL : FullLattice L) (σ : Measure (RealTorus L)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {κ : Type z} (coroot : κ → E) (a : O.almost.Q)
    (hs : ∃ S : Set A, S.Finite ∧ ∀ i, p (O.ht i) ∉ S → O.almost.eval i a = 0)
    (hw : ∀ T ∈ matchingForms O Z ω.toMonoidHom temp,
      IsWeightedFourier σ coroot (fun x => T (O.component x a))) :
    a ∈ periodizableClasses O ω temp := by
  obtain ⟨S, hS, he⟩ := hs
  exact ⟨mem_cosetClasses_of_finite p hinj hS he,
    weighted_mem_heightClasses O (AddEquiv.refl L) _ hL σ coroot a hw⟩

section Recursion

variable {J : Type w} [PartialOrder J] [Fintype J] {A B : J → Tests.{u,v}}
  {U : Type*} [AddCommGroup U] [Module ℂ U] (C : CompactSystem A)
  (Φ : ∀ i, (A i).Test →ₗ[ℂ] U) (pr : U →ₗ[ℂ] O.almost.Q)
  (hΦ : ∀ i f, pr (Φ i f) ∈ periodizableClasses O ω temp)

include hΦ

theorem periodizable_compactTheta (i : J) (x : (A i).Q) :
    pr (C.compactTheta Φ i x) ∈ periodizableClasses O ω temp :=
  compactTheta_mem ((periodizableClasses O ω temp).comap pr) C Φ hΦ i x

theorem periodizable_theta_difference {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {A' : Tests.{u,v}}
    (P : EndoscopicFamily.{u,v,w,k,t} A' B W) (x : A'.Q)
    {θ : O.almost.Q} (hθ : θ ∈ periodizableClasses O ω temp) :
    P.theta S (fun i => pr.comp (C.compactTheta Φ i)) x - θ ∈
      periodizableClasses O ω temp :=
  (periodizableClasses O ω temp).sub_mem
    (theta_mem _ S (fun i => pr.comp (C.compactTheta Φ i))
      (periodizable_compactTheta O ω temp C Φ pr hΦ) P x) hθ

end Recursion

variable [FiniteDimensional ℝ E] [DiscreteTopology L]
  [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] [SMul Z ι] (H : OrbitalTranslation O Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G))
  (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
  {s : (L ⧸ centralPeriods D Z) → L}
  (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods D Z)))

include H hZ hc hD hS hs in
theorem correction_of_values (a : O.almost.Q) (ha : a ∈ periodizableClasses O ω temp)
    (φ : centralAc D Z ω.toMonoidHom) (c : (centralCompactTests O Z ω.toMonoidHom S).Q)
    (he : ∀ i : S, (centralTests O Z ω.toMonoidHom).orbital i.val φ +
      (∫ z : Z, (ω z : ℂ) * O.almost.eval (z • i.val) a ∂dz) =
        (centralCompactTests O Z ω.toMonoidHom S).eval i c) :
    ∃ κ : (centralTests O Z ω.toMonoidHom).Q,
      (centralTests O Z ω.toMonoidHom).classOf φ + κ =
        centralCompactToCentral O (H.central ω.toMonoidHom) hS c ∧
      ∀ T ∈ matchingForms O Z ω.toMonoidHom temp,
        centralClassCoefficient O s T κ ∈ rapidSequences (L ⧸ centralPeriods D Z) := by
  let a' : cosetClasses O (QuotientAddGroup.mk' (centralPeriods D Z)) := ⟨a, ha.1⟩
  refine ⟨orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H a', ?_, ?_⟩
  · apply (orbitalQuotient _).2
    intro i
    obtain ⟨z, j, hj, rfl⟩ := hS i
    rw [eval_smul (H.central ω.toMonoidHom), eval_smul (H.central ω.toMonoidHom), map_add,
      (eval_orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H a' j).2,
      eval_centralCompactToCentral O (H.central ω.toMonoidHom) hS c ⟨j, hj⟩]
    exact congrArg ((ω z : ℂ)⁻¹ * ·) (he ⟨j, hj⟩)
  · intro T ht
    exact rapid_orbitalPeriodization ω dz hZ hc H hD hs (a := a') ha.2 ⟨ht, ht.2⟩

variable [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure G) [dg.IsHaarMeasure] (π : Representation ℂ G V) (hπ : IsAdmissible π)
  {Y : Type*} [TopologicalSpace Y] {p : ι → Y}
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}

include H hZ hc hD hS hs in
theorem rapid_of_periodized_correction
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : Z) (v : V), π z.val v = (ω z : ℂ) • v)
    (hpow : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    (hexp : Character.distribution dg π hπ ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {h : Y → L} (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : centralAc D Z ω.toMonoidHom) (hx : IsCuspidalOn O h Ind (O.almost.classOf φ.val))
    (a : O.almost.Q) (ha : a ∈ periodizableClasses O ω temp)
    (c : (centralCompactTests O Z ω.toMonoidHom S).Q)
    (he : ∀ i : S, (centralTests O Z ω.toMonoidHom).orbital i.val φ +
      (∫ z : Z, (ω z : ℂ) * O.almost.eval (z • i.val) a ∂dz) =
        (centralCompactTests O Z ω.toMonoidHom S).eval i c) :
    quotientCoefficient s (Character.distribution dg π hπ) φ ∈
      rapidSequences (L ⧸ centralPeriods D Z) := by
  obtain ⟨κ, hk, hr⟩ := correction_of_values O ω temp H dz hZ hc hD hS hs a ha φ c he
  exact rapid_central_unitary O dg π hπ (H.central ω.toMonoidHom) hS hc
    (isHeightProjection_mk D Z) hs hi hu hω hpow hexp hl hh φ hx ⟨c, hk.symm⟩ hr

end Langlands.Stabilization.Ordinary.Spectral

import Langlands.Stabilization.Ordinary.Spectral.PeriodizedInduction
import Langlands.Stabilization.Ordinary.Spectral.CuspidalExpansion
import Langlands.Stabilization.Ordinary.Spectral.CentralEpsilonDescent
import Langlands.Stabilization.Local.EpsilonPatchProof

/-! # Constant terms of the central defect and decay on unitary characters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z y

section Compact

variable {M : LeviChart.{m,z,n}} {J : Type*} (N : J → InducingLevi.{m,n,z,y} M)

/-- Evaluations for which the normalized descent formula holds already
detect the entire lower compact orbital quotient. -/
def InducingLevi.RegularSeparation (D : InducingLevi.{m,n,z,y} M) : Prop :=
  ∀ x : D.R.orb.compact.Q, (∀ i, (∃ k, (D.R.orb.compact.eval i).comp D.c =
    M.orb.compact.eval k) → D.R.orb.compact.eval i x = 0) → x = 0

/-- The joint kernel of the specified constant terms on compact tests. -/
def constantTermTests : Submodule ℂ (SchwartzBruhat M.G) :=
  ⨅ j, LinearMap.ker ((N j).c.comp M.orb.compact.classOf)

theorem mem_constantTermTests {f : SchwartzBruhat M.G} :
    f ∈ constantTermTests N ↔ ∀ j, (N j).c (M.orb.compact.classOf f) = 0 := by
  simp only [constantTermTests, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

theorem annihilates_constantTermTests (j : J) (T : Dist (N j).R.orb.compact) :
    (T.comp (N j).c).comp M.orb.compact.classOf ∈ (constantTermTests N).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (mem_constantTermTests N).mp hf j, map_zero]

variable {B : Tests.{m,n}} {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
  {p : M.Index → Y} {q : B.Index → A} {X : Set A} {V : Set M.Index}
  {I IE : Dist M.orb.compact →ₗ[ℂ] Dist B} {R : Parameters M p}
  {θ : B.Q →ₗ[ℂ] M.orb.almost.Q} {ε : tests00 B q X →ₗ[ℂ] M.orb.almost.Q}

theorem constantTerm_epsilon_component (hε : Realizes M B p q X V I IE R θ ε)
    (hd : ∀ j, (N j).HasDescent I IE) (hr : ∀ j, (N j).RegularSeparation)
    (f : tests00 B q X) (a : M.A) (j : J) :
    (N j).c (M.orb.component a (ε f)) = 0 := by
  apply hr j
  rintro i ⟨k, hk⟩
  have hm : M.orb.compact.eval k ∈ inducedSpan N := by
    apply (le_iSup (fun l => (supportedOn (N l).R.orb.compact (N l).p Set.univ).map
      (N l).c.dualMap) j)
    exact ⟨_, eval_mem_supportedOn _ _ i (Set.mem_univ _), hk⟩
  have he := LinearMap.mem_ker.mp (inducedSpan_le_ker N hd hm)
  obtain ⟨ρ, hρ⟩ := R.exists_evaluation
  have heval := hε.2.2.1 ρ hρ f _ (eval_mem_supportedOn _ _ k (Set.mem_univ _))
  rw [LinearMap.sub_apply, sub_eq_zero] at he
  rw [hρ.regular, he, sub_self] at heval
  change ((N j).R.orb.compact.eval i).comp (N j).c (M.orb.component a (ε f)) = 0
  rw [hk, OrbitalChart.eval_component, heval, mul_zero]

end Compact

section Average

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {D : HeightChart G L} {ι : Type n} {O : OrbitalChart D ι}
  {J : Type*} (N : J → InducingLevi.{m,n,z,y} (leviChart O))
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] [SMul Z ι]
  (H : OrbitalTranslation O Z) (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

include hc in
theorem constantTerm_periodization
    (hX : ∀ z, ∀ g ∈ constantTermTests N, centralTranslation z g ∈ constantTermTests N)
    (x : cosetClasses O (QuotientAddGroup.mk' (centralPeriods D Z)))
    (hx : ∀ a j, (N j).c (O.component a x.val) = 0) (b : L) (j : J) :
    (N j).c (O.component b (centralToAlmost O Z ω.toMonoidHom
      (orbitalPeriodization ω hD (isHeightProjection_mk D Z) dz hZ hc H x))) = 0 := by
  apply (orbitalQuotient (N j).R.orb.compact).2
  intro i
  let τ := ((N j).R.orb.compact.eval i).comp (N j).c
  rw [map_zero, ← LinearMap.comp_apply]
  rw [(distribution_orbitalPeriodization H ω dz hZ hc hD (isHeightProjection_mk D Z)
    x b τ).2]
  have h (z : Z) (a : L) : (τ.comp (H.pullback z)) (O.component a x.val) = 0 := by
    obtain ⟨g, hg⟩ := O.compact.kernel.mkQ_surjective (O.component a x.val)
    have hm : g ∈ constantTermTests N := by
      apply (mem_constantTermTests N).mpr
      intro l
      exact (congrArg (N l).c hg).trans (hx a l)
    have ht := (mem_constantTermTests N).mp (hX (Subgroup.inclusion hc z⁻¹) g hm) j
    rw [← hg]
    change (N j).R.orb.compact.eval i
      ((N j).c (O.compact.classOf (centralTranslation (Subgroup.inclusion hc z⁻¹) g))) = 0
    rw [ht, map_zero]
  simp only [h, mul_zero, integral_zero]

end Average

variable {G M : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {A : Type*} [AddCommGroup A] {D : HeightChart G A} {J : Type n} (P : OrbitalChart D J)
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {F : HeightChart M L} {ι : Type n} (O : OrbitalChart F ι)
  {C : Subgroup G} [C.Normal] [MeasurableSpace C] [BorelSpace C] [SMul C J]
  (H : OrbitalTranslation P C) (χ : SmoothUnitaryCharacter C) (dc : Measure C) [dc.IsHaarMeasure]
  (hC : IsClosed (C : Set G)) (hc : C ≤ Subgroup.center G)
  (hD : ∀ b : A, IsCompact ((C : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {S : Set J} (hS : ∀ j, ∃ (c : C) (k : J), k ∈ S ∧ c • k = j)
  {Z : Subgroup M} [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] [SMul Z ι]
  (K : OrbitalTranslation O Z) (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set M)) (hz : Z ≤ Subgroup.center M)
  (hF : ∀ l : L, IsCompact ((Z : Set M) ∩ (fun g => F.linear (Additive.ofMul g)) ⁻¹' {l}))
  {t : C → Z} (ht : MeasurePreserving t dc dz) (hχ : ∀ c, χ c = ω (t c))
  {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
  {p : ι → Y} {q : J → B} {X : Set B} {V : Set ι} (hV : ∀ i ∈ V, ∀ z : Z, z • i ∈ V)
  {I IE : Dist O.compact →ₗ[ℂ] Dist P.compact} {R : Parameters (leviChart O) p}
  {θ : P.compact.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 P.compact q X →ₗ[ℂ] O.almost.Q}
  (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))
  (hε : Realizes (leviChart O) P.compact p q X V I IE R θ ε)
  (hθ : ∀ f : tests00 P.compact q X, θ f.val ∈ periodizableClasses O ω temp)
  (b : ι → A)
  (hrow : ∀ i ∈ V, IsWeightedSlice P t (b i) (fun j => (IE - I) (O.compact.eval j)) i)

variable {B' Q : Type*} [TopologicalSpace B'] {q' : S → B'} {X' : Set B'}
  {πG : A → Q} {sG : Q → A} (hq : IsHeightProjection D C πG) (hsG : Function.RightInverse sG πG)
  {r : J → S} (hr : ∀ j, ∃ c : C, c • (r j).val = j)
  (hrq : ∀ y ∈ X, ∃ y' ∈ X', Tendsto r (classFilter q y) (classFilter q' y'))

variable [FiniteDimensional ℝ E] [DiscreteTopology L]
  {s : (L ⧸ centralPeriods F Z) → L}
  (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods F Z)))

variable [MeasurableSpace M] [BorelSpace M]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (dm : Measure M) [dm.IsHaarMeasure] (π : Representation ℂ M W) (hπ : IsAdmissible π)
  {U : Type*} (N : U → InducingLevi.{m,n,z,y} (leviChart O))

include hC hc hD ht hχ hV K hZ hz hF hε hθ hrow hq hsG hr hrq hs in
theorem rapid_of_properDescent
    (hd : ∀ j, (N j).HasDescent I IE) (hreg : ∀ j, (N j).RegularSeparation)
    (hX : ∀ z, ∀ g ∈ constantTermTests N, centralTranslation z g ∈ constantTermTests N)
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : Z) (w : W), π z.val w = (ω z : ℂ) • w)
    (hpow : ∀ g : M, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center M,
      F.linear (Additive.ofMul (z : M)) = n • F.linear (Additive.ofMul g))
    (hexp : Character.distribution dm π hπ ∈
      Submodule.span ℂ (twistedForms O temp) ⊔ (constantTermTests N).dualAnnihilator)
    (φ : centralAc F Z ω.toMonoidHom)
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    (he : ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).orbital i φ =
      centralWeightedDefect P O H χ hS b I IE f.val i) :
    quotientCoefficient s (Character.distribution dm π hπ) φ ∈
      rapidSequences (L ⧸ centralPeriods F Z) := by
  have eq := (centralEpsilonDescent_iff P O H χ dc hC hc hD hS K ω dz hZ hz hF ht hχ hV
    temp hε hθ b hrow hq hsG hr hrq f ((centralTests O Z ω.toMonoidHom).classOf φ)).mpr he
  refine rapid_of_expansion_mod O temp _ hX hz hpow dm π hπ hi hu hω hexp φ ?_ ?_
  · intro a
    apply (mem_constantTermTests N).mpr
    intro j
    change (N j).c (O.component (s a) (centralToAlmost O Z ω.toMonoidHom
      ((centralTests O Z ω.toMonoidHom).classOf φ))) = 0
    rw [eq]
    let g := centralOrbitalSection00 hS hq hsG H χ dc hr hrq f
    exact constantTerm_periodization N K ω dz hZ hz hF hX
      ⟨ε g, (epsilon_mem_periodizableClasses O ω temp hε hθ g).1⟩
      (constantTerm_epsilon_component N hε hd hreg g) (s a) j
  · intro T hT
    rw [eq]
    exact rapid_centralEpsilonDescent P O H χ dc hS K ω dz hZ hz hF
      temp hε hθ hq hsG hr hrq hs f hT

end Langlands.Stabilization.Ordinary.Spectral

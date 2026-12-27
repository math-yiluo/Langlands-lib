import Langlands.Endoscopy.Weighted.ClassMotion
import Langlands.Endoscopy.Weighted.InducedOrbitRows

/-! # Auxiliary lifts given by stable classes of rational points -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted.Unramified.AuxiliaryRows
open OrbitalTranslation

universe u v s t e m n x y
variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {q : B.Index → C}
  {V : Set B.Index} {D : Auxiliary B} {R : AuxiliaryRows D q V}
  {G X H Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [TopologicalSpace X] [Group H]
  {P : TwistedSpace G X} {Q : TwistedSpace H Y} {ι : X → Y}
  {E : StableProjection Q ι R.Y} {dg : Measure G} {p : D.aux.Index → X}
  {T : Type*} [Group T] [TopologicalSpace T] {M : CentralMotion E P T}

/-- The auxiliary regular indices enumerate rational classes. The quotient by
stable conjugacy gives the class labels used in the lift. -/
structure ClassOrbits (R : AuxiliaryRows D q V) {E : StableProjection Q ι R.Y}
    (M : CentralMotion E P T) (A : Rational D.aux P dg 1 p) where
  regular : ∀ x, x ∈ E.regular ↔ ∃ i, P.IsConjugate ⊤ x (p i)
  mem : ∀ i, p i ∈ E.regular
  label : ∀ i, R.p i = E.π ⟨p i, E.sub (mem i)⟩
  extend : ∀ x y, P.IsConjugate ⊤ x y → Q.IsConjugate ⊤ (ι x) (ι y)
  tests : ∀ f, IsLocallyConstant (A.chart.fn f) ∧ HasCompactSupport (A.chart.fn f)
  preserved : ∀ t, A.chart.Preserved P (M.z t)
  transport : ∀ t i j, P.IsConjugate ⊤ (P.left (M.z t) (p i)) (p j) →
    ∃ g, (A.orbit i).Transport (A.orbit j) (M.z t) g
  center : ∀ c, ∃ g : G, ∀ f, A.chart.fn ((R.z c).test f) = A.chart.fn f ∘ P.left g

/-- Coefficients of a lifted stable class, with a character evaluated in the
central coordinate of the chosen lift. Only small shifts need preserve this
choice of lift and the regular locus. -/
structure ClassSection (R : AuxiliaryRows D q V) {E : StableProjection Q ι R.Y}
    (M : CentralMotion E P T) (σ : T → C → C) where
  locus : Set C
  regular : ∀ j, j ∈ R.m.regular ↔ q j ∈ locus
  coord : C → D.C
  ν : T →* D.C
  cont : Continuous ν
  near : ∀ᶠ t in 𝓝 1, ∀ c ∈ locus,
    σ t c ∈ locus ∧ R.d (σ t c) = M.σ t (R.d c) ∧ coord (σ t c) = ν t * coord c
  value : ∀ j : R.m.regular, ∀ i, R.m.coeff j i =
    Set.indicator {i | R.p i = R.d (q j.val)} (fun _ => (D.χ (coord (q j.val)) : ℂ)) i

variable {σ : T → C → C} {A : Rational D.aux P dg 1 p}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem ClassSection.rows (S : R.ClassSection M σ)
    {a : T → OrbitalTranslation D.aux} {b : T → OrbitalTranslation B}
    (ha : ∀ t i, R.p ((a t).index i) = M.σ t (R.p i) ∧ (a t).factor i = 1)
    (hb : ∀ t j, q ((b t).index j) = σ t (q j) ∧ (b t).factor j = 1) :
    ∀ᶠ t in 𝓝 1, TranslatedRows R.m (a t) (b t) 1 := by
  classical
  have hν : ∀ᶠ t in 𝓝 1, S.ν t ∈ D.measure.K :=
    S.cont.continuousAt (by rw [map_one]; exact D.measure.isOpen.mem_nhds D.measure.K.one_mem)
  filter_upwards [hν, S.near] with t ht hs j
  obtain ⟨hl, hd, hc⟩ := hs _ ((S.regular j.val).mp j.property)
  obtain ⟨hq, hf⟩ := hb t j.val
  refine ⟨(S.regular _).mpr (hq ▸ hl), fun i => ?_⟩
  have hinj : Function.Injective (M.σ t) := by
    apply Function.LeftInverse.injective (g := M.σ t⁻¹)
    intro x
    rw [← M.σ_mul, inv_mul_cancel, M.σ_one]
  simp only [S.value, hf, (ha t i).2, Units.val_one, one_mul, mul_one, Set.indicator,
    Set.mem_ofPred_eq, (ha t i).1, hq, hd, hc, map_mul, D.unramified _ ht, hinj.eq_iff]

variable [LocallyCompactSpace G] [dg.IsHaarMeasure] [LocallyCompactSpace T]

theorem ClassOrbits.translations (W : R.ClassOrbits M A) :
    ∃ (a : T → OrbitalTranslation D.aux) (U : Motion R.p a P), U.z = M.z ∧ U.label = M.σ ∧
      U.chart = A.chart ∧
      (∀ t i, R.p ((a t).index i) = M.σ t (R.p i) ∧ (a t).factor i = 1) ∧
      ∀ c t, Function.Commute (R.z c).test (a t).test := by
  have cov (t : T) : Covers P ⊤ (M.z t) p p :=
    Covers.of_loci W.regular W.regular (M.regular_iff t)
  choose a ha hidx using fun t => A.translation (M.central t) (W.preserved t) (cov t) (W.transport t)
  have move (t : T) (i : D.aux.Index) :
      R.p ((a t).index i) = M.σ t (R.p i) ∧ (a t).factor i = 1 := by
    obtain ⟨g, hg, hf⟩ := hidx t i
    refine ⟨?_, hf⟩
    rw [W.label, W.label, M.σ_apply, E.stable]
    apply subset_closure
    refine ⟨W.mem _, M.regular t (W.mem i), W.extend _ _ ?_⟩
    refine ⟨g⁻¹, Subgroup.mem_top _, ?_⟩
    change P.conj g⁻¹ (p ((a t).index i)) = P.left (M.z t) (p i)
    rw [hg, ← P.conj_mul, mul_inv_cancel]
    rw [TwistedSpace.conj, inv_one, P.one_left, P.right_one]
  have pull (t : T) (f : D.aux.Test) : A.chart.fn ((a t).test f) = A.chart.fn f ∘ P.left (M.z t) := by
    rw [ha, A.chart.fn_pull]
  refine ⟨a, ⟨M.top, M.z, M.cont, A.chart, W.tests, pull, M.σ, M.continuous_action,
    fun t i => (move t i).1⟩, rfl, rfl, rfl, move, ?_⟩
  intro c t f
  obtain ⟨g, hg⟩ := W.center c
  apply A.chart.inj
  rw [hg, pull, pull, hg]
  funext x
  simp only [Function.comp_apply, ← P.mul_left, Subgroup.mem_center_iff.mp (M.central t) g]

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : Type} [Fintype J] {S : Finset (J → ℤ)} {b : Torus F J → OrbitalTranslation B}

theorem ClassOrbits.unitMotion {M : CentralMotion E P (Torus F J)} {σ : Torus F J → C → C}
    (W : R.ClassOrbits M A) (L : R.ClassSection M σ)
    (hb : ∀ t j, q ((b t).index j) = σ t (q j) ∧ (b t).factor j = 1)
    (desc : ∀ (a : Torus F J → OrbitalTranslation D.aux) (U : Motion R.p a P),
      U.z = M.z → U.label = M.σ → U.chart = A.chart →
      UnitDescent.{u,v,t,e,s,m,x,y,n} D.ordinary R.O S a) :
    R.UnitMotion.{u,v,t,e,s,m,x,y,n} S b := by
  obtain ⟨a, U, hz, hl, hchart, ha, hc⟩ := W.translations
  exact ⟨a, L.rows ha hb, fun c => Eventually.of_forall (hc c), desc a U hz hl hchart⟩

end Langlands.Endoscopy.Weighted.Unramified.AuxiliaryRows

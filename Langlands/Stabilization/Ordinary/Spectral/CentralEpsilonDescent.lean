import Langlands.Stabilization.Ordinary.Spectral.PeriodizedEpsilon
import Langlands.Stabilization.Ordinary.Spectral.CentralWeightedSlice

/-! # The regular central epsilon class from ordinary realization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z u v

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

/-- The regular weighted defect on compact central orbital classes, computed
at the ambient height of the argument. -/
def centralWeightedDefect (I IE : Dist O.compact →ₗ[ℂ] Dist P.compact) :
    (centralCompactTests P C χ.toMonoidHom S).Q →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => centralWeightedRow χ P H hS (b i) ((IE - I) (O.compact.eval i))

include ht hχ hV hrow K hZ hz hF hε hθ in
theorem centralWeightedDefect_projection (f : tests00 P.compact q X) (i : ι) (hi : i ∈ V) :
    centralWeightedDefect P O H χ hS b I IE (centralOrbitalProjection H S χ dc hC hc hD f.val) i =
      ∫ z : Z, (ω z : ℂ) * (IE - I) (O.compact.eval (z • i)) f.val ∂dz :=
  centralWeightedRow_transfer χ dc hC hc hD P H hS ω dz ht hχ (b i)
    (fun j => (IE - I) (O.compact.eval j)) i (hrow i hi) f.val
    (eval_periodizedEpsilon O ω temp hε hθ K dz hZ hz hF f i (hV i hi)).1

include ht hχ hV hrow in
theorem periodizedEpsilon_iff (f : tests00 P.compact q X) (x : (centralTests O Z ω.toMonoidHom).Q) :
    x = periodizedEpsilon O ω temp K dz hZ hz hF hε hθ f ↔
    ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).eval i x =
      centralWeightedDefect P O H χ hS b I IE
        (centralOrbitalProjection H S χ dc hC hc hD f.val) i := by
  constructor
  · rintro rfl i hi
    exact (eval_periodizedEpsilon O ω temp hε hθ K dz hZ hz hF f i (hV i hi)).2.trans
      (centralWeightedDefect_projection P O H χ dc hC hc hD hS K ω dz hZ hz hF
        ht hχ hV temp hε hθ b hrow f i hi).symm
  · intro hx
    apply eq_periodizedEpsilon O ω temp hε hθ K dz hZ hz hF hV f
    exact fun i hi => (hx i hi).trans
      (centralWeightedDefect_projection P O H χ dc hC hc hD hS K ω dz hZ hz hF
        ht hχ hV temp hε hθ b hrow f i hi)

variable {B' Q : Type*} [TopologicalSpace B'] {q' : S → B'} {X' : Set B'}
  {πG : A → Q} {sG : Q → A} (hq : IsHeightProjection D C πG) (hsG : Function.RightInverse sG πG)
  {r : J → S} (hr : ∀ j, ∃ c : C, c • (r j).val = j)
  (hrq : ∀ y ∈ X, ∃ y' ∈ X', Tendsto r (classFilter q y) (classFilter q' y'))

/-- Lift a compact central input with exceptional vanishing, apply the
ordinary map and average in the Levi subgroup. -/
def centralEpsilonDescent (hε : Realizes (leviChart O) P.compact p q X V I IE R θ ε)
    (hθ : ∀ f : tests00 P.compact q X, θ f.val ∈ periodizableClasses O ω temp)
    (hq : IsHeightProjection D C πG) (hsG : Function.RightInverse sG πG)
    (hr : ∀ j, ∃ c : C, c • (r j).val = j)
    (hrq : ∀ y ∈ X, ∃ y' ∈ X', Tendsto r (classFilter q y) (classFilter q' y')) :
    tests00 (centralCompactTests P C χ.toMonoidHom S) q' X' →ₗ[ℂ]
      (centralTests O Z ω.toMonoidHom).Q :=
  (periodizedEpsilon O ω temp K dz hZ hz hF hε hθ).comp
    (centralOrbitalSection00 hS hq hsG H χ dc hr hrq)

include hC hc hD ht hχ hV hrow in
theorem centralEpsilonDescent_iff
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    (x : (centralTests O Z ω.toMonoidHom).Q) :
    x = centralEpsilonDescent P O H χ dc hS K ω dz hZ hz hF temp hε hθ hq hsG hr hrq f ↔
    ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).eval i x =
      centralWeightedDefect P O H χ hS b I IE f.val i := by
  have e := periodizedEpsilon_iff P O H χ dc hC hc hD hS K ω dz hZ hz hF ht hχ hV
    temp hε hθ b hrow (centralOrbitalSection00 hS hq hsG H χ dc hr hrq f) x
  rw [centralOrbitalProjection_section00] at e
  exact e

include hC hc hD ht hχ hV hrow in
theorem centralEpsilonDescent_lift
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    (g : tests00 P.compact q X) (hg : centralOrbitalProjection H S χ dc hC hc hD g.val = f.val) :
    periodizedEpsilon O ω temp K dz hZ hz hF hε hθ g =
      centralEpsilonDescent P O H χ dc hS K ω dz hZ hz hF temp hε hθ hq hsG hr hrq f := by
  apply (centralEpsilonDescent_iff P O H χ dc hC hc hD hS K ω dz hZ hz hF ht hχ hV
    temp hε hθ b hrow hq hsG hr hrq f _).mpr
  rw [← hg]
  exact (periodizedEpsilon_iff P O H χ dc hC hc hD hS K ω dz hZ hz hF ht hχ hV
    temp hε hθ b hrow g _).mp rfl

variable [FiniteDimensional ℝ E] [DiscreteTopology L]
  {s : (L ⧸ centralPeriods F Z) → L}
  (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods F Z)))

omit [C.Normal] [BorelSpace C] [dc.IsHaarMeasure] in
include hs in
theorem rapid_centralEpsilonDescent
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    {T : O.compact.Q →ₗ[ℂ] ℂ} (hT : T ∈ matchingForms O Z ω.toMonoidHom temp) :
    centralClassCoefficient O s T
      (centralEpsilonDescent P O H χ dc hS K ω dz hZ hz hF temp hε hθ hq hsG hr hrq f) ∈
      rapidSequences (L ⧸ centralPeriods F Z) :=
  rapid_periodizedEpsilon O ω temp hε hθ K dz hZ hz hF hs
    (centralOrbitalSection00 hS hq hsG H χ dc hr hrq f) hT

variable [MeasurableSpace M] [BorelSpace M]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (dm : Measure M) [dm.IsHaarMeasure] (π : Representation ℂ M W) (hπ : IsAdmissible π)
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}

include hC hc hD ht hχ hV K hZ hz hF hε hθ hrow hq hsG hr hrq hs in
theorem rapid_of_centralWeightedDefect
    {S' : Set ι} (hS' : ∀ i, ∃ (z : Z) (j : ι), j ∈ S' ∧ z • j = i)
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : Z) (w : W), π z.val w = (ω z : ℂ) • w)
    (hpow : ∀ g : M, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center M,
      F.linear (Additive.ofMul (z : M)) = n • F.linear (Additive.ofMul g))
    (hexp : Character.distribution dm π hπ ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {h : Y → L} (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : centralAc F Z ω.toMonoidHom) (hx : IsCuspidalOn O h Ind (O.almost.classOf φ.val))
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    (he : ∀ i ∈ V, (centralTests O Z ω.toMonoidHom).orbital i φ =
      centralWeightedDefect P O H χ hS b I IE f.val i) :
    quotientCoefficient s (Character.distribution dm π hπ) φ ∈
      rapidSequences (L ⧸ centralPeriods F Z) := by
  let g := centralOrbitalSection00 hS hq hsG H χ dc hr hrq f
  have hg : centralOrbitalProjection H S χ dc hC hc hD g.val = f.val :=
    centralOrbitalProjection_section00 hS hq hsG H χ dc hC hc hD hr hrq f
  refine rapid_of_averaged_defect O ω temp hε hθ K dz hZ hz hF hS' hs dm π hπ
    hi hu hω hpow hexp hl hh φ hx hV g ?_
  intro i hi'
  rw [he i hi', ← hg]
  exact centralWeightedDefect_projection P O H χ dc hC hc hD hS K ω dz hZ hz hF
    ht hχ hV temp hε hθ b hrow g i hi'

end Langlands.Stabilization.Ordinary.Spectral

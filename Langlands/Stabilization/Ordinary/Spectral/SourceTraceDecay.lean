import Langlands.Stabilization.Ordinary.Spectral.SourceCuspidalTests

/-! # Unitary trace decay in the ordinary source valuation lattice -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

open Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

universe y

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  (hα : M.α = CategoryTheory.Iso.refl M.G)

theorem valuationLattice_discrete (M : SourceSpace F) : DiscreteTopology (valuationLattice M.G) :=
  ZSpan.discreteTopology_pi_basisFun

/-- Ordinary valuation coordinates modulo the actual heights of `Z`. -/
abbrev sourceQuotient (M : SourceSpace F) (Z : Subgroup (rationalPoints M.G)) :=
  valuationLattice M.G ⧸ centralPeriods (ordinaryChart M.D.reductive) Z

section Trace

variable {Z : Subgroup (rationalPoints M.G)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ (rationalPoints M.G) W) (hπ : IsAdmissible π)
  {ζ : Z →* Circle}

/-- Trace on one height slice per period class. When `Z` acts by `ζ`,
the value is independent of the representative by `sourceTrace_mk`. -/
def sourceTrace (φ : centralAc (ordinaryChart M.D.reductive) Z ζ) :
    sourceQuotient M Z → ℂ :=
  quotientCoefficient Quotient.out (Character.distribution M.D.dg π hπ) φ

theorem sourceTrace_mk (hζ : ∀ (z : Z) (w : W), π z.val w = (ζ z : ℂ) • w)
    (φ : centralAc (ordinaryChart M.D.reductive) Z ζ) (l : valuationLattice M.G) :
    sourceTrace π hπ φ (QuotientAddGroup.mk l) =
      Character.distribution M.D.dg π hπ ((ordinaryChart M.D.reductive).slice l φ.val) :=
  quotientCoefficient_apply (isHeightProjection_mk _ Z) (s := Quotient.out)
    (fun a => Quotient.out_eq a) (distribution_translate M.D.dg π hπ hζ) φ l

theorem sourceTrace_moments {φ : centralAc (ordinaryChart M.D.reductive) Z ζ}
    (h : sourceTrace π hπ φ ∈ rapidSequences (sourceQuotient M Z)) (k : ℕ) :
    Summable (fun a => ‖sourceTrace π hπ φ a‖ * (1 + ‖a‖) ^ k) := by
  let _ := valuationLattice_discrete M
  exact quotient_moments h k

end Trace

variable [CharZero F]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {A : Type*} [AddCommGroup A] {D : HeightChart G A} {J : Type} (P : OrbitalChart D J)
  {C : Subgroup G} [C.Normal] [MeasurableSpace C] [BorelSpace C] [SMul C J]
  (H : OrbitalTranslation P C) (χ : SmoothUnitaryCharacter C) (dc : Measure C) [dc.IsHaarMeasure]
  (hC : IsClosed (C : Set G)) (hc : C ≤ Subgroup.center G)
  (hD : ∀ b : A, IsCompact ((C : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {S : Set J} (hS : ∀ j, ∃ (c : C) (k : J), k ∈ S ∧ c • k = j)

variable {Z : Subgroup (rationalPoints M.G)} [Z.Normal]
  (hz : Z ≤ Subgroup.center (rationalPoints M.G))
  (hm : ∀ z : Z, CentralTranslation.Measures M (sourceCenter M (Subgroup.inclusion hz z)))
  (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set (rationalPoints M.G)))
  (hF : ∀ l : valuationLattice M.G, IsCompact ((Z : Set (rationalPoints M.G)) ∩
    (fun g => (ordinaryChart M.D.reductive).linear (Additive.ofMul g)) ⁻¹' {l}))
  {t : C → Z} (ht : MeasurePreserving t dc dz) (hχ : ∀ c, χ c = ω (t c))
  {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
  {p : (Regular M.α) → Y} {q : J → B} {X : Set B} {V : Set (Regular M.α)}
  (hV : let _ := sourceSmul M hz; ∀ i ∈ V, ∀ z : Z, z • i ∈ V)
  {I IE : Dist (ordinarySourceChart M hα).compact →ₗ[ℂ] Dist P.compact}
  {R : Parameters (leviChart (ordinarySourceChart M hα)) p}
  {θ : P.compact.Q →ₗ[ℂ] (ordinarySourceChart M hα).almost.Q}
  {ε : tests00 P.compact q X →ₗ[ℂ] (ordinarySourceChart M hα).almost.Q}
  (temp : Set (M.tests.Q →ₗ[ℂ] ℂ))
  (hε : Realizes (leviChart (ordinarySourceChart M hα)) P.compact p q X V I IE R θ ε)
  (hθ : ∀ f : tests00 P.compact q X,
    θ f.val ∈ periodizableClasses (ordinarySourceChart M hα) ω temp)
  (b : (Regular M.α) → A)
  (hrow : let _ := sourceSmul M hz
          ∀ i ∈ V, IsWeightedSlice P t (b i)
            (fun j => (IE - I) ((ordinarySourceChart M hα).compact.eval j)) i)

variable {B' Q : Type*} [TopologicalSpace B'] {q' : S → B'} {X' : Set B'}
  {πG : A → Q} {sG : Q → A} (hq : IsHeightProjection D C πG) (hsG : Function.RightInverse sG πG)
  {r : J → S} (hr : ∀ j, ∃ c : C, c • (r j).val = j)
  (hrq : ∀ y ∈ X, ∃ y' ∈ X', Tendsto r (classFilter q y) (classFilter q' y'))

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ (rationalPoints M.G) W) (hπ : IsAdmissible π)
  (laws : DescentLaws.{0}) {U : ProperSource M → Type y} [∀ j, TopologicalSpace (U j)]
  (u : ∀ j : ProperSource M, OrbitParameter j.1.α (U j))

include hC hc hD ht hχ hV hm hZ hF hε hθ hrow hq hsG hr hrq in
theorem rapid_source_trace
    (hd : ∀ j, (sourceFamily hα laws u j).HasDescent I IE)
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : Z) (w : W), π z.val w = (ω z : ℂ) • w)
    (hexp : Character.distribution M.D.dg π hπ ∈
      Submodule.span ℂ (twistedForms (ordinarySourceChart M hα) temp) ⊔
        (sourceCuspidalTests M).dualAnnihilator)
    (φ : centralAc (ordinaryChart M.D.reductive) Z ω.toMonoidHom)
    (f : tests00 (centralCompactTests P C χ.toMonoidHom S) q' X')
    (he : ∀ i ∈ V, (centralTests (ordinarySourceChart M hα) Z ω.toMonoidHom).orbital i φ =
      centralWeightedDefect P (ordinarySourceChart M hα) H χ hS b I IE f.val i) :
    sourceTrace π hπ φ ∈ rapidSequences (sourceQuotient M Z) := by
  let _ := sourceSmul M hz
  let _ := valuationLattice_discrete M
  refine rapid_of_properDescent P (ordinarySourceChart M hα) H χ dc hC hc hD hS
    (ordinarySource_translation hα hz hm) ω dz hZ hz hF ht hχ hV temp hε hθ b hrow
    hq hsG hr hrq (s := Quotient.out) (fun a => Quotient.out_eq a) M.D.dg π hπ
    (sourceFamily hα laws u) hd
    (sourceFamily_separates hα laws u) ?_ hi hu hω
    (valuationChart_central M.G M.D.reductive _ 0) ?_ φ f he
  · rw [sourceFamily_kernel]
    exact sourceCuspidalTests_stable hα
  · rw [sourceFamily_kernel]
    exact hexp

end Langlands.Stabilization.Ordinary.Spectral

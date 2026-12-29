import Langlands.Endoscopy.Weighted.MeasuredPairs
import Langlands.Endoscopy.Weighted.IntervalPresentation

/-! # The nonzero orbital coefficients of an induced distribution -/

noncomputable section
open Classical MulAction MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm OrbitalSpace
universe u v s t r
variable {A B : Tests.{u,v}} {C Y : Type s} [TopologicalSpace C] [TopologicalSpace Y]
  {p : A.Index → C} {q : B.Index → Y} {O : OrbitalSpace A p} {Q : OrbitalSpace B q}

namespace OrbitalGerm.OrbitalSpace

def orbitsIn (Q : OrbitalSpace B q) (V : Set Q.X) : Set Q.RelevantOrbit :=
  {k | (representative k).val ∈ V}

namespace PointMeasures
variable (H : Q.PointMeasures)

/-- An invariant set selects its own relevant representatives. -/
theorem select_invariant {V : Set Q.X} (inv : ∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V)
    (i : Q.Relevant) (hi : i.val ∈ V) : ∃ j : Q.Relevant,
      i.val ∈ orbit Q.G j.val ∧ H.value j ∈ H.basicValue '' Q.orbitsIn V := by
  let k : Q.RelevantOrbit := ⟨_, i, rfl⟩
  have hk : i.val ∈ orbit Q.G (representative k).val := Quotient.exact (representative_spec k).symm
  refine ⟨_, hk, k, ?_, rfl⟩
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp hk
  exact (inv g _).mp (hg.symm ▸ hi)

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  (hu : ∀ g, ‖(Q.ω g : ℂ)‖ = 1)

/-- Support in rational orbit coordinates on the geometric dual. -/
def orbitSupport (τ : geometric B (classFilter q)) : Finset Q.RelevantOrbit :=
  ((H.orbitalBasis hu).repr τ).support

theorem mem_span_basic (τ : geometric B (classFilter q)) (U : Set Q.RelevantOrbit) :
    τ.val ∈ Submodule.span ℂ (H.basicValue '' U) ↔ ↑(H.orbitSupport hu τ) ⊆ U := by
  let b := H.orbitalBasis hu
  have he : (geometric B (classFilter q)).subtype '' (b '' U) = H.basicValue '' U := by
    rw [Set.image_image]
    exact congrArg (fun f => f '' U) (funext (H.orbitalBasis_apply hu))
  rw [← he, ← Submodule.map_span]
  change _ ↔ ↑(b.repr τ).support ⊆ U
  rw [← b.mem_span_image]
  constructor
  · rintro ⟨x, hx, hxτ⟩
    exact (show x = τ from Subtype.ext hxτ) ▸ hx
  · exact fun h => Submodule.mem_map_of_mem h

theorem support_fiber (τ : geometric B (classFilter q)) {y : Y}
    (ht : τ.val ∈ geometricAt B (classFilter q y)) :
    ↑(H.orbitSupport hu τ) ⊆ Q.fiberOrbits y := by
  apply (H.mem_span_basic hu τ _).mp
  apply Q.geometricAt_le_span _ ht
  apply valueCoverage B Y q Q hu y
  apply H.hasValues_of_representatives
  exact H.select_invariant (V := Q.π ⁻¹' {y}) (fun g z => by
    simp only [Set.mem_preimage, Q.invariant])

theorem support_of_concentrated (τ : geometric B (classFilter q)) {y : Y}
    (ht : τ.val ∈ geometricAt B (classFilter q y)) {V : Set Q.X} (sub : V ⊆ Q.π ⁻¹' {y})
    (inv : ∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V) (hc : Q.Concentrated.{u,v,s,r} τ.val V) :
    ↑(H.orbitSupport hu τ) ⊆ Q.orbitsIn V := by
  apply (H.mem_span_basic hu τ _).mp
  have hm := H.span_of_representatives hu ht sub inv hc (H.select_invariant inv)
  apply Submodule.span_mono _ hm
  rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
  exact hi

end PointMeasures
end OrbitalGerm.OrbitalSpace

namespace Unramified.ConstantTermRows
variable [TopologicalSpace A.Index] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  (N : ConstantTermRows p q) (H : Q.PointMeasures) (hu : ∀ g, ‖(Q.ω g : ℂ)‖ = 1)
  {x : C} {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p x))

/-- The finite set of orbits with nonzero coefficient after induction. -/
def inducedSupport (hg : γ ∈ geometricAt A (classFilter p x)) : Finset Q.RelevantOrbit :=
  H.orbitSupport hu ⟨N.induce γ,
    (le_iSup (fun y => geometricAt B (classFilter q y)) (N.classes x)) (N.localize _ hg)⟩

theorem inducedSupport_sub : ↑(N.inducedSupport H hu hg) ⊆ Q.fiberOrbits (N.classes x) :=
  H.support_fiber hu _ (N.localize _ hg)

/-- Sufficiency of the formulas on the actual nonzero coefficients. -/
theorem detected_of_support {U : Set (Dist B)}
    (sel : ∀ k ∈ N.inducedSupport H hu hg, H.basicValue k ∈ U) : N.Detected H x γ U := by
  let τ : geometric B (classFilter q) := ⟨N.induce γ,
    (le_iSup (fun y => geometricAt B (classFilter q y)) (N.classes x)) (N.localize _ hg)⟩
  have ht := (H.mem_span_basic hu τ ↑(N.inducedSupport H hu hg)).mpr (Set.Subset.refl _)
  apply (N.detected_iff H x γ U).mpr
  apply Submodule.span_mono _ ht
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨representative k, ⟨N.inducedSupport_sub H hu hg hk, sel k hk⟩, rfl⟩

/-- Among subsets of the basis this condition is also necessary. -/
theorem detected_basic_iff (U : Set Q.RelevantOrbit) :
    N.Detected H x γ (H.basicValue '' U) ↔ ↑(N.inducedSupport H hu hg) ⊆ U := by
  constructor
  · intro hd
    apply (H.mem_span_basic hu _ _).mp
    apply Submodule.span_mono _ ((N.detected_iff H x γ _).mp hd)
    rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
    exact hi
  · intro hs
    exact N.detected_of_support H hu hg fun k hk => ⟨k, hs hk, rfl⟩

theorem inducedSupport_smul_le (K : Q.PointMeasures) {x' : C} {γ' : Dist A}
    (hg' : γ' ∈ geometricAt A (classFilter p x')) (c : ℂ) (he : γ' = c • γ) :
    N.inducedSupport K hu hg' ⊆ N.inducedSupport H hu hg := by
  let U : Set Q.RelevantOrbit := ↑(N.inducedSupport H hu hg)
  have hspan : Submodule.span ℂ (H.basicValue '' U) ≤ Submodule.span ℂ (K.basicValue '' U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨z, hz⟩ := H.proportional K hu (representative k) (representative k) (mem_orbit_self _)
    rw [PointMeasures.basicValue, hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  change ↑(N.inducedSupport K hu hg') ⊆ U
  apply (K.mem_span_basic hu _ U).mp
  change N.induce γ' ∈ _
  rw [he, map_smul]
  apply Submodule.smul_mem
  apply hspan
  exact (H.mem_span_basic hu ⟨N.induce γ, (le_iSup (fun y => geometricAt B (classFilter q y))
    (N.classes x)) (N.localize _ hg)⟩ U).mpr (Set.Subset.refl _)

variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]

/-- Neither the choice of source point in the orbit nor the choices of
normalizations at either end affect the set of contributing orbits. -/
theorem inducedSupport_eq (K : Q.PointMeasures) (D D' : O.PointMeasures)
    (unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (i j : O.Relevant) (hij : i.val ∈ orbit O.G j.val) :
    N.inducedSupport H hu (D.localize i) = N.inducedSupport K hu (D'.localize j) := by
  obtain ⟨c, hc⟩ := D.proportional D' unit i j hij
  apply Finset.Subset.antisymm
  · exact N.inducedSupport_smul_le K hu (D'.localize j) H (D.localize i) c hc
  · apply N.inducedSupport_smul_le H hu (D.localize i) K (D'.localize j) (c : ℂ)⁻¹
    rw [hc, inv_smul_smul₀ (Units.ne_zero c)]

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [Group M] [TopologicalSpace M]
  {T : TwistedSpace G Q.X} {S : TwistedSpace M O.X} (P : ParabolicChart T S)
  [SFinite P.du] [SFinite P.dk] (D : O.PointMeasures) (j : O.Relevant) [SFinite (D.measure j).ν]
  (ω : G →* ℂˣ) (hω : Continuous fun g => (ω g : ℂ)) (unit : ∀ k : P.K, ‖(ω k.val : ℂ)‖ = 1)
  (tests : ∀ f, O.test (P.constantTest ω hω f) = N.onTests (Q.test f))
  (source : ∀ g : O.G, ∃ m, g • j.val = S.conj m j.val)
  (target : ∀ g z, ∃ k : Q.G, T.conj g z = k • z)
  {V : Set Q.X} (sub : V ⊆ Q.π ⁻¹' {N.classes (O.π j.val)})
  (inv : ∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type t} [AddCommGroup E] [Module F E] [TopologicalSpace E] [IsModuleTopology F E]
  [MeasurableSpace E] [BorelSpace E] (R : RadicalOpen P j.val V F E)

include unit tests source target sub inv R

omit [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C] [T2Space Y]
  [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] in
theorem selection_of_radical :
    N.OnInducedOrbits F D j H (H.basicValue '' Q.orbitsIn V) :=
  ⟨inferInstance, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, M, inferInstance, inferInstance, T, S, P,
    inferInstance, inferInstance, ω, hω, V, E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, unit, tests, source, target, sub, inv,
    ⟨R⟩, H.select_invariant inv⟩

theorem support_of_radical :
    ↑(N.inducedSupport H hu (D.localize j)) ⊆ Q.orbitsIn V :=
  (N.detected_basic_iff H hu (D.localize j) _).mp
    ((N.selection_of_radical H P D j ω hω unit tests source target sub inv R).detected hu)

end Unramified.ConstantTermRows
end Langlands.Endoscopy.Weighted

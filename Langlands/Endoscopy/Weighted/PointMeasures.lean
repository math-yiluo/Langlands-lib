import Langlands.Endoscopy.Weighted.InducedOrbitRows
import Langlands.Endoscopy.Weighted.UnitIntegralGraph
import Langlands.Endoscopy.Weighted.DeformationGermsProof
import Langlands.Endoscopy.Weighted.UnitExtension

/-! # Point measures and the original unit deformation -/

noncomputable section
open Filter Topology Classical Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm LogGerm
universe u v s t e m x y z

variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p}

namespace OrbitalGerm.OrbitalSpace

/-- Points whose stabilizer allows a twisted orbital distribution. -/
abbrev Relevant (O : OrbitalSpace A p) := {x : O.X // ∀ g : O.G, g • x = x → O.ω g = 1}

/-- A choice of convergent orbital integrals killing the kernel of the test map. -/
structure PointMeasures (O : OrbitalSpace A p) where
  measure : ∀ i : O.Relevant, OrbitalGerm.OrbitMeasure O i.val
  descends : ∀ i, (measure i).Descends

namespace PointMeasures
variable (M : O.PointMeasures)

def value (i : O.Relevant) : Dist A :=
  ((M.measure i).existsUnique_represents (M.descends i)).exists.choose

theorem represents (i : O.Relevant) : (M.measure i).Represents (M.value i) :=
  ((M.measure i).existsUnique_represents (M.descends i)).exists.choose_spec

theorem hasValues (c : C) : O.HasValues c (Set.range M.value) := by
  intro x _ hx
  let i : O.Relevant := ⟨x, hx⟩
  refine ⟨M.measure i, M.descends i, fun τ hτ => ⟨i, ?_⟩⟩
  exact ((M.measure i).existsUnique_represents (M.descends i)).unique (M.represents i) hτ

variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]

/-- The orbit closure stays in the fiber, so each value lies in the local dual. -/
theorem localize (i : O.Relevant) : M.value i ∈ geometricAt A (classFilter p (O.π i.val)) := by
  have hs := ((M.measure i).support_represents i.property (M.descends i) (M.represents i)).1
  have hsub : closure (MulAction.orbit O.G i.val) ⊆ O.π ⁻¹' {O.π i.val} := by
    apply closure_minimal _ (isClosed_singleton.preimage O.cont)
    rintro _ ⟨g, rfl⟩
    exact O.invariant g i.val
  have hh := (O.fiberSupport (Set.finite_singleton (O.π i.val)) (M.value i)).mpr
    (Distribution.supportedOn_mono hsub hs)
  simpa using hh

theorem span (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) :
    Submodule.span ℂ (Set.range M.value) = geometric A (classFilter p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (le_iSup (fun c => geometricAt A (classFilter p c)) (O.π i.val)) (M.localize i)
  · exact iSup_le fun c => O.geometricAt_le_span (valueCoverage A C p O hu c _ (M.hasValues c))

theorem translated {T : Type*} [TopologicalSpace T] {a : T → OrbitalTranslation A}
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {Z : TwistedSpace G X} (W : OrbitalTranslation.Motion p a Z)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (i : O.Relevant) (r : T) :
    (a r).onDist (M.value i) ∈ Submodule.span ℂ (Set.range M.value) := by
  rw [M.span hu]
  exact (le_iSup (fun c => geometricAt A (classFilter p c)) (W.label r (O.π i.val)))
    ((a r).onDist_local (W.continuous.comp (continuous_const.prodMk continuous_id))
      (W.move r) _ (M.localize i))

end PointMeasures
end OrbitalGerm.OrbitalSpace

namespace Unramified.WeightedDescent
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  (D : WeightedDescent A S) (a : Torus F I → OrbitalTranslation A)

/-- The simultaneous orbital integrals on the first center, with one
unshifted value from the modified integral on that same quotient. -/
def originalPairs (shift : Torus F I → Module.End ℂ (Dist A))
    (H : D.diagram.Ambient) : Set (Dist A) :=
  {γ | let k : Option (D.diagram.Term H) → Torus F I → ℂ
         | none => fun _ => 1
         | some l => (D.coefficient γ (D.diagram.larger H l)).value
       let J : Option (D.diagram.Term H) → Torus F I → ℂ
         | none => fun r => (D.form H).r (shift r γ)
         | some l => fun r => (D.inducedForm H l).r (D.induce (D.diagram.larger H l) (shift r γ))
       (J, (D.form H).r γ) ∈ unitIntegralPairs.{t,m,e,x,y,z} S k}

theorem original_of_pair [CharZero F] (hS : SeparatesConstants F S)
    {shift : Torus F I → Module.End ℂ (Dist A)} {H : D.diagram.Ambient} {γ : Dist A}
    (h : γ ∈ D.originalPairs.{u,v,t,e,m,x,y,z} shift H) :
    D.OriginalOrbits.{u,v,t,e,m,x,y,z} shift γ H := by
  simp only [originalPairs, Set.mem_ofPred_eq] at h
  obtain ⟨hm, hl⟩ := (mem_span_unitIntegralPairs_iff hS).mp (Submodule.subset_span h)
  refine ⟨?_, hl.trans ?_⟩
  · convert hm using 1
    all_goals first | (funext o; cases o <;> rfl) | (congr 2; funext o; cases o <;> rfl)
  · congr 1
    funext r
    simp [deformation, Fintype.sum_option]

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [SemilatticeSup D.diagram.Ambient] [OrderBot D.diagram.Ambient] [Fintype D.diagram.Ambient]
  (P : D.FlatData.{u,v,e}) (M : O.PointMeasures)
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X}

/-- Recover the ordinary unit germ on every geometric distribution from the
two families of orbital integral identities on the chosen point measures. -/
theorem descent_of_points (motion : OrbitalTranslation.Motion p a Z)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (hS : SeparatesConstants F S)
    (hgen : D.generators = Set.range M.value)
    (hpair : ∀ i H, M.value i ∈ D.originalPairs.{u,v,t,e,m,x,y,z} (fun r => (a r).onDist) H)
    (hind : ∀ i H l, P.InducedOrbits.{u,v,t,s,e,m,x,y,z} (fun r => (a r).onDist)
      (M.value i) H (D.diagram.larger H l)) :
    UnitDescent.{u,v,t,e,s,m,x,y,z} (D.form D.top) O S a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion S coordinateRadius (fun r => (D.form D.top).r ((a r).onDist γ)) ((D.form D.top).r γ) := by
  have horb : P.UnitOrbits.{u,v,t,s,e,m,x,y,z} (fun r => (a r).onDist) := by
    unfold FlatData.UnitOrbits
    rw [space, hgen]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ H
      exact D.original_of_pair hS (hpair i H)
    · rintro _ ⟨i, rfl⟩
      exact hind i
    · rintro r _ ⟨i, rfl⟩
      exact M.translated motion hu i r
  refine ⟨⟨hu, D, inferInstance, inferInstance, inferInstance, P, rfl, horb, ?_⟩, ?_⟩
  · rw [hgen]
    exact M.hasValues
  · rw [← M.span hu, ← hgen]
    exact (deformationGerms.{u,v,t,s,e,m,x,y,z} F I S hS A D P _ horb).2.2.2

end Unramified.WeightedDescent
end Langlands.Endoscopy.Weighted

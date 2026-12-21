import Langlands.Endoscopy.GenericIntertwining.RationalLifts
import Langlands.Endoscopy.GenericIntertwining.RootEntries

/-! # Weyl composition in scalar coordinates on rational points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


variable [MeasurableSpace k] [BorelSpace k]

local instance fieldCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

/-- Scalar parametrization of the actual intersection, specifying precisely
which entries test membership in the chosen level. -/
structure EntryChart (C : RootEntries m k) (I : Finset (Root m))
    (a : Lift (datum χ) (datum ψ)) (K : OpenSubgroup Γ) where
  chart : C.Triangular I (complement a)
  level : ∀ x, ((chart.param x : (datum ψ).N) : Γ) ∈ K ↔
    ∀ j : C.Slot I, x j ∈ C.test j.1 j.2

variable {C : RootEntries m k} {I : Finset (Root m)} {V : Type v}
    [AddCommGroup V] [Module ℂ V]

namespace EntryChart

variable (c : EntryChart C I a K)

/-- No extra choice of measure is required on the intersection. -/
def coordinates : Coordinates C.boxes I a K :=
  let _ : MeasurableSpace (complement a) := borel _
  let _ : BorelSpace (complement a) := ⟨rfl⟩
  { measurable := borel _
    borel := ⟨rfl⟩
    measure := c.chart.measure
    haar := c.chart.haar
    param := c.chart.param ∘ C.flatten I
    onto := c.chart.param.surjective.comp (C.flatten I).surjective
    preserves := c.chart.grouped
    box := by
      ext x
      change ((c.chart.param (C.flatten I x) : (datum ψ).N) : Γ) ∈ K ↔
        x ∈ Set.univ.pi (fun r : I => Set.univ.pi (C.test r))
      rw [c.level]
      exact ⟨fun h r _ j _ => h ⟨r,j⟩, fun h p => h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)⟩ }

/-- The smooth weak integral with the product of the scalar entry measures. -/
def Integrates (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π))) : Prop :=
  ∀ (f : (datum χ).sections π) (g : Γ), HasIntegral π (C.volume I)
    (fun x => (datum χ).eval π f (a.rep⁻¹ * ((c.chart.param x : (datum ψ).N) : Γ) * g))
    ((datum ψ).eval (a.act π) (J f) g)

theorem coordinates_iff (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π))) :
    c.coordinates.Integrates π J ↔ c.Integrates π J := by
  let _ : MeasurableSpace (complement a) := borel _
  let _ : BorelSpace (complement a) := ⟨rfl⟩
  apply forall_congr'
  intro f
  apply forall_congr'
  intro g
  exact hasIntegral_map_equiv_iff (ρ := π) c.chart.param.toMeasurableEquiv (C.volume I)
    (fun u : complement a => (datum χ).eval π f (a.rep⁻¹ * ((u : (datum ψ).N) : Γ) * g)) _

end EntryChart

variable {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m}
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment ρ V} {r : Root m}

/-- The Weyl operator identity for scalar products of entry measures. -/
theorem Positions.eq_comp (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K)
    (q : p.Split X) (move : MaximalMove v σ r) (hK : b.rep ∈ K)
    (ca : EntryChart C (inversions v) a K) (cb : EntryChart C {r} b K)
    (cw : EntryChart C (inversions σ) w K)
    (hπ : IsSmooth X.π) (hl : ca.Integrates X.π q.first)
    (hr : cb.Integrates (a.act X.π) q.second) (hX : cw.Integrates X.π X.J) :
    X.J = ((datum ξ).map (p.align X.π)).comp (q.second.comp q.first) :=
  (P.calibrated H L q move hK C.boxes ca.coordinates cb.coordinates cw.coordinates hπ
    ((ca.coordinates_iff _ _).mpr hl) ((cb.coordinates_iff _ _).mpr hr)
    ((cw.coordinates_iff _ _).mpr hX)).eq_comp

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining

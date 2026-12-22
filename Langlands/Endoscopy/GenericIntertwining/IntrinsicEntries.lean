import Langlands.Endoscopy.GenericIntertwining.CrossingDimension

/-! # Scalar integration in counted coordinates for a product of lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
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



open HarmonicAnalysis

variable [MeasurableSpace k]

local instance intrinsicFieldCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

variable {C : CompactModel i} {V : Type v} [AddCommGroup V] [Module ℂ V]

namespace CompactModel.IntegralLift

/-- The analytic integral formula in homogeneous scalar coordinates, without any
indexing of those coordinates by block roots. -/
def Integrates (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) (μ₀ : AdditiveHaarMeasure k)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π))) : Prop :=
  let q := T.countedChart a hχ hψ
  ∀ (f : (datum χ).sections π) (g : Γ),
    HasIntegral π (Measure.pi fun _ : Fin q.n => μ₀.measure)
      (fun x => (datum χ).eval π f (a.rep⁻¹ * ((q.param x : (datum ψ).N) : Γ) * g))
      ((datum ψ).eval (a.act π) (J f) g)

/-- The product of one scalar Haar measure is unaffected by reindexing into root slots. -/
theorem countedEntries_iff (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) (μ₀ : AdditiveHaarMeasure k)
    (n : Root m → ℕ) (I : Finset (Root m)) (hn : ∑ r ∈ I, n r = inversionDimension a)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π))) :
    (T.countedEntries a hχ hψ μ₀ n I hn).Integrates π J ↔ T.Integrates a hχ hψ μ₀ π J := by
  let E := RootEntries.integral μ₀ n
  let q := T.countedChart a hχ hψ
  have hc : Fintype.card (E.Slot I) = Fintype.card (Fin q.n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun r => E.count r)]
    exact hn.trans (counted_inversion a hχ hψ T).choose_spec.symm
  let σ := Fintype.equivOfCardEq hc
  let e := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl k)
  have hp : MeasurePreserving e (E.volume I) (Measure.pi fun _ : Fin q.n => μ₀.measure) :=
    measurePreserving_arrowCongr' (fun _ => μ₀.measure) (fun _ => μ₀.measure) σ
      (MeasurableEquiv.refl k) (fun _ => MeasurePreserving.id _)
  apply forall_congr'
  intro f
  apply forall_congr'
  intro g
  have h := hasIntegral_map_equiv_iff (ρ := π) e (E.volume I)
    (fun x => (datum χ).eval π f (a.rep⁻¹ * ((q.param x : (datum ψ).N) : Γ) * g))
    ((datum ψ).eval (a.act π) (J f) g)
  rw [hp.map_eq] at h
  exact h.symm

end CompactModel.IntegralLift

variable {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ} {p : LiftProduct a b w}
    {X : w.Segment ρ V} {v σ : SignedPermutation m} {r : Root m}
    {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m}

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace k] in
/-- Transport supplies the torus positions needed by the three integrated charts. -/
theorem Positions.torus_data (P : Positions i s t e χ ψ ξ a.rep b.rep) (p : LiftProduct a b w) :
    OnTorus i (moved χ a.rep) ∧ OnTorus i ψ ∧ OnTorus i (moved ψ b.rep) ∧
    OnTorus i ξ ∧ OnTorus i (moved χ w.rep) := by
  have ha : OnTorus i (moved χ a.rep) := ⟨s, P.source⟩
  have hψ : OnTorus i ψ := ⟨t, P.middle⟩
  have he : OnTorus i (moved ξ b.rep⁻¹) := ⟨e, P.target⟩
  have hξ := he.conj P.normalizes
  rw [← moved_mul, mul_inv_cancel] at hξ
  simp only [moved, innerIso_one_hom, Category.comp_id] at hξ
  refine ⟨ha, hψ, hψ.conj P.normalizes, hξ, ?_⟩
  rw [p.rep, moved_mul, moved_levi (χ := χ) p.z.property, moved_mul]
  exact ha.conj P.normalizes

/-- The analytic data of a step with a fixed integral model and a single scalar measure.
There are no choices of a root count or of quotient measures in these data. -/
structure IntegralStep (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure k)
    (q : p.Split X) (v σ : SignedPermutation m) where
  s : cocharacterLattice S
  t : cocharacterLattice S
  e : cocharacterLattice S
  d₀ : BlockWeights m
  d₁ : BlockWeights m
  d₂ : BlockWeights m
  positions : Positions i s t e χ ψ ξ a.rep b.rep
  pairings : BlockPairings i s t e d₀ d₁ d₂ v σ
  mem : b.rep ∈ C.K
  smooth : IsSmooth X.π
  left : T.Integrates a (positions.torus_data p).1 (positions.torus_data p).2.1 μ₀ X.π q.first
  right : T.Integrates b (positions.torus_data p).2.2.1 (positions.torus_data p).2.2.2.1
    μ₀ (a.act X.π) q.second
  total : T.Integrates w (positions.torus_data p).2.2.2.2 (positions.torus_data p).2.2.2.1 μ₀ X.π X.J

namespace IntegralStep

variable {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k} {q : p.Split X}
    (A : IntegralStep T μ₀ q v σ)

include A in
theorem dimension (move : MaximalMove v σ r) :
    inversionDimension w = inversionDimension a + inversionDimension b :=
  A.positions.dimension A.pairings C.level.torus.isSplitSubtorus.1 p move

/-- Reindex the three integrals together. The total count follows from the first
two counts and the weight-space calculation for the move. -/
def entryStep (A : IntegralStep T μ₀ q v σ) (move : MaximalMove v σ r)
    (n : Root m → ℕ) (ha : ∑ j ∈ inversions v, n j = inversionDimension a)
    (hb : n r = inversionDimension b) : EntryStep i C.K (RootEntries.integral μ₀ n) q v σ r := by
  have hb' : ∑ j ∈ ({r} : Finset (Root m)), n j = inversionDimension b := by simpa using hb
  have hw : ∑ j ∈ inversions σ, n j = inversionDimension w := by
    rw [move.inversions_eq.1, Finset.sum_insert move.inversions_eq.2, ha, hb, add_comm, A.dimension move]
  have h := A.positions.torus_data p
  exact ⟨A.s, A.t, A.e, A.d₀, A.d₁, A.d₂, A.positions, A.pairings, A.mem,
    T.countedEntries a h.1 h.2.1 μ₀ n _ ha, T.countedEntries b h.2.2.1 h.2.2.2.1 μ₀ n _ hb',
    T.countedEntries w h.2.2.2.2 h.2.2.2.1 μ₀ n _ hw, A.smooth,
    (T.countedEntries_iff _ _ _ _ _ _ _ _ _).mpr A.left,
    (T.countedEntries_iff _ _ _ _ _ _ _ _ _).mpr A.right,
    (T.countedEntries_iff _ _ _ _ _ _ _ _ _).mpr A.total⟩

end IntegralStep
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining

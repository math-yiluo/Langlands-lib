import Langlands.Endoscopy.GenericIntertwining.IntrinsicEntries
import Langlands.Endoscopy.GenericIntertwining.RationalApplication

/-! # From homogeneous scalar integrals to the Whittaker comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v z

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

open HarmonicAnalysis
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096


attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

attribute [local instance] pointCountable pointMeasurable pointBorel

section Steps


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


variable [MeasurableSpace k]
variable {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ} {V : Type v}
    [AddCommGroup V] [Module ℂ V] {p : LiftProduct a b w} {X : w.Segment ρ V}
    {v σ : SignedPermutation m} {r : Root m}

variable {C : CompactModel i}

/-- A chain with the integral formulas in the chosen homogeneous coordinates.
The scalar counts of the roots are constructed from the chain. -/
inductive IntegralChain (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure k) (c : Root m → ℂ)
    (ρ : U →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V] :
    ∀ {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)},
      SignedPermutation m → w.Segment ρ V → Prop where
  | single {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)}
      {σ : SignedPermutation m} {r : Root m} {X : w.Segment ρ V}
      (move : MaximalMove (initial m) σ r) (step : MaximalInput X (c r)) : IntegralChain T μ₀ c ρ V σ X
  | snoc {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
      {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
      {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w} {X : w.Segment ρ V}
      {v σ : SignedPermutation m} {r : Root m} (q : p.Split X) (move : MaximalMove v σ r)
      (chart : IntegralStep T μ₀ q v σ) (previous : IntegralChain T μ₀ c ρ V v q.left)
      (step : MaximalInput q.right (c r)) : IntegralChain T μ₀ c ρ V σ X

variable {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k} {c : Root m → ℂ}

/-- The counts work simultaneously for every earlier step. A later assignment
on labels outside the current inversion set leaves the whole chain valid. -/
theorem IntegralChain.counts (path : IntegralChain T μ₀ c ρ V σ X) :
    ∃ n : Root m → ℕ, (∑ j ∈ inversions σ, n j) = inversionDimension w ∧
      ∀ n' : Root m → ℕ, (∀ j ∈ inversions σ, n' j = n j) →
        Chain i C.K (RootEntries.integral μ₀ n') c ρ V σ X := by
  induction path with
  | @single ξ w σ r X move step =>
    refine ⟨fun _ => inversionDimension w, ?_, fun _ _ => .single move step⟩
    rw [move.inversions_eq.1, Finset.sum_insert move.inversions_eq.2, inversions_initial,
      Finset.sum_empty, add_zero]
  | @snoc ψ ξ a b w p X v σ r q move A _ step ih =>
    obtain ⟨n, hsum, hchain⟩ := ih
    let n₁ := Function.update n r (inversionDimension b)
    have hr : n₁ r = inversionDimension b := Function.update_self _ _ _
    have hold : ∀ j ∈ inversions v, n₁ j = n j := by
      intro j hj
      exact Function.update_of_ne (fun h : j = r => move.inversions_eq.2 (h ▸ hj)) _ _
    refine ⟨n₁, ?_, ?_⟩
    · rw [move.inversions_eq.1, Finset.sum_insert move.inversions_eq.2,
        Finset.sum_congr rfl hold, hsum, hr, add_comm, A.dimension move]
    · intro n' hn'
      rw [move.inversions_eq.1] at hn'
      have hprev : ∀ j ∈ inversions v, n' j = n j := fun j hj =>
        (hn' j (Finset.mem_insert_of_mem hj)).trans (hold j hj)
      have hnew := (hn' r (Finset.mem_insert_self _ _)).trans hr
      exact .snoc q move (A.entryStep move n' ((Finset.sum_congr rfl hprev).trans hsum) hnew)
        (hchain n' hprev) step

/-- Obtain one family of entry measures across the entire product. -/
theorem IntegralChain.entries (path : IntegralChain T μ₀ c ρ V σ X) :
    ∃ n : Root m → ℕ, Chain i C.K (RootEntries.integral μ₀ n) c ρ V σ X := by
  obtain ⟨n, _, h⟩ := path.counts
  exact ⟨n, h n fun _ _ => rfl⟩

variable [BorelSpace k]

/-- The Whittaker coefficient at a convergence point, with no count hypothesis. -/
theorem IntegralChain.coefficient (path : IntegralChain T μ₀ c ρ V σ X) :
    X.Coefficient (∏ j ∈ inversions σ, c j) := by
  obtain ⟨_, h⟩ := path.entries
  exact h.coefficient C.level

end Steps

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)} {V : Type z} [AddCommGroup V] [Module ℂ V]
    {σ : SignedPermutation m}

open PairAssembly

variable {x : PairAssembly.{u,v} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {J R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}

variable {C : CompactModel i} {T : C.IntegralLift}

/-- The analytic input on the punctured line with the self-dual scalar measure
and a fixed common model for all nonempty chains. -/
def IntegralChamber (T : C.IntegralLift) (x : PairAssembly.{u,v} F E m) (d : Direction m)
    (σ : SignedPermutation m) (g : Root m → List ShahidiGrade) (y : w.LineEvaluations π J R)
    (s : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] s,
    let X : w.Segment y.χ V := ⟨π z, J z, y.Ω z, y.Ωw z⟩
    (σ = initial m ∧ X.Carried) ∨ IntegralChain T x.μ.val
      (fun r => (x.line d r).shahidi x.lam (g r) (slope d r) z) y.χ V σ X

theorem IntegralChamber.chamber {y : w.LineEvaluations π J R}
    (h : IntegralChamber T x d σ g y s) : Chamber i C.K x d σ g y s := by
  filter_upwards [h] with z hz
  rcases hz with empty | path
  · exact Or.inl empty
  · obtain ⟨n, hn⟩ := path.entries
    exact Or.inr ⟨RootEntries.integral x.μ.val n, rfl, hn⟩

/-- Normalized preservation follows by the chamber comparison and continuation. -/
theorem IntegralChamber.whittaker (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : IntegralChamber T x d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) :=
  hr.chamber.whittaker C.level hA h hl he y hs hg hn

/-- Apply the same construction after extracting the exceptional conjugator.
The scalar at the original parameter is kept through the translation. -/
theorem IntegralChamber.exceptional (ε : Conjugator (datum χ) (datum ξ)) (w : Lift (datum χ) (datum χ)) (π : ℂ → Representation ℂ (datum χ).M V)
    {J R : ∀ z, ((datum ξ).ind (ε.toLift.act (π z))).IntertwiningMap
      ((datum χ).ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ y.K) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : IntegralChamber T x d σ g y s)
    {B : ArthurLine (InversionField F E)} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum ξ).sections (ε.toLift.act (π z)),
      R z f = (B.scalar x.lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (y.Ω 0)
      (ε.target w (π 0) (y.Ωw 0)) :=
  hr.chamber.exceptional C.level ε w π hA h hl he y hε hs hg hb h₀ h₁ h₂ hn

end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining

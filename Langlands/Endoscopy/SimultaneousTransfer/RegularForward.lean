import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer
import Langlands.Endoscopy.SimultaneousTransfer.FullTrack
import Langlands.Endoscopy.SimultaneousTransfer.StableRange
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {T : Type z} [TopologicalSpace T]
  {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y) (a : T)

/-- A varying auxiliary row with a locally enumerated matching fiber. -/
structure BranchData where
  point : T → A.N.rows Y.E
  continuous : ContinuousAt (fun t => (point t).val) a
  R : ∀ d : A.N.rows Y.E, A.N.Representatives Y.E d.val
  track : ↥(R (point a)).reps → T → Regular X.α
  center : ∀ j, track j a = j.val
  enumerate : ∀ᶠ t in 𝓝 a, ∃ e : ↥(R (point a)).reps ≃ ↥(R (point t)).reps,
    ∀ j, (e j).val = track j t
  factors : ∀ j, ∀ᶠ t in 𝓝 a,
    A.N.extend Y.E A.A.Δ (point t).val (track j t).val =
      A.N.extend Y.E A.A.Δ (point a).val j.val.val

/-- A matching branch with locally constant source integrals. -/
structure Branch extends A.BranchData a where
  orbital : ∀ j (f : SchwartzBruhat (rationalPoints X.G)), ∀ᶠ t in 𝓝 a,
    X.D.fullIntegral (track j t) f = X.D.fullIntegral (track j a) f

/-- Realize the orbital condition by a proper family for each source representative. -/
def BranchData.ofFullTrack {A : LocalMatching X Y} {a : T} [LocallyCompactSpace T]
    (B : A.BranchData a) (P : ∀ j, X.D.FullTrack (B.track j) a) : A.Branch a where
  toBranchData := B
  orbital j f := (P j).constant f

variable {A a} [CharZero F]

/-- Any finite set of matching equations can be solved without sections or
local constancy. -/
theorem finite_matches (cov : MatchingCovarianceStatement.{u}) {I : Type v} [Finite I]
    (p : I → A.N.rows Y.E) (f : X.tests.Test) :
    ∃ g : Y.tests.Test, ∀ i, Y.tests.orbital (p i).val g = A.rows.row (p i) f := by
  apply (Y.S.finite_range Y.coherent Y.s (fun i => (p i).val)
    (fun i => A.rows.row (p i) f)).mpr
  intro i j c h
  exact DFunLike.congr_fun (cov orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
    A.measures X.d Y.s (fun d => NormData.consistent (A.reps d))
    (fun d => NormData.consistent (A.reps d)) (p i) (p j) c h) f

theorem transport (cov : MatchingCovarianceStatement.{u}) (p q : A.N.rows Y.E)
    (c : rationalPoints Y.E.C.toGrp) (h : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) q.val.val)
    (f : X.tests.Test) (g : Y.tests.Test) (hp : Y.tests.orbital p.val g = A.rows.row p f) :
    Y.tests.orbital q.val g = A.rows.row q f := by
  have ht : Y.tests.orbital q.val g = ((Y.S.χ c)⁻¹ : ℂˣ).val * Y.tests.orbital p.val g :=
    DFunLike.congr_fun (stableCovariance Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.s p.val q.val c h
      (Y.S.representatives p.val) (Y.S.representatives q.val)) g
  have hs : A.rows.row q f = ((Y.S.χ c)⁻¹ : ℂˣ).val * A.rows.row p f :=
    DFunLike.congr_fun (cov orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
      A.measures X.d Y.s (fun d => NormData.consistent (A.reps d))
      (fun d => NormData.consistent (A.reps d)) p q c h) f
  exact ht.trans ((congrArg (((Y.S.χ c)⁻¹ : ℂˣ).val * ·) hp).trans hs.symm)

namespace Branch
variable (B : A.Branch a) (cov : MatchingCovarianceStatement.{u}) (sums : MatchingSumStatement.{u})

include cov sums in
theorem formula (t : T) (f : SchwartzBruhat (rationalPoints X.G)) :
    A.rows.row (B.point t) f = A.N.twistRoot * ∑ j : ↥(B.R (B.point t)).reps,
      A.N.extend Y.E A.A.Δ (B.point t).val j.val.val * X.D.fullIntegral j.val f := by
  let p := B.point t
  have h : geometricConjugate Y.φ (Y.E.includeCenter 1 * p.val.val) p.val.val := by
    rw [map_one, one_mul]
    exact ⟨1, twistedSpace_conj_one _ _⟩
  have he := cov orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A A.measures
    X.d Y.s B.R (fun d => NormData.consistent (A.reps d)) p p 1 h
  simp only [map_one, inv_one, Units.val_one, one_smul] at he
  refine (DFunLike.congr_fun he f).trans ?_
  have hv := (sums orbitalCharacter centralizerIndex X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S
    A.A A.measures X.d Y.s B.R p f).2.2
  rw [← Finset.sum_attach] at hv
  exact hv

include cov sums in
theorem constant (f : SchwartzBruhat (rationalPoints X.G)) :
    ∀ᶠ t in 𝓝 a, A.rows.row (B.point t) f = A.rows.row (B.point a) f := by
  filter_upwards [B.enumerate, eventually_all.mpr B.factors,
    eventually_all.mpr (fun j => B.orbital j f)] with t ht hd ho
  obtain ⟨e, he⟩ := ht
  rw [B.formula cov sums, B.formula cov sums]
  apply congrArg (A.N.twistRoot * ·)
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [he j, hd j, ho j, B.center j]

end Branch

namespace Parameters
variable (C : A.Parameters T) (a : T)

/-- A finite cover of nearby rows up to stable conjugacy and change of lift. -/
structure RegularCover where
  I : Type v
  [finite : Fintype I]
  branch : I → A.Branch a
  cover : ∀ᶠ t in 𝓝 a, ∀ p : A.N.rows Y.E, C.value p = t →
    ∃ i c, geometricConjugate Y.φ (Y.E.includeCenter c * ((branch i).point t).val.val) p.val.val

attribute [instance] RegularCover.finite

variable {C a}

def RegularCover.center (U : C.RegularCover.{u,v,z} a) (f : X.tests.Test) : U.I → ℂ :=
  fun i => A.rows.row ((U.branch i).point a) f

theorem RegularCover.solve (U : C.RegularCover.{u,v,z} a) (cov : MatchingCovarianceStatement.{u})
    (sums : MatchingSumStatement.{u}) (loc : StableLocalStatement.{u}) (f : X.tests.Test) :
    ∃ V : Set T, a ∈ V ∧ IsOpen V ∧ ∃ g : Y.tests.Test,
      ∀ p : A.N.rows Y.E, C.value p ∈ V → Y.tests.orbital p.val g = A.rows.row p f := by
  obtain ⟨g, hg⟩ := finite_matches cov (fun i => (U.branch i).point a) f
  have agree (i : U.I) : ∀ᶠ t in 𝓝 a,
      Y.tests.orbital ((U.branch i).point t).val g = A.rows.row ((U.branch i).point t) f := by
    have lc := loc Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
    have h := (U.branch i).continuous.tendsto.eventually (lc.eventually_eq ((U.branch i).point a).val)
    filter_upwards [h, (U.branch i).constant cov sums f] with t ht hs
    exact ht.trans ((hg i).trans hs.symm)
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp (U.cover.and (eventually_all.mpr agree))
  refine ⟨V, ha, ho, g, fun p hp => ?_⟩
  obtain ⟨i, c, hc⟩ := (hV hp).1 p rfl
  exact transport cov _ _ c hc f g ((hV hp).2 i)

/-- A compact space of auxiliary lifts covering nearby rows. Only the fiber
over the center needs finitely many classes up to change of lift. -/
structure CompactCover (C : A.Parameters T) (a : T) where
  [hausdorff : T2Space T]
  W : Type u
  [topology : TopologicalSpace W]
  [compact : CompactSpace W]
  point : W → A.N.rows Y.E
  continuous : Continuous (fun w => C.value (point w))
  reps : Finset (A.N.rows Y.E)
  center : ∀ w, C.value (point w) = a → ∃ r ∈ reps, ∃ c,
    geometricConjugate Y.φ (Y.E.includeCenter c * r.val.val) (point w).val.val
  branch : ∀ w, C.value (point w) = a → ∃ B : A.Branch w, B.point = point
  cover : ∀ᶠ t in 𝓝 a, ∀ p : A.N.rows Y.E, C.value p = t →
    ∃ w c, C.value (point w) = t ∧
      geometricConjugate Y.φ (Y.E.includeCenter c * (point w).val.val) p.val.val

attribute [instance] CompactCover.topology CompactCover.compact

theorem CompactCover.solve (U : C.CompactCover a) (cov : MatchingCovarianceStatement.{u})
    (sums : MatchingSumStatement.{u}) (loc : StableLocalStatement.{u}) (f : X.tests.Test) :
    ∃ V : Set T, a ∈ V ∧ IsOpen V ∧ ∃ g : Y.tests.Test,
      ∀ p : A.N.rows Y.E, C.value p ∈ V → Y.tests.orbital p.val g = A.rows.row p f := by
  let := U.hausdorff
  obtain ⟨g, hg⟩ := finite_matches (A := A) cov (fun i : ↥U.reps => i.val) f
  let G := {w : U.W | Y.tests.orbital (U.point w).val g = A.rows.row (U.point w) f}
  let π := fun w => C.value (U.point w)
  have good (w) (hw : π w = a) : w ∈ interior G := by
    obtain ⟨r, hr, c, hc⟩ := U.center w hw
    have h := transport cov r (U.point w) c hc f g (hg ⟨r, hr⟩)
    obtain ⟨B, hb⟩ := U.branch w hw
    have cont := B.continuous
    have cn := B.constant cov sums f
    rw [hb] at cont cn
    have lc := loc Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cn, cont.tendsto.eventually (lc.eventually_eq (U.point w).val)]
      with v hv he
    exact he.trans (h.trans hv.symm)
  have closed : IsClosed (π '' (interior G)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image U.continuous).isClosed
  have avoid : a ∈ (π '' (interior G)ᶜ)ᶜ := by
    rintro ⟨w, hw, ha⟩
    exact hw (good w ha)
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp
    (U.cover.and (closed.isOpen_compl.mem_nhds avoid))
  refine ⟨V, ha, ho, g, fun p hp => ?_⟩
  obtain ⟨w, c, hw, hc⟩ := (hV hp).1 p rfl
  have hi : w ∈ interior G := by
    by_contra hn
    exact (hV hp).2 ⟨w, hn, hw⟩
  have hwG : w ∈ G := interior_subset hi
  exact transport cov _ _ c hc f g hwG

end Parameters
end Langlands.Endoscopy.SimultaneousTransfer.LocalMatching

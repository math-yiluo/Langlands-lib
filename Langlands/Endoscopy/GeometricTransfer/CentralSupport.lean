import Langlands.Endoscopy.GeometricTransfer.CentralCompatibility
import Langlands.Endoscopy.GeometricTransfer.SemisimpleDecomposition

/-! # Central translation over prescribed semisimple sets -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.GeometricTransfer.CentralTranslation

open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer HaarLine Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances
open private projectedAdjoint from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

universe u v t
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Translate a set in the rational chart. -/
def move (a : rationalPoints G) (O : Set (rationalPoints G)) := (fun p => a * p) '' O

theorem move_inv (a : rationalPoints G) (O : Set (rationalPoints G)) :
    move a⁻¹ (move a O) = O := by
  unfold move
  rw [image_image]
  simp

private theorem conj_mul {α : G ≅ G} {a : rationalPoints G}
    (ha : ∀ g, Commute a g) (g x : rationalPoints G) :
    (rationalTwist α).conj g (a * x) = a * (rationalTwist α).conj g x := by
  change g⁻¹ * (a * x) * rationalPoints.map α.hom g = a * (g⁻¹ * x * rationalPoints.map α.hom g)
  rw [← mul_assoc g⁻¹, ← (ha g⁻¹).eq, mul_assoc a, mul_assoc a]

private theorem finite_move {α : G ≅ G} {a : rationalPoints G} (ha : ∀ g, Commute a g)
    {O : Set (rationalPoints G)} (h : FiniteOrbits (rationalTwist α) O) :
    FiniteOrbits (rationalTwist α) (move a O) := by
  obtain ⟨R, hr, hc⟩ := h
  refine ⟨move a R, hr.image _, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, h, g, hg, he⟩ := hc y hy
  exact ⟨_, ⟨r, h, rfl⟩, g, hg, by rw [conj_mul ha, he]⟩

private theorem move_over {α : G ≅ G} {a : rationalPoints G} (ha : ∀ g, Commute a g)
    (he : ∀ s, adjointAt α (a * s) = adjointAt α s) (O : Set (rationalPoints G)) :
    move a (overSemisimple α O) ⊆ overSemisimple α (move a O) := by
  rintro _ ⟨_, ⟨s, hs, hss, v, hv, hu, rfl⟩, rfl⟩
  refine ⟨a * s, ⟨s, hs, rfl⟩, ?_, v, ?_, hu, ?_⟩
  · unfold TwistedSemisimple
    rw [he]
    exact hss
  · change (rationalTwist α).conj v (a * s) = a * s
    change (rationalTwist α).conj v s = s at hv
    rw [conj_mul ha, hv]
  · change v * (a * s) = a * (v * s)
    rw [← mul_assoc, ← (ha v).eq, mul_assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X : SourceSpace F} {Y : StableSpace F} {z : centralPoints X.G} (w : centralPoints Y.J)
  {O : Set (rationalPoints X.G)} {N : Set (rationalPoints Y.H)}

private theorem source_set (hz : Measures X z) {d : Dist X.tests}
    (hd : d ∈ onSet (A := X.tests) (schwartzBruhatSubmodule (rationalPoints X.G)).subtype id O) :
    (invariantMap hz).dualMap d ∈ onSet (A := X.tests)
      (schwartzBruhatSubmodule (rationalPoints X.G)).subtype id (move z.val O) := by
  intro f hf
  exact hd (source X z f) (fun p hp => hf _ ⟨p, hp, rfl⟩)

theorem source_mem (hz : Measures X z) {d : Dist X.tests} (hd : d ∈ sourceOver X O) :
    (invariantMap hz).dualMap d ∈ sourceOver X (move z.val O) := by
  have hc := SimultaneousTransfer.commute_of_mem_center z.property
  obtain ⟨R, hr, hR⟩ := hd.1
  exact ⟨⟨_, finite_move hc hr, source_set hz hR⟩,
    onSet_mono _ _ (move_over hc (adjointAt_mul_of_mem_center X.α z.property) O)
      (source_set hz hd.2)⟩

def sourcePush (hz : Measures X z) (O : Set (rationalPoints X.G)) :
    sourceOver X O →ₗ[ℂ] sourceOver X (move z.val O) :=
  (invariantMap hz).dualMap.restrict (fun _ hd => source_mem hz hd)

variable [CharZero F]

private theorem stable_set {d : Dist Y.tests}
    (hd : d ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype Y.E.project N) :
    (stableMap Y w).dualMap d ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype
      Y.E.project (move (Y.E.project w.val) N) := by
  intro f hf
  exact hd (stable Y w f) (fun p hp => hf (w.val * p) ⟨_, hp, (map_mul Y.E.project _ _).symm⟩)

theorem stable_mem {d : Dist Y.tests} (hd : d ∈ stableOver Y N) :
    (stableMap Y w).dualMap d ∈ stableOver Y (move (Y.E.project w.val) N) := by
  have hc (g : rationalPoints Y.H) : Commute (Y.E.project w.val) g := by
    obtain ⟨x, rfl⟩ := Y.S.action.surjective g
    exact (SimultaneousTransfer.commute_of_mem_center w.property x).map Y.E.project
  have he (s : rationalPoints Y.H) : adjointAt Y.θ (Y.E.project w.val * s) = adjointAt Y.θ s := by
    obtain ⟨x, rfl⟩ := Y.S.action.surjective s
    rw [← map_mul]
    exact projectedAdjoint Y.E (adjointAt_mul_of_mem_center Y.φ w.property x)
  obtain ⟨R, hr, hR⟩ := hd.1
  exact ⟨⟨_, finite_move hc hr, stable_set w hR⟩,
    onSet_mono _ _ (move_over hc he N) (stable_set w hd.2)⟩

def stablePush (N : Set (rationalPoints Y.H)) :
    stableOver Y N →ₗ[ℂ] stableOver Y (move (Y.E.project w.val) N) :=
  (stableMap Y w).dualMap.restrict (fun _ hd => stable_mem w hd)

theorem stablePush_surjective (N : Set (rationalPoints Y.H)) :
    Function.Surjective (stablePush w N) := by
  intro d
  have h := stable_mem w⁻¹ d.property
  rw [Subgroup.coe_inv, map_inv, move_inv] at h
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  apply LinearMap.ext
  intro x
  change d.val (stableMap Y w⁻¹ (stableMap Y w x)) = d.val x
  apply congrArg d.val
  apply (orbitalQuotient Y.tests).2
  intro p
  erw [stable_eval, stable_eval]
  have hp : regular Y.φ w (regular Y.φ w⁻¹ p) = p := Subtype.ext (mul_inv_cancel_left w.val p.val)
  rw [hp]

/-- Descent of the individual transpose over the prescribed sets. -/
def Carries (L : X.tests.Q →ₗ[ℂ] Y.tests.Q) (N : Set (rationalPoints Y.H))
    (O : Set (rationalPoints X.G)) : Prop := ∀ d ∈ stableOver Y N, L.dualMap d ∈ sourceOver X O

variable {L : X.tests.Q →ₗ[ℂ] Y.tests.Q}

def Carries.restrict (hL : Carries (X := X) (Y := Y) L N O) :
    stableOver Y N →ₗ[ℂ] sourceOver X O := L.dualMap.restrict hL

namespace Compatible
variable {w} {A : LocalMatching X Y} (h : Compatible A z w) (hz : Measures X z)
    (hd : A.rows.Determines) (hl : A.rows.IsTransfer L)
    (hL : Carries (X := X) (Y := Y) L N O)

include h hz hd hl hL in
theorem carries : Carries (X := X) (Y := Y) L (move (Y.E.project w.val) N) (move z.val O) := by
  intro d hδ
  obtain ⟨b, he⟩ := stablePush_surjective w N ⟨d, hδ⟩
  have e : (stableMap Y w).dualMap b.val = d := congrArg Subtype.val he
  rw [← e, h.transpose hz hd hl]
  exact Submodule.smul_mem _ _ (source_mem hz (hL _ b.property))

theorem supported (d : stableOver Y N) :
    (h.carries hz hd hl hL).restrict (stablePush w N d) =
      (h.scalar : ℂ) • sourcePush hz O (hL.restrict d) :=
  Subtype.ext (h.transpose hz hd hl d.val)

theorem measured (d : stableOver Y N ⊗[ℂ] DualMes (rationalPoints Y.H)) :
    withDualMes X.D.dg Y.S.dg (h.carries hz hd hl hL).restrict
      (withDualMes Y.S.dg Y.S.dg (stablePush w N) d) =
    (h.scalar : ℂ) • withDualMes X.D.dg X.D.dg (sourcePush hz O)
      (withDualMes X.D.dg Y.S.dg hL.restrict d) := by
  apply (distCoord X.D.dg (sourceOver X (move z.val O))).injective
  rw [withDualMes_coord, withDualMes_coord, map_smul, withDualMes_coord, withDualMes_coord,
    h.supported hz hd hl hL]

end Compatible

/-- A simultaneous transfer component carries the prescribed support when
 the semisimple sets are realized as fibres of the given parameters. -/
theorem carries_of_realizes {Z : LocalFamily.{u,v} F} {T : Type t} [TopologicalSpace T]
    [ZeroDimensionalSpace T] [T2Space T] {P : Z.GeometricParameters T} {S : Set T}
    {B : Z.SemisimpleSets} (h : B.Realizes P S) (laws : DescentLaws.{u}) (hS : S.Finite)
    {M : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}
    (hM : (Z.diagram laws).Transfers (Z.rows laws) M) (e : Z.Ell) :
    Carries (X := Z.X) (Y := Z.upper e) ((LinearMap.proj e).comp M)
      (B.stable (Z.top e)) B.source := by
  intro d hd
  have hs : d ∈ (P.chart.stableCuts e).supported S := by
    apply (show stableOver (Z.upper e) (B.stable (Z.top e)) ≤ (P.chart.stableCuts e).supported S
      from le_of_eq (h.stable_eq (Z.top e)))
    exact hd
  rw [h.source_eq]
  exact (P.chart.sourceCuts.transpose (P.chart.stableCuts e) hS _
    (P.chart.transfer_respects laws hM e) ⟨d, hs⟩).property

end Langlands.Endoscopy.GeometricTransfer.CentralTranslation

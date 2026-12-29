import Langlands.Stabilization.Local.TwistedInvariant
import Langlands.Stabilization.Local.TwistedGeometricProof
import Langlands.Stabilization.Local.Weighted.HeightRecursionProof

/-! # Construction of the ordinary row and its compact link -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

namespace OrdinaryMaps

private def proper (H : PointLaws D S) (g : N) (y : H.Y g) (k : N) :
    (G g).tests.Test →ₗ[ℂ] (G k).tests.Test :=
  if k < g then H.q g y k else 0

variable (A : OrdinaryMaps H) (P : PointMeasures D)

omit [CharZero F] in
private theorem remove_diagonal (l g : N) (y : H.Y g) (f : (G g).tests.Test) :
    A.lower l g (H.δ g y f) =
      (sourceChart (G l)).ofCompact ((G l).tests.classOf (proper H g y l f)) +
        ∑ k, A.lower l k (proper H g y k f) := by
  have he : A.lower l g (H.δ g y f) = A.φ l g (H.δ g y f) := by
    unfold lower
    split
    · subst l
      rw [LinearMap.zero_apply, (A.conjugation g g y f).1]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [A.off g k (not_le_of_gt (Finset.mem_filter.mp hk).2), LinearMap.zero_apply]
    · rfl
  rw [he, (A.conjugation l g y f).1, Finset.sum_filter]
  calc
    _ = ∑ k, ((if k = l then A.φ l l (proper H g y l f) else 0) +
        A.lower l k (proper H g y k f)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k = l
      · subst k
        by_cases hl : l < g <;> simp [proper, lower, hl]
      · by_cases hk : k < g <;> simp [proper, lower, h, Ne.symm h, hk]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [A.diagonal]

private theorem generator_eq (h : P.Presentation) (H : PointLaws D S) (p : rationalPoints M.G)
    (g : N) : P.weighted g (P.generator p) = D.form p g := by
  simpa only [PointMeasures.combine, Finsupp.linearCombination_single, one_smul] using
    ((twistedGeometric P).2 h S H).1 g (Finsupp.single p 1)

private theorem weighted_conj (h : P.Presentation) :
    WeightedConjugation (fun i => chart (G i)) P.weighted A.lower H.δ (proper H) := by
  refine ⟨?_, H.density, ?_⟩
  · intro l g hn
    change A.lower l g = 0
    by_cases he : l = g
    · simp [lower, he]
    · rw [lower, ite_eq_right he, A.off l g (fun hle => hn (lt_of_le_of_ne hle he))]
  intro g y
  refine ⟨fun k hk => ite_eq_right hk, ?_, fun l => A.remove_diagonal l g y⟩
  intro d f
  let B := (P.weighted g).flip (H.δ g y f) - ∑ k, (P.weighted k).flip (proper H g y k f)
  obtain ⟨O, ho⟩ := d.property
  have hz : d ∈ LinearMap.ker B := by
    refine (Submodule.span_le.mpr ?_) (h.1 d O ho)
    rintro _ ⟨p, _, rfl⟩
    apply LinearMap.mem_ker.mpr
    unfold B
    rw [LinearMap.sub_apply, LinearMap.sum_apply]
    apply sub_eq_zero.mpr
    simp only [LinearMap.flip_apply, generator_eq P h H, (twistedRecursion D S H).1]
    rw [(H.conjugation g y f).1 p, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < g
    · simp only [proper, ite_eq_left hk]
    · rw [proper, ite_eq_right hk, ite_eq_right hk]
      change 0 = D.value p k 0
      rw [← (twistedRecursion D S H).1, map_zero]
  have ha := LinearMap.mem_ker.mp hz
  unfold B at ha
  rw [LinearMap.sub_apply, LinearMap.sum_apply] at ha
  exact sub_eq_zero.mp ha

omit [CharZero F] in
private theorem expansion {I} (hi : A.IsInvariant P I) (d : sourceGeom M) (g : N)
    (f : (G g).tests.Test) :
    P.weighted g d f = ∑ l ∈ Finset.univ.filter (· ≤ g), I l d (A.φ l g f) := by
  rw [Finset.sum_filter]
  have hv := (hi g).2 d f
  calc
    _ = I g d (A.φ g g f) + ∑ l, I l d (A.lower l g f) := by
      rw [A.diagonal]
      exact (eq_sub_iff_add_eq.mp hv).symm
    _ = ∑ l, ((if l = g then I g d (A.φ g g f) else 0) + I l d (A.lower l g f)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases he : l = g
      · subst l
        simp [lower]
      · by_cases hl : l ≤ g
        · simp [lower, he, hl]
        · simp [lower, he, hl, A.off l g hl]

private theorem point_height (h : P.Presentation) (H : PointLaws D S)
    (p : rationalPoints M.G) (g : N) (f : (G g).tests.Test) (b : HeightImage (G g).α → ℂ) :
    P.weighted g (P.generator p) ((twistedHeight (G g).α).compactCut b f) =
      b (imageHeight L p g) * P.weighted g (P.generator p) f := by
  obtain ⟨J, ⟨hj, hb⟩, _⟩ :=
    ((twistedSingular.{w} (L g)).1 (D.A p g) (D.Q p g)).2 (D.converges p g)
  have eq (u : (G g).tests.Test) : P.weighted g (P.generator p) u = J u :=
    (LinearMap.congr_fun (generator_eq P h H p g) u).trans
      (((twistedRecursion D S H).1 p g u).trans (hj u).symm)
  exact (eq _).trans ((hb b f).trans (congrArg (b (imageHeight L p g) * ·) (eq f).symm))

set_option maxHeartbeats 1200000 in
private theorem at_point (h : P.Presentation) (p : rationalPoints M.G) :
    ∃ I, A.IsInvariant P I ∧ (∀ I', A.IsInvariant P I' → I' = I) ∧
      ∀ g x, I g (P.generator p) x =
        I g (P.generator p) ((sourceChart (G g)).ofCompact
          ((sourceChart (G g)).component (imageHeight L p g) x)) := by
  let r (d : sourceGeom M) : rationalPoints M.G :=
    if P.generator p = d then p else Function.invFun P.generator d
  have hr (d) (hd : d ∈ Set.range P.generator) : P.generator (r d) = d := by
    unfold r
    split
    · assumption
    · exact Function.invFun_eq hd
  let ht (g : N) (d : sourceGeom M) := imageHeight L (r d) g
  have hh : WeightedHeights (fun i => chart (G i)) P.weighted A.lower
      (Set.range P.generator) ht H.project := by
    refine ⟨top_unique ?_, ?_, ?_⟩
    · intro d _
      obtain ⟨O, ho⟩ := d.property
      exact Submodule.span_mono (Set.image_subset_range P.generator (closure O)) (h.1 d O ho)
    · intro g d hd f b
      have hv := point_height P h H (r d) g f b
      rw [hr d hd] at hv
      exact hv
    · intro l g hl
      refine ⟨?_, fun d _ => H.heights l g hl (r d)⟩
      rw [lower, ite_eq_right (ne_of_lt hl)]
      exact A.cut l g hl
  obtain ⟨I, hi, hu, hc⟩ := heightRecursionLaws (fun i => chart (G i)) P.weighted
    A.lower H.δ (proper H) (Set.range P.generator) ht H.project (A.weighted_conj P h) hh
  refine ⟨I, hi, hu, fun g x => ?_⟩
  have hp : ht g (P.generator p) = imageHeight L p g := by simp only [ht, r, ↓reduceIte]
  have eq := (hc g (P.generator p) ⟨p, rfl⟩).1 x
  rw [hp] at eq
  exact eq

end OrdinaryMaps

theorem twistedInvariant : TwistedInvariantStatement.{w} := by
  intro F _ _ _ _ _ M N _ _ G L D P h S H A
  obtain ⟨I, hi, hu, _⟩ := A.at_point P h 1
  have ex := A.expansion P hi
  refine ⟨I, hi, hu, ?_, ex, ?_⟩
  · intro p
    obtain ⟨J, hj, _, hp⟩ := A.at_point P h p
    rw [hu J hj] at hp
    exact hp
  · intro d
    have hc := ((twistedGeometric P).2 h S H).2.2.2.1 d
    exact CompactSystem.link S (fun g => P.weighted g d) (fun g => P.compact S g d)
      hc A.φ A.off (fun l => S.compactTheta (A.φ l))
      (fun l => ((compactThetaStatement S (A.φ l)).2.2 H.δ H.q H.density
        (A.conjugation l)).1) (fun l => I l d) (ex d)

end Langlands.Stabilization.Local.Twisted

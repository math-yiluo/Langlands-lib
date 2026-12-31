import Langlands.Stabilization.Local.WeightedPadic.CompositeSourceLevi
import Langlands.Stabilization.Local.WeightedPadic.NestedTwistedCocharacterProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedParabolicModelProof
import Langlands.Stabilization.Local.WeightedPadic.SchemeParabolic
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # A measured composite chart from a dominant cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}

/-- Equip a prescribed cocharacter model with the radical actions for a twisted origin. -/
def TwistedParabolicModel.toSchemeParabolic {i : M.G ⟶ X.G} {z : rationalPoints X.G}
    {ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G} (A : TwistedParabolicModel i ψ)
    (tw : M.α.hom ≫ i = i ≫ (adjointAt X.α z).hom)
    (fix : ∀ m, ψ ≫ (adjointAt X.α (rationalPoints.map i m * z)).hom = ψ) :
    SchemeParabolic X M i z where
  P := A.P
  U := A.U
  incl := A.p
  levi := A.l
  radical := A.r
  parabolic := A.parabolic
  rational := A.levi
  unipotent := A.unipotent
  decomposition := A.decomposition
  inclusion := A.comp
  twist := tw
  action m := (A.action _ (fix m)).choose
  square m := (A.action _ (fix m)).choose_spec

namespace CompositeSourceLevi
variable (L : SourceLevi X M) (Q : SourceLevi M N)

private abbrev incl := (Q.L.levi ≫ Q.L.incl) ≫ L.L.levi ≫ L.L.incl

private theorem point (n : rationalPoints N.G) :
    rationalPoints.map (incl L Q) n * L.L.chart.j Q.L.z = L.L.chart.j (Q.L.chart.j n) := by
  rw [L.L.origin, L.L.origin, Q.L.origin, map_mul, ← mul_assoc, L.L.points, Q.L.points]
  simp [incl, L.L.points, rationalPoints.map_apply]

private theorem compositeTwist : N.α.hom ≫ incl L Q =
    incl L Q ≫ (adjointAt X.α (L.L.chart.j Q.L.z)).hom := by
  unfold incl
  rw [← Category.assoc, Q.L.twist, Category.assoc, L.L.leviSquare]
  simp only [Category.assoc]

private theorem radical (P : SourceLevi X N)
    (hp : ∀ x, x ∈ P.L.chart.U ↔
      ∃ v ∈ (rationalPoints.map ((Q.L.radical ≫ Q.L.incl) ≫ L.L.levi ≫ L.L.incl)).range,
        ∃ u ∈ (rationalPoints.map (L.L.radical ≫ L.L.incl)).range, v * u = x) :
    RadicalProduct P L Q := by
  have hi (v : rationalPoints Q.L.U) :
      rationalPoints.map ((Q.L.radical ≫ Q.L.incl) ≫ L.L.levi ≫ L.L.incl) v =
        L.L.chart.i (rationalPoints.map (Q.L.radical ≫ Q.L.incl) v) := by
    rw [L.L.points]
    simp [rationalPoints.map_apply]
  intro x
  rw [← P.L.chart.U.inv_mem_iff, hp, L.L.range, Q.L.range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, u, hu, he⟩
    rw [hi] at he
    refine ⟨u⁻¹, Subgroup.inv_mem _ hu, (rationalPoints.map (Q.L.radical ≫ Q.L.incl) v)⁻¹,
      Subgroup.inv_mem _ ⟨v, rfl⟩, ?_⟩
    rw [map_inv, ← mul_inv_rev, he, inv_inv]
  · rintro ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, ⟨v⁻¹, rfl⟩, u⁻¹, Subgroup.inv_mem _ hu,
      by rw [hi, map_inv, map_inv, mul_inv_rev]⟩

end CompositeSourceLevi

open CompositeSourceLevi in
/-- Compose the two measured charts, choosing the compact measure after composition. -/
theorem compositeSourceLevi : CompositeSourceLeviStatement := by
  intro F _ _ _ _ _ X M N L Q K hc ho hf
  obtain ⟨ψ, hfix, hcent, _, hu⟩ := nestedTwistedCocharacter L.L Q.L
  obtain ⟨A⟩ := twistedParabolicModel (incl L Q) ψ X.D.reductive hcent
  let B := A.toSchemeParabolic (X := X) (M := N) (compositeTwist L Q)
    (fun m => by rw [point]; exact hfix m)
  let J := B.toCoordinates K hc ho
  have hJ : L.L.Nested Q.L J := ⟨A.comp, point L Q⟩
  obtain ⟨P, _, _, hi, hj, hr, hk⟩ := (sourceChartNormalization L).2 Q J hJ K hc (hf J)
  refine ⟨P, ⟨hi.trans hJ.inclusion, fun n => by rw [hj, hJ.point]⟩, radical L Q P ?_, hk⟩
  intro x
  rw [hr]
  change x ∈ (rationalPoints.map (A.r ≫ A.p)).range ↔ _
  rw [← SubgroupFunctor.rationalPoints_eq_range A.radical_rep]
  exact hu _ x

end Langlands.Stabilization.Local.WeightedPadic

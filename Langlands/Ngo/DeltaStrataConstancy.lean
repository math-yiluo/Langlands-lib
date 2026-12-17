import Langlands.AlgebraicGeometry.NormalizationDefect.Local
import Langlands.Ngo.DeltaStrataProof

/-! # Passage from constancy on local schemes to constancy on strata -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Defect
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo

variable {A N P : Scheme.{u}} (D : GeometricDeltaFunction A)

lemma delta_of_local_constancy (hD : DeltaExtensionInvariant A D)
    {R : Type u} [CommRing R] (b : Spec (.of R) ⟶ A) (d : ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of R)),
      D K (t ≫ b) = d) (x : Spec (.of R)) : deltaAtPoint A D (b x) = d := by
  let K := AlgebraicClosure ((Spec (.of R)).residueField x)
  have h := (deltaGeometricPoint A D hD).2.1 K (componentCountGeometricPoint x ≫ b)
  rw [Scheme.Hom.comp_apply, componentCountGeometricPoint_closedPoint] at h
  exact h.trans (hd K _)

/-- To compare values on a stratum, lift a specialization of its generic point
through the finite surjection and evaluate the two points on a single local scheme. -/
theorem delta_on_strata (hD : DeltaExtensionInvariant A D) (p : N ⟶ A)
    (hl : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (c : Spec (.of R) ⟶ N),
      ∃ d : ℕ, ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of R)),
        D K (t ≫ c ≫ p) = d) (r : P ⟶ A)
    (S : RadicialStratification (pullback.snd p r)) (i : S.strata.Index) :
    ∃ d : ℕ, ∀ z : P, S.strata.label z = i → deltaAtPoint A D (r z) = d := by
  have := S.integral i
  let η := genericPoint (S.piece i)
  let B := pullback (pullback.snd p r) (S.inclusion i)
  let q : B ⟶ S.piece i := pullback.snd _ _
  let f : B ⟶ N := pullback.fst _ _ ≫ pullback.fst p r
  have : IsFinite q := S.finite i
  have : Surjective q := S.surjective i
  have hf : f ≫ p = q ≫ S.inclusion i ≫ r := by
    unfold f q
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition]
    simp only [Category.assoc]
  have he (z : B) : p (f z) = r (S.inclusion i (q z)) :=
    congrArg (fun a : B ⟶ A => a z) hf
  refine ⟨deltaAtPoint A D (r (S.inclusion i η)), ?_⟩
  intro z hz
  obtain ⟨x, rfl⟩ : z ∈ Set.range (S.inclusion i) := by rw [S.range_eq]; exact hz
  obtain ⟨w, hw⟩ := q.surjective η
  have hs : q w ⤳ x := hw.symm ▸ genericPoint_specializes x
  obtain ⟨v, hv, hq⟩ := q.isClosedMap.specializingMap hs
  obtain ⟨u, hu⟩ : w ∈ Set.range (B.fromSpecStalk v) := by
    rw [Scheme.range_fromSpecStalk]; exact hv
  obtain ⟨d, hd⟩ := hl (B.presheaf.stalk v) (B.fromSpecStalk v ≫ f)
  have h := delta_of_local_constancy D hD ((B.fromSpecStalk v ≫ f) ≫ p) d hd
  have e := (h (IsLocalRing.closedPoint (B.presheaf.stalk v))).trans (h u).symm
  change deltaAtPoint A D (p (f (B.fromSpecStalk v (IsLocalRing.closedPoint (B.presheaf.stalk v))))) =
    deltaAtPoint A D (p (f (B.fromSpecStalk v u))) at e
  rw [Scheme.fromSpecStalk_closedPoint, hu, he, he, hq, hw] at e
  exact e

/-- Invertibility of the group order on the ground field suffices for all
of the local comparisons, including extensions of geometric points. -/
theorem defect_on_strata {k : Type u} [Field k] (a : A ⟶ Spec (.of k))
    {Y : Scheme.{u}} (y : Y ⟶ A) {G : Type v} [Group G] [Finite G]
    (ρ : G →* Aut (Over.mk y)) {L : Type w} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (κ : G →* (L ≃ₗ[ℤ] L)) (hu : (Nat.card G : k) ≠ 0)
    (hy : ∀ (S : Scheme.{u}) (b : S ⟶ A), IsReducedCurveFamily (pullback.snd y b)) :
    let Δ : GeometricDeltaFunction A := fun K _ _ b => fibrewiseNormalizationDefect y ρ κ K b
    DeltaExtensionInvariant A Δ ∧ ∀ (N : Scheme.{u}) (p : N ⟶ A),
      (∀ (B : Scheme.{u}) (c : B ⟶ N), Nonempty (EquivariantNormalizationFamily ρ (c ≫ p))) →
      ∀ (P : Scheme.{u}) (r : P ⟶ A) (S : RadicialStratification (pullback.snd p r))
        (i : S.strata.Index), ∃ d : ℕ, ∀ z : P, S.strata.label z = i →
          deltaAtPoint A Δ (r z) = d := by
  let Δ : GeometricDeltaFunction A := fun K _ _ b => fibrewiseNormalizationDefect y ρ κ K b
  have hA (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ A) := hy _ b
  have hunit {R : Type u} [CommRing R] (b : Spec (.of R) ⟶ A) : IsUnit (Nat.card G : R) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hu).map (Spec.preimage (b ≫ a)).hom
  have hΔ : DeltaExtensionInvariant A Δ := by
    intro K K' _ _ _ _ b t
    obtain ⟨M⟩ := ((normalizationGeometricPoints.{u,v} Y A y hA).2.2 G ρ |>.1 K b).1
    have h := local_constancy M K κ (hunit b) hA (hy _ b) (𝟙 _)
    rw [Category.id_comp] at h
    exact (local_constancy M K' κ (hunit b) hA (hy _ b) t).trans h.symm
  refine ⟨hΔ, fun N p hN P r S i => delta_on_strata Δ hΔ p ?_ r S i⟩
  intro R _ _ c
  obtain ⟨M⟩ := hN _ c
  exact ⟨Defect.rank M κ, fun K _ _ t => local_constancy M K κ (hunit (c ≫ p)) hA (hy _ (c ≫ p)) t⟩

end Langlands.Ngo

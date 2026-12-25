import Langlands.Stabilization.Local.WeightedReal.RealGeometric
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotientProof

/-! # Extending real geometric distributions by height cutoffs -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set Filter
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0})
  {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
  (a : Fin n → ℝ)

/-- Every geometric distribution has a supporting set and a compact smooth height
test equal to one near the height of each point of that set. A finite union of
twisted conjugacy classes has finitely many heights, by `realHeight_conj`. -/
theorem exists_geometric_cutoff (δ : realGeom V D h) :
    ∃ (S : Set (rationalPoints G)) (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)),
      δ.val ∈ (realArchOrbital V D h).supported S ∧
      ∀ x ∈ S, ∀ᶠ z in 𝓝 (realHeight χ a x), b.val z = 1 := by
  obtain ⟨s, hs, hS⟩ := δ.property
  obtain ⟨L, hL, hsub⟩ := exists_compact_superset (hs.image (realHeight χ a)).isCompact
  obtain ⟨b, hb⟩ := exists_height_cutoff_on (Fin n → ℝ) hL
  refine ⟨_, b, hS, fun x hx => ?_⟩
  obtain ⟨y, hy, g, rfl⟩ := mem_iUnion₂.mp hx
  rw [realHeight_conj]
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp (hsub ⟨y, hy, rfl⟩)) hb

/-- MW V.1.3, p. 474. Every geometric distribution extends uniquely and linearly
to the almost compact quotient, computed by any cutoff equal to one near the
heights of a supporting set. -/
theorem realGeometricExtension : RealGeometricExtensionStatement := by
  intro h G _ _ _ V _ _ _ _ _ α D n χ a hH
  let := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
  let H := realHeight χ a
  let W := Fin n → ℝ
  let A := realArchOrbital V D h
  let K := realSourceKernel V D h
  let N := almostCompactKernel V W H K
  let := testTopology V (rationalPoints G)
  let := almostCompactTopology V W H
  let Q := realIac V D h χ a
  let j := includeCompactTest V W hH
  let B := ManifoldTestFunction 𝓘(ℝ, W) W
  let F := cutoffFamily V W H
  have extQ (u v : Q →L[ℂ] ℂ)
      (he : ∀ f, u (N.mkQ (j f)) = v (N.mkQ (j f))) : u = v := by
    have hd := denseRange_includeCompactTest V W hH
    have he' := hd.equalizer (u.continuous.comp N.continuous_mkQ)
      (v.continuous.comp N.continuous_mkQ) (funext he)
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨f, rfl⟩ := N.mkQ_surjective y
    exact congrFun he' f
  let cut (δ : realGeom V D h) (b : B) : Q →L[ℂ] ℂ :=
    { toLinearMap := δ.val.toLinearMap.comp ((LinearMap.proj b).comp (quotientCutoffs V W H K))
      cont := by
        have hc : Continuous F := continuous_induced_dom
        apply N.isQuotientMap_mkQ.continuous_iff.mpr
        exact δ.val.continuous.comp (A.proj.continuous.comp ((continuous_apply b).comp hc)) }
  have agrees (δ : realGeom V D h) (S : Set (rationalPoints G)) (b : B)
      (hs : δ.val ∈ A.supported S) (hb : ∀ x ∈ S, ∀ᶠ z in 𝓝 (H x), b.val z = 1)
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
      cut δ b (N.mkQ (j f)) = δ.val (A.proj f) := by
    let u : A.tests.Test := F (j f) b
    let v : A.tests.Test := f
    change δ.val (A.proj u) = δ.val (A.proj v)
    rw [← sub_eq_zero, ← map_sub, ← map_sub A.proj]
    apply hs (u - v)
    apply Set.disjoint_left.mpr
    intro x hx hxS
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hH.continuous.continuousAt.eventually (hb x hxS)] with y hy
    change b.val (H y) * f.val y - f.val y = 0
    rw [hy, one_mul, sub_self]
  choose S b hs hb using exists_geometric_cutoff V D h χ a
  let T (δ : realGeom V D h) := cut δ (b δ)
  have ht (δ : realGeom V D h) := agrees δ (S δ) (b δ) (hs δ) (hb δ)
  let L : realGeom V D h →ₗ[ℂ] (Q →L[ℂ] ℂ) :=
    { toFun := T
      map_add' := by
        intro δ ε
        apply extQ
        intro f
        exact (ht (δ + ε) f).trans (congrArg₂ (· + ·) (ht δ f) (ht ε f)).symm
      map_smul' := by
        intro c δ
        apply extQ
        intro f
        exact (ht (c • δ) f).trans (congrArg (c • ·) (ht δ f)).symm }
  refine ⟨L, ⟨ht, ?_⟩, ?_⟩
  · intro δ R hR c hc f
    have he : L δ = cut δ c :=
      extQ _ _ fun g => (ht δ g).trans (agrees δ R c hR hc g).symm
    rw [he]
    rfl
  · intro M hM
    exact LinearMap.ext fun δ => extQ _ _ fun f => (hM.1 δ f).trans (ht δ f).symm

end Langlands.Stabilization.Local.WeightedReal

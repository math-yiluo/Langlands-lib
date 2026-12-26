import Langlands.Stabilization.Local.WeightedReal.RealRegularCentralizer

/-! # Support and continuity of regular evaluations on the real invariant quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {M : GroupScheme (Spec (CommRingCat.of ℝ))} {β : M ≅ M}

/-- A strongly regular orbit lies over its own semisimple class. -/
theorem realOrbit_subset_classFibre (p : Regular β) :
    realOrbit β p.val ⊆ realClassFibre β p.val := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨R⟩ := regularModel_conj p.property.some x
  refine ⟨_, ⟨x, rfl⟩, R.semisimple, 1, ?_, ?_, (one_mul _).symm⟩
  · intro n ρ
    rw [map_one]
    change IsNilpotent ((1 : Matrix (Fin n) (Fin n) ℝ) - 1)
    rw [sub_self]
    exact ⟨1, pow_one _⟩
  · rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints M)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints M)]
  {D : SourceData β} {h : Transfer.Archimedean.OrbitalStatement.{0}}

/-- Vanishing on tests supported off the orbit follows pointwise in the
quotient integral. -/
theorem realRegular_supported (p : Regular β) (δ : (realArchOrbital V D h).Q →L[ℂ] ℂ)
    (hd : δ.toLinearMap = (realArchOrbital V D h).tests.eval p) :
    δ ∈ (realArchOrbital V D h).supported (realOrbit β p.val) := by
  intro f hf
  change Disjoint (tsupport f.val) (realOrbit β p.val) at hf
  change δ.toLinearMap ((realArchOrbital V D h).proj f) = 0
  rw [hd]
  change (∫ t, sourceRestriction V D p f t ∂(D.orbit p).ν) = 0
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun t => ?_
  induction t using Quotient.inductionOn with
  | _ x =>
    change weightedOrbit (rationalTwist β) p.val le_rfl D.ω f.val _ = 0
    unfold weightedOrbit
    split
    · change (D.ω x : ℂ) * f.val ((rationalTwist β).conj x p.val) = 0
      have hx : (rationalTwist β).conj x p.val ∉ tsupport f.val :=
        fun hmem => Set.disjoint_left.mp hf hmem ⟨x, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · rfl

theorem realRegular_mem_geomAt (p : Regular β) (δ : (realArchOrbital V D h).Q →L[ℂ] ℂ)
    (hd : δ.toLinearMap = (realArchOrbital V D h).tests.eval p) :
    δ ∈ realGeomAt V D h p.val := by
  have hs := realRegular_supported p δ hd
  refine ⟨⟨{p.val}, Set.finite_singleton _, ?_⟩,
    (realArchOrbital V D h).supported_mono (realOrbit_subset_classFibre p) hs⟩
  apply (realArchOrbital V D h).supported_mono _ hs
  exact fun _ hx => Set.mem_iUnion.mpr ⟨p.val, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩

set_option maxHeartbeats 1200000 in
theorem realRegular : RealRegularStatement := by
  constructor
  · intro h M _ _ _ β V _ _ _ _ _ D
    let := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ M
    let A := realArchOrbital V D h
    refine ⟨?_, fun p δ hd => ⟨realRegular_supported p δ hd, realRegular_mem_geomAt p δ hd⟩, ?_⟩
    · intro hQ hρ p
      let χ : Fin 0 → {c : rationalCharacters M // characterRestrict β.hom c = c} := Fin.elim0
      have hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin 0 → ℝ) ∞ (realHeight χ 0) := by
        have e : realHeight χ 0 = fun _ => (0 : Fin 0 → ℝ) := by
          funext x i
          exact Fin.elim0 i
        rw [e]
        exact contMDiff_const
      have hc : Continuous (A.tests.eval p) := by
        apply (A.continuous_iff _).mpr
        exact ((hQ h M V β D 0 χ 0 hH hρ).1 p).1
      refine ⟨⟨A.tests.eval p, hc⟩, rfl, ?_⟩
      intro δ hδ
      exact ContinuousLinearMap.ext fun f => DFunLike.congr_fun hδ f
    · intro S
      apply Submodule.span_le.mpr
      rintro δ ⟨p, _, hd⟩
      exact (realRegular_mem_geomAt p δ hd).1
  · intro G α L hb
    refine ⟨realEquisingular_of_ambientRegular L hb, ?_⟩
    intro _ _ _ V _ _ _ _ _ D h
    apply Submodule.span_le.mpr
    rintro δ ⟨p, hp, hd⟩
    let s : {s // realEquisingular L s} := ⟨p.val, realEquisingular_of_ambientRegular L hb p hp⟩
    exact (le_iSup (fun t : {t // realEquisingular L t} => realGeomAt V D h t.val) s)
      (realRegular_mem_geomAt p δ hd)

end Langlands.Stabilization.Local.WeightedReal

import Langlands.Stabilization.Local.WeightedPadic.FaceGallery
import Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof
import Langlands.Stabilization.Local.WeightedPadic.FaceTransportProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomialProof
import Langlands.Stabilization.Local.WeightedPadic.ChangeParabolicReductionProof

/-! # Relative weights on a common regular set -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace FaceGallery

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L L' : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {C' : RationalChambers L' e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {f : SchwartzBruhat (rationalPoints X.G)}

/-- One block and one factorization for the whole parameter torus. -/
private structure Level (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)
    (N : OpenSubgroup (rationalPoints X.G)) (f : SchwartzBruhat (rationalPoints X.G)) where
  D : C.Block τ
  S : Set (RealTorus Λ)
  block : C.IsWeightBlock τ N D S
  U : RealTorus Λ → C.Space τ →ₗ[ℂ] D.H
  factors : ∀ s R₀ P, SameRestriction C.baseChart e τ R₀ → Induces C.baseChart e τ R₀ P →
    (P.integrated X.D.dg s f).val = D.incl.comp (U s)

private def Level.atParam (A : Level C τ N f) (s : RealTorus Λ) : C.Compression τ s f :=
  ⟨N, A.D, A.S, A.block, A.U s, A.factors s⟩

private def Level.trace (A : Level C τ N f) (Q : Finset B) (s : RealTorus Λ) : ℂ :=
  faceWeight R a (A.atParam s).raw Q

/-- The image lies in the prescribed fixed space by bi-invariance. -/
private theorem exists_level (hB : BlockRegularityStatement.{u,v,r})
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X) (C : RationalChambers L e R a)
    (π : TemperedOmega.{u} M) (hNK : N.toSubgroup ≤ C.baseChart.L.chart.K)
    (htest : f ∈ Hecke.TestFunction.biInvariant N.toSubgroup N.toSubgroup) :
    Nonempty (Level C π N f) := by
  obtain ⟨D, S, hD⟩ := (hB C π hΛ).1 N hNK
  obtain ⟨hres, hind⟩ := twistedInduction.{u,v,0} C.baseChart e π hX hΛ
  obtain ⟨R₀, hR⟩ := hres.exists
  obtain ⟨P, hP⟩ := (hind R₀ hR).1.exists
  have hK := ((hind R₀ hR).2 P hP).2.2.1
  have hzero (v : C.Space π) : R₀ 0 v = v := by
    have he := hres.unique (y₁ := fun s => (R₀ 0).trans (R₀ s))
      (fun s v k hk => (hR s (R₀ 0 v) k hk).trans (hR 0 v k hk)) hR
    exact (R₀ 0).injective (congrArg (fun T => T 0 v) he)
  refine ⟨⟨D, S, hD, fun s => D.incl.leftInverse.comp (P.integrated X.D.dg s f).val, ?_⟩⟩
  intro s R' P' hR' hP'
  have heR := hres.unique hR hR'
  subst R'
  have heP := (hind _ hR).1.unique hP hP'
  subst P'
  apply LinearMap.ext
  intro v
  let w := (P.integrated X.D.dg s f).val v
  have hfix : w ∈ fixedVectors (P.ρ s) N.toSubgroup :=
    Hecke.integratedAction_mem_fixedVectors X.D.dg (P.ρ s) (P.admissible s).1 htest (P.origin s v)
  have hr : w ∈ LinearMap.range D.incl := by
    apply (hD.2.1.2 w).mpr
    intro x n
    have hn : P.ρ s n.val w = w := hfix n
    rw [hK s n.val (hNK n.property)] at hn
    have he := hP.1 0 n.val w x
    simp only [hzero, hn] at he
    exact he.symm
  change w = D.incl (D.incl.leftInverse w)
  obtain ⟨y, hy⟩ := hr
  rw [← hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.inj)]

/-- Compressing a finite-rank operator is linear even when its image is not
contained in the block. Only the integrated operator itself needs to factor. -/
private def Level.compress (A : Level C τ N f) :
    finiteRankEnd (C.Space τ) →ₗ[ℂ] A.D.H →L[ℂ] A.D.H where
  toFun T := ((A.D.incl.leftInverse.comp T.val).comp A.D.incl).toContinuousLinearMap
  map_add' T T' := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_add A.D.incl.leftInverse (T.val (A.D.incl x)) (T'.val (A.D.incl x))
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul A.D.incl.leftInverse c (T.val (A.D.incl x))

private theorem apply_sum {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (p : finiteRankEnd V →ₗ[ℂ] W →L[ℂ] W) (I : Finset Λ) (x : finiteRankEnd V)
    (s : RealTorus Λ) (T : Λ → finiteRankEnd V) (h : x = ∑ y ∈ I, phase y s • T y) :
    p x = ∑ y ∈ I, phase y s • p (T y) := by
  simp only [h, map_sum, map_smul]

set_option maxHeartbeats 600000 in
private theorem Level.continuousOn (A : Level C τ N f) (hΛ : FullLattice Λ)
    (hX : AdmissibleCharacter X) {Q : Finset B} (hQ : Q ∈ faces R a) :
    ContinuousOn (A.trace Q) A.S := by
  obtain ⟨hres, hind⟩ := twistedInduction.{u,v,0} C.baseChart e τ hX hΛ
  obtain ⟨R₀, hR⟩ := hres.exists
  obtain ⟨P, hP⟩ := (hind R₀ hR).1.exists
  have hpoly := ((hind R₀ hR).2 P hP).2.2.2.1
  obtain ⟨I, hI⟩ := PolynomialIntegration.polynomial P X.D.dg hpoly (tsupport f) f.hasCompactSupport
  obtain ⟨T, hT⟩ := hI f (subset_tsupport f)
  have he (s : RealTorus Λ) : (A.atParam s).testOp = ∑ y ∈ I, phase y s • A.compress (T y) := by
    have hmap := apply_sum (V := C.Space τ) (W := A.D.H) A.compress I
      (P.integrated X.D.dg s f) s T (hT s)
    refine Eq.trans ?_ hmap
    apply ContinuousLinearMap.ext
    intro x
    change A.U s (A.D.incl x) = A.D.incl.leftInverse ((P.integrated X.D.dg s f).val (A.D.incl x))
    rw [A.factors s R₀ P hR hP, LinearMap.comp_apply,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr A.D.inj)]
  refine (faceLaurent C τ N A.D A.S A.block Q hQ I (fun y => A.compress (T y))).1.congr ?_
  intro s _
  unfold trace RationalChambers.Compression.raw
  rw [he s]
  rfl

/-- Extend each wall equality on its own regular intersection. -/
private theorem Level.adjacent (A : Level C τ N f) (A' : Level C' τ N f)
    (hA : AdjacentTransportStatement.{u,v,r}) (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (hp : C'.A.parabolic = C.A.parabolic) (he : C'.realize = C.realize)
    {α : B} (hα : α ∈ R) {v : a} (hv : restrictedRoot a α = v)
    (hadj : IsAdjacentAlong R a C.A.base.val C'.A.base.val v)
    {Q : Finset B} (hQ : Q ∈ faces R a) : Set.EqOn (A.trace Q) (A'.trace Q) (A.S ∩ A'.S) := by
  obtain ⟨hres, hind⟩ := twistedInduction.{u,v,0} C.baseChart e τ hX hΛ
  obtain ⟨R₀, hR⟩ := hres.exists
  obtain ⟨P, hP⟩ := (hind R₀ hR).1.exists
  obtain ⟨hres', hind'⟩ := twistedInduction.{u,v,0} C'.baseChart e τ hX hΛ
  obtain ⟨R₁, hR'⟩ := hres'.exists
  obtain ⟨P', hP'⟩ := (hind' R₁ hR').1.exists
  have hd := hA C C' hΛ hX hp he α hα v hv hadj τ N A.D A.S A'.D A'.S A.block A'.block
    R₀ P R₁ P' hR hP hR' hP'
  refine Set.EqOn.of_subset_closure ?_
    ((A.continuousOn hΛ hX hQ).mono Set.inter_subset_left)
    ((A'.continuousOn hΛ hX hQ).mono Set.inter_subset_right) ?_ (fun s _ => hd s)
  · rintro s ⟨hs, hs', B₀, U, hw, hT⟩
    have hcomp := hT f (A.U s) (A'.U s) (A.factors s R₀ P hR hP) (A'.factors s R₁ P' hR' hP')
    refine (faceTransport hw C.A.roots C.A.flat hα hv
      (A.block.2.2.2.2.2.2.2.2 s hs).1 (A'.block.2.2.2.2.2.2.2.2 s hs').1
      (A.atParam s).testOp (A'.atParam s).testOp ?_ Q hQ).symm
    exact ContinuousLinearMap.ext (fun x => LinearMap.congr_fun hcomp x)
  · exact fun _ hs => ⟨hs.1, hs.2.1⟩

end FaceGallery

open FaceGallery
open private Langlands.Stabilization.Local.WeightedPadic.RationalChambers.constant_of_adjacent from
  Langlands.Stabilization.Local.WeightedPadic.ChangeParabolicReductionProof

/-- One regular locus suffices simultaneously for every face and every new base. -/
theorem faceGallery : FaceGalleryStatement.{u,v,r} := by
  intro hB hA hC F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hΛ hX τ N f hK hf
  let Systems := {z : Σ L' : SourceLevi X M, RationalChambers L' e R a //
    z.2.A.parabolic = C.A.parabolic ∧ z.2.realize = C.realize}
  let base : Systems := ⟨⟨L, C⟩, rfl, rfl⟩
  have hlevel (z : Systems) : Nonempty (Level z.val.2 τ N f) := by
    apply exists_level hB hΛ hX _ _ _ hf
    change N.toSubgroup ≤ (z.val.2.A.parabolic z.val.2.A.base).chart.K
    rw [z.property.1, C.A.sameCompact]
    exact hK
  let A (z : Systems) := Classical.choice (hlevel z)
  have hsys (T : ↥(parabolics R a)) : ∃ z : Systems,
      z.val.2.A.base = T ∧ (T = C.A.base → z = base) := by
    by_cases ht : T = C.A.base
    · exact ⟨base, ht.symm, fun _ => rfl⟩
    obtain ⟨C', hb, hp, he⟩ := (hC C hΛ hX.1).1 T
    exact ⟨⟨⟨C.chart T, C'⟩, hp, he⟩, hb, fun h => (ht h).elim⟩
  choose z hz hbase using hsys
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  have : T2Space (RealTorus Λ) := (spectralMeasure Λ hΛ).2.1
  have ho := fun T => (A (z T)).block.2.2.1
  refine ⟨⋂ T, (A (z T)).S, isOpen_iInter_of_finite ho,
    dense_iInter_of_isOpen ho (fun T => (A (z T)).block.2.2.2.1), ?_⟩
  intro s hs
  have hs' (T) := Set.mem_iInter.mp hs T
  have hs₀ := hs' C.A.base
  rw [hbase _ rfl] at hs₀
  refine ⟨(A base).atParam s, rfl, hs₀, fun T => ?_⟩
  refine ⟨(z T).val.1, (z T).val.2, hz T, (z T).property.1, (z T).property.2,
    (A (z T)).atParam s, rfl, hs' T, ?_⟩
  intro Q hQ
  change (A base).trace Q s = (A (z T)).trace Q s
  rw [← hbase C.A.base rfl]
  apply Langlands.Stabilization.Local.WeightedPadic.RationalChambers.constant_of_adjacent C.A.roots (fun U => (A (z U)).trace Q s)
  intro U V α hα v hv hadj
  exact (A (z U)).adjacent (A (z V)) hA hΛ hX
    ((z V).property.1.trans (z U).property.1.symm) ((z V).property.2.trans (z U).property.2.symm)
    hα hv (by rw [hz, hz]; exact hadj) hQ ⟨hs' U, hs' V⟩

end Langlands.Stabilization.Local.WeightedPadic

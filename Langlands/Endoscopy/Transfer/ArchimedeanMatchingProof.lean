import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.Endoscopy.SimultaneousTransfer.MatchingFinite
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Torus.SplitReflection
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer QuotientIntegration
open scoped SimultaneousTransfer.PointInstances
universe u

section Finiteness
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.IdentityComponent

private theorem closureFinite (F : Type u) [RCLike F] :
    FiniteDimensional F (AlgebraicClosure F) := by
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℝ K := Algebra.IsAlgebraic.trans ℝ F K
  let j : K →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have : FiniteDimensional ℝ K := FiniteDimensional.of_injective j.toLinearMap j.injective
  exact FiniteDimensional.right ℝ F K

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  [FiniteDimensional F K]

private theorem torusFinite (T : GroupScheme (Spec (CommRingCat.of F))) (ht : IsTorus T) :
    HasFiniteGaloisH1 F K T := by
  classical
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have split : IsSplitTorus (baseChanged F K T) :=
    IsTorus.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting ht.baseChange
  obtain ⟨I, hI, e, _⟩ := TorusH1.split_coordinates _ split K
  let b := (rationalCoeffEquiv K (baseChanged F K T)).trans e
  let : CommGroup (rationalPoints (baseChanged F K T)) :=
    { (inferInstance : Group (rationalPoints (baseChanged F K T))) with
      mul_comm := fun x y => b.injective (by rw [map_mul, map_mul, mul_comm]) }
  let := Fintype.ofFinite (K ≃ₐ[F] K)
  let d := Fintype.card (K ≃ₐ[F] K)
  have hd : 0 < d := Fintype.card_pos
  have root (x : Kˣ) : ∃ a : Kˣ, a ^ d = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hd
    have hn : a ≠ 0 := fun h => x.ne_zero (by rw [← ha, h, zero_pow hd.ne'])
    exact ⟨Units.mk0 a hn, Units.ext (by simpa using ha)⟩
  have powers (x : rationalPoints (baseChanged F K T)) : ∃ a, x = a ^ d * 1 := by
    choose y hy using fun i => root (b x i)
    refine ⟨b.symm y, b.injective ?_⟩
    rw [mul_one, map_pow, b.apply_symm_apply]
    exact funext fun i => (hy i).symm
  obtain ⟨n, r, hr, cover⟩ := TorusH1.finite_representatives (rationalConjugate F K T)
    (rationalConjugate_mul F K T) ⟨{1}, Set.finite_singleton _, fun x =>
      ⟨1, rfl, powers x⟩⟩ (TorusH1.finite_roots b hd)
  refine ⟨n, r, fun i => ⟨hr i, ⊤, inferInstance, ?_⟩, fun c hc => cover c hc.1⟩
  intro σ hσ
  rw [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hσ
  subst σ
  have h := hr i 1 1
  rw [one_mul, rationalConjugate_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

variable (Z : GroupScheme (Spec (CommRingCat.of F))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]

local notation "ZK" => baseChanged F K Z
local notation "π" => rationalComponentProjection ZK
local notation "j" => rationalPoints.map
  (CategoryTheory.Functor.map (GroupScheme.baseChange (baseMap F K)) (identityComponentι Z))
local notation "gal" => rationalConjugate F K Z
local notation "T" => identityComponent Z
local notation "galT" => rationalConjugate F K T

open ToricComponentH1

private theorem componentFinite
    (hZ : IsCommMonObj Z.X) (hT : IsTorus T) : HasFiniteGaloisH1 F K Z := by
  classical
  have : IsCommMonObj (ZK).X := inferInstance
  let q := fun c : {c // IsFiniteGaloisCocycle F K Z c} => fun σ => π (c.val σ)
  let D := Set.range q
  let : Fintype D := Fintype.ofFinite _
  choose d hd using fun a : D => a.property
  obtain ⟨n, r, hr, cover⟩ := torusFinite F K T hT
  let e := Fintype.equivFin (D × Fin n)
  let rep (a : D × Fin n) (σ : K ≃ₐ[F] K) := j (r a.2 σ) * (d a.1).val σ
  refine ⟨_, fun i => rep (e.symm i), fun i =>
    component_cocycle_product F K Z (d (e.symm i).1).property (hr (e.symm i).2), ?_⟩
  intro c hc
  let a : D := ⟨q ⟨c, hc⟩, Set.mem_range_self _⟩
  obtain ⟨b, hb, hdiff⟩ := component_cocycle_difference F K Z c (d a).val hc (d a).property
    (fun σ => congrFun (hd a).symm σ)
  obtain ⟨i, t, ht⟩ := cover b hb
  refine ⟨e (a, i), j t, fun σ => ?_⟩
  simp only [e.symm_apply_apply]
  change c σ = (j t)⁻¹ * (j (r i σ) * (d a).val σ) * gal σ (j t)
  have hn : j (galT σ t) = gal σ (j t) :=
    (rationalConjugate_naturality F K (identityComponentι Z) σ t).symm
  have h := hdiff σ
  rw [ht, map_mul, map_mul, map_inv, hn] at h
  rw [div_eq_iff_eq_mul.mp h.symm]
  ac_rfl

end Finiteness

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)

omit [IsAffineHom J.X.hom] [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] in
private theorem sourceReps (δ : N.rows E) : Nonempty (N.Representatives E δ.val) := by
  have := closureFinite F
  by_cases h : (N.locus E δ.val).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨m⟩ := hp.2.1
    obtain ⟨n, s, _, cover⟩ := StableRepresentatives.exists_finite_family α p m.represents
      (componentFinite F (AlgebraicClosure F) m.Z m.commutative m.torus)
    apply N.representatives_of_cover E δ.val s
    intro q hq
    apply cover q
    exact normClass _ _ _ _ N.chart N.weyl _ _ _ hp.2.2 hq.2.2
  · exact N.representatives_of_cover E δ.val (Fin.elim0 : Fin 0 → rationalPoints G)
      (fun q hq => (h ⟨q, hq⟩).elim)

omit [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom] in
include E in
private theorem targetReps (δ : Regular φ) : Nonempty (StableRepresentatives φ δ) := by
  obtain ⟨m⟩ := δ.2
  have := closureFinite F
  have hJ := E.upstairs.isConnectedReductive
  have ht := StableRepresentatives.full_torus hJ E.innerUp m
  obtain ⟨n, s, hs, hcov⟩ := StableRepresentatives.exists_finite_family φ δ.val m.represents
    (torusFinite F (AlgebraicClosure F) m.Z ht)
  exact StableRepresentatives.stableRepresentatives_of_family φ δ
    (fun q hq => StableRepresentatives.regular_of_geometric hJ m ht hq) s hs hcov

omit [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
private theorem rootConj (p q : Regular α) (x : rationalPoints G)
    (hx : (rationalTwist α).conj x p.val = q.val) : sourceRoot N q = sourceRoot N p := by
  have hd := movingDet_congr (adjointDifferential α ((rationalTwist α).conj x p.val))
    (adjointDifferential α p.val) (Lie.targetEquiv (G.innerIso x) F) (by
      intro v
      apply Additive.toMul.injective
      apply Subtype.ext
      simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
        Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj])
  unfold sourceRoot
  rw [← hx, hd]

omit [IsAffineHom G.X.hom] in
private theorem orbitalConj [LocallyCompactSpace (rationalPoints G)] (D : Measures α)
    (p q : Regular α) (x : rationalPoints G) (hx : (rationalTwist α).conj x p.val = q.val)
    (tr : D.Transport p q x) (χ : rationalPoints G →* ℂˣ) (f : rationalPoints G → ℂ) :
    twistedOrbitalIntegral (rationalPoints.mapEquiv α) q.val (D.orbit q) χ f =
      ((χ x)⁻¹ : ℂˣ).val *
        twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) χ f := by
  obtain ⟨q, hq⟩ := q
  change (rationalTwist α).conj x p.val = q at hx
  subst q
  obtain ⟨e, he, hm⟩ := tr
  exact (orbitalCharacter (rationalTwist α) p.val x _ _ le_rfl le_rfl D.dg
    (D.orbit p) (D.orbit ⟨_, hq⟩) e he hm χ f).1

theorem matching : MatchingStatement.{u} := by
  intro F _ G H J _ _ _ _ _ _ _ _ _ V W _ _ _ _ _ _ _ _ _ _ α θ φ N D E S
  have : LocallyCompactSpace (rationalPoints G) := ChartedSpace.locallyCompactSpace V _
  have : LocallyCompactSpace (rationalPoints J) := ChartedSpace.locallyCompactSpace W _
  have ht (δ : Regular φ) : 0 < targetRoot δ := by
    exact Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr
      (δ.property.some.semisimple.movingDet_ne_zero E.upstairs.isConnectedReductive
        E.innerUp.finiteGeometricOuterOrder)) _)
  refine ⟨⟨fun δ => (sourceReps N E δ).some⟩, ⟨fun δ => (targetReps E δ).some⟩, ?_, ht, ?_⟩
  · intro p
    exact Real.sqrt_pos.mpr (div_pos (pow_pos (norm_pos_iff.mpr
      (p.property.some.semisimple.movingDet_ne_zero D.reductive D.finiteOrder)) _)
      (pow_pos (norm_pos_iff.mpr N.nonzero) _))
  intro b law coh f g
  have independent (δ : N.rows E) (R R' : N.Representatives E δ.val)
      (T T' : StableRepresentatives φ δ.val) :
      transferSum N D b δ.val R f = transferSum N D b δ.val R' f ∧
      stableOrbitalIntegral S δ.val T g = stableOrbitalIntegral S δ.val T' g := by
    have st : geometricConjugate φ (E.includeCenter 1 * δ.val.val) δ.val.val := by
      rw [map_one, one_mul]
      exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
    constructor
    · unfold transferSum
      rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := R'.reps)]
      refine R'.classes.sum_congr R.classes rfl _ _ ?_
      rintro p q ⟨x, _, hx⟩
      have hb := law δ.val δ.val 1 st x p.val.val
      rw [hx, map_one, inv_one, Units.val_one, one_mul] at hb
      have ho := orbitalConj D.toMeasures p.val q.val x hx (coh.source _ _ x hx) D.ω f.val
      unfold rawFactor sourceOrbital
      rw [hb, rootConj N p.val q.val x hx, ho, Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero (D.ω x)]
    · unfold stableOrbitalIntegral
      refine T'.sum_translate T E 1 st _ _ ?_
      intro q p x hx
      have tr := coh.target p q 1 x hx
      rw [map_one, one_mul] at hx
      simpa only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul] using
        orbitalConj S.toMeasures p q x hx tr 1 g.val
  refine ⟨independent, ?_⟩
  intro R T
  have eqn (δ : N.rows E) : (targetRoot δ.val : ℂ) * transferSum N D b δ.val (R δ) f =
      ∑ p ∈ (R δ).reps, N.extend E b δ.val p.val * (sourceRoot N p * sourceOrbital D p f) := by
    rw [transferSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold rawFactor
    have hn : (targetRoot δ.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht δ.val).ne'
    field_simp
  constructor
  · intro h δ
    rw [(h.2 δ).2.2 (R δ) (T δ), eqn]
  · intro h
    refine ⟨coh, fun δ => ⟨⟨R δ⟩, ⟨T δ⟩, ?_⟩⟩
    intro r t
    obtain ⟨hr, ht'⟩ := independent δ r (R δ) t (T δ)
    rw [hr, ht']
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ht δ.val).ne')
      ((h δ).trans (eqn δ).symm)

end Langlands.Endoscopy.Transfer.Archimedean

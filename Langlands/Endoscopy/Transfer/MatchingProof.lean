import Langlands.Endoscopy.Transfer.Matching
import Langlands.Endoscopy.SimultaneousTransfer.MatchingFinite
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section Determinant
variable {F V Q : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup Q] [Module F Q]

private theorem factorDet (a : Module.End F V) (f : V →ₗ[F] Q) (g : Q →ₗ[F] V)
    (hf : Function.Surjective f) (hg : Function.Injective g)
    (h : LinearMap.id - a = g.comp f) :
    movingDet a = LinearMap.det (f.comp g) := by
  let b := LinearMap.id - a
  let P := LinearMap.ker b
  have heq : P = LinearMap.ker f := by
    ext x
    change x ∈ LinearMap.ker (LinearMap.id - a) ↔ _
    rw [h, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker, ← map_zero g, hg.eq_iff]
  let e := (Submodule.quotEquivOfEq _ _ heq).trans (f.quotKerEquivOfSurjective hf)
  have ev (x : V) : e (P.mkQ x) = f x := by
    change (f.quotKerEquivOfSurjective hf) ((Submodule.quotEquivOfEq _ _ heq)
      (Submodule.Quotient.mk x)) = _
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  unfold movingDet
  dsimp only
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨v, rfl⟩ := e.surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := P.mkQ_surjective v
  change e (P.mkQ (b x)) = f (g (e (P.mkQ x)))
  rw [ev, ev]
  exact congrArg f (DFunLike.congr_fun h x)

omit [FiniteDimensional F V] in
private theorem injExtend (K : Type u) [Field K] [Algebra F K]
    (g : Q →ₗ[F] V) (hg : Function.Injective g) : Function.Injective (g.baseChange K) := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  have hc : (l.baseChange K).comp (g.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hl, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (f := g.baseChange K) (g := l.baseChange K)
    (fun x => DFunLike.congr_fun hc x)

private theorem movingDet_extend {K W : Type u} [Field K] [Algebra F K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (a : Module.End F V)
    (d : Module.End K W) (e : (K ⊗[F] V) ≃ₗ[K] W)
    (he : ∀ x, d (e (1 ⊗ₜ[F] x)) = e (1 ⊗ₜ[F] a x)) :
    algebraMap F K (movingDet a) = movingDet d := by
  let b := LinearMap.id - a
  let P := LinearMap.ker b
  let f := P.mkQ
  let g := (LinearMap.range b).subtype.comp b.quotKerEquivRange.toLinearMap
  have hg : Function.Injective g :=
    Subtype.val_injective.comp b.quotKerEquivRange.injective
  let f' := (f.baseChange K).comp e.symm.toLinearMap
  let g' := e.toLinearMap.comp (g.baseChange K)
  have hf' : Function.Surjective f' :=
    (LinearMap.baseChange_surjective K P.mkQ_surjective).comp e.symm.surjective
  have hg' : Function.Injective g' := e.injective.comp (injExtend K g hg)
  have hd : LinearMap.id - d = g'.comp f' := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul k x =>
      rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
      congr 1
      simp only [f', g', LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.sub_apply,
        LinearMap.id_apply, he, ← map_sub, ← TensorProduct.tmul_sub]
      rfl
  have hfg : f'.comp g' = (f.comp g).baseChange K := by
    rw [LinearMap.baseChange_comp]
    apply LinearMap.ext
    intro x
    simp only [f', g', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [factorDet a f g P.mkQ_surjective hg rfl, factorDet d f' g' hf' hg' hd, hfg,
    LinearMap.det_baseChange]

end Determinant

section Geometry
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 200000

private theorem projectGeometric (E : Auxiliary θ φ) {p q : rationalPoints J}
    (h : geometricConjugate φ p q) : geometricConjugate θ (E.project p) (E.project q) := by
  obtain ⟨x,hx⟩ := (StableRepresentatives.geometricConjugate_iff φ _ _).mp h
  let b := GaloisPointComparison.baseMap F (AlgebraicClosure F)
  refine (StableRepresentatives.geometricConjugate_iff θ _ _).mpr
    ⟨rationalPoints.map ((GroupScheme.baseChange b).map E.π) x, ?_⟩
  exact (E.projBar_conj x p).symm.trans
    ((congrArg (rationalPoints.map ((GroupScheme.baseChange b).map E.π)) hx).trans
      (GaloisPointComparison.rationalExtend_map F (AlgebraicClosure F) E.π q).symm)

local notation "Fb" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

variable [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

local instance geomAff : IsAffineHom ((bc).obj H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (toAlgebraicClosure F))
  infer_instance

local instance geomFinite : LocallyOfFiniteType ((bc).obj H).X.hom := by
  change LocallyOfFiniteType (pullback.snd H.X.hom (toAlgebraicClosure F))
  infer_instance

private theorem extendAdjoint (θ : H ≅ H) (p : rationalPoints H) :
    algebraMap F Fb (movingDet (adjointDifferential θ p)) =
      movingDet (adjointDifferential ((bc).mapIso θ) (baseChangeBasePoint (toAlgebraicClosure F) H p)) := by
  apply movingDet_extend _ _ (Lie.schemeScalarExtension (K := Fb) H)
  intro x
  have ha : (bc).map (adjointAt θ p).hom =
      (adjointAt ((bc).mapIso θ) (baseChangeBasePoint (toAlgebraicClosure F) H p)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    rfl
  unfold adjointDifferential
  rw [← ha]
  exact Lie.targetMapLinear_schemeScalarExtension_one_tmul (K := Fb) (adjointAt θ p).hom x

theorem geometricDiscriminant [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {p q : rationalPoints H} (h : geometricConjugate θ p q) :
    sqrtDiscriminant θ p = sqrtDiscriminant θ q := by
  have hd : movingDet (adjointDifferential θ p) = movingDet (adjointDifferential θ q) := by
    apply (algebraMap F Fb).injective
    rw [extendAdjoint, extendAdjoint]
    obtain ⟨x, hx⟩ := h
    rw [← hx]
    symm
    apply movingDet_congr _ _ (Lie.targetEquiv (((bc).obj H).innerIso x) Fb)
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
      Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj]
  unfold sqrtDiscriminant sqrtMovingDet
  rw [hd]

end Geometry

set_option maxHeartbeats 1000000 in
theorem matching : MatchingStatement.{u} := by
  classical
  intro F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S A coh
  have geom (p q : Regular φ) (hpq : geometricConjugate φ p.val q.val) :
      sqrtDiscriminant θ (E.project p.val) = sqrtDiscriminant θ (E.project q.val) :=
    geometricDiscriminant (projectGeometric E hpq)
  refine ⟨⟨fun δ => (matchingFinite normClass G H J α θ φ D.finiteOrder N E δ).some⟩,
    geom, ?_⟩
  intro h k R
  have rows (δ : N.rows E) (U : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val)
      (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ) :
      (S.tests k).orbital δ.val g = sqrtDiscriminant θ (E.project δ.val.val) *
        stableOrbitalIntegral S δ.val T g ∧
      (A.matching h k R).row δ f = sqrtDiscriminant θ (E.project δ.val.val) *
        transferSum D (rawFactor A) δ.val U f := by
    have st : geometricConjugate φ (E.includeCenter 1 * δ.val.val) δ.val.val := by
      rw [map_one, one_mul]
      exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
    constructor
    · have rep := stableCovariance H J θ φ E S coh.target k δ.val δ.val 1 st T
        (S.representatives δ.val)
      simp only [map_one, inv_one, Units.val_one, one_smul] at rep
      change (∑ q ∈ (S.representatives δ.val).reps, S.normalized k q) g = _
      rw [rep, LinearMap.sum_apply, stableOrbitalIntegral, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [geom δ.val q (T.stable q hq)]
      rfl
    · let V := Function.update R δ U
      have rep := matchingCovariance orbitalCharacter G H J α θ φ N D E S A coh h k
        V R δ δ 1 st
      simp only [map_one, inv_one, Units.val_one, one_smul] at rep
      have eval := (matchingSum orbitalCharacter centralizerIndex G H J α θ φ N D E S A
        coh h k V δ f).2.2
      have v : V δ = U := Function.update_self _ _ _
      rw [rep, eval, v, transferSum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change N.twistRoot * (N.extend E A.Δ δ.val p.val *
        (sqrtDiscriminant α p.val * sourceOrbital D p f)) = _
      rw [rawFactor, deltaIV]
      have hn := E.discriminant_ne_zero δ.val
      field_simp
  have iffRows (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ) :
      Matches A f g ↔ ∀ δ : N.rows E,
        (S.tests k).orbital δ.val g = (A.matching h k R).row δ f := by
    constructor
    · intro m δ
      obtain ⟨l,r⟩ := rows δ (R δ) (S.representatives δ.val) f g
      rw [l, r, (m.2 δ).2]
    · intro m
      refine ⟨coh, fun δ => ⟨⟨R δ⟩, fun U T => ?_⟩⟩
      obtain ⟨l,r⟩ := rows δ U T f g
      exact mul_left_cancel₀ (E.discriminant_ne_zero δ.val) (l.symm.trans ((m δ).trans r))
  exact ⟨rows, iffRows, forall_congr' fun f => exists_congr fun g => iffRows f g⟩

end Langlands.Endoscopy.Transfer

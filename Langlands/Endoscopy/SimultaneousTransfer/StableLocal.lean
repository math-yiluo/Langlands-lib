import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection
import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand
import Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant

/-! # Local constancy of the stable orbital sums -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem subgroup_equiv {G : Type*} [Group G] [TopologicalSpace G]
    {Z T : Subgroup G} (h : Z = T) : ∃ e : Z ≃ₜ* T, ∀ a, (e a).val = a.val := by
  subst T
  exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

private theorem normalized_near (S : Stable E) (tm : S.TorusMeasures) (k : S.Converges)
    (f : E.testSpace S.χ) (p : Regular φ) :
    ∀ᶠ y in 𝓝 p.val, ∀ q : Regular φ, q.val = y → Same p q →
      S.normalized k q f = S.normalized k p f := by
  filter_upwards [integrand_near S f p, discriminant_near E p (S.projection p)] with y hy hd
  rintro q rfl h
  obtain ⟨e, he⟩ := subgroup_equiv (h.neutral (S.projection p) (S.projection q) S.action)
  have hm := tm p q e 1 (fun a => by rw [he, inv_one, one_mul, mul_one])
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (S.measures q).closed 1 e
    (by simpa only [inv_one, one_mul, mul_one] using he) S.dg (S.measures p).dh (S.measures q).dh
    hm (S.measures p).ν (S.measures p).compat
  let R := fun r => E.restriction S.χ S.action r (S.projection r) f
  have hR (a : LeftQuotient (neutralPoints (S.projection p).i)) : R q (u a) = R p a := by
    induction a using Quotient.inductionOn with
    | h x =>
      rw [hu, one_mul]
      exact hy q rfl h x
  change sqrtDiscriminant θ (E.project q.val) * (∫ a, R q a ∂(S.measures q).ν) =
    sqrtDiscriminant θ (E.project p.val) * (∫ a, R p a ∂(S.measures p).ν)
  rw [hd q rfl h]
  apply congrArg (_ * ·)
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (S.measures q).compat) (R q)).symm.trans ?_
  change (∫ a, R q (u a) ∂(S.measures p).ν) = _
  simp_rw [hR]

omit [IsAffine H.X.left] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- For a rational conjugacy invariant, slice constancy gives local constancy of
    the sum over any choice of representatives of the stable classes. -/
private theorem sum_locallyConstant (E : Auxiliary θ φ)
    (R : ∀ p : Regular φ, StableRepresentatives φ p) (f : Regular φ → ℂ)
    (hinv : ∀ r s : Regular φ, ∀ g, (rationalTwist φ).conj g r.val = s.val → f r = f s)
    (hloc : ∀ r : Regular φ, ∀ᶠ y in 𝓝 r.val, ∀ s : Regular φ,
      s.val = y → Same r s → f s = f r) :
    IsLocallyConstant (fun p => ∑ t ∈ (R p).reps, f t) := by
  have hJ := E.upstairs.isConnectedReductive
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let U := {y | ∀ q : Regular φ, q.val = y → Same p q →
      ∀ T : StableRepresentatives φ q, ∑ r ∈ (R p).reps, f r = ∑ t ∈ T.reps, f t}
  have hu : U ∈ 𝓝 p.val := sum_near hJ E.innerUp f hinv hloc (R p)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (near hJ E.innerUp p hu)] with r hr
  obtain ⟨y, hy, h, g, hg⟩ := hr
  have hgeo : geometricConjugate φ y r.val := by
    apply (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
    refine ⟨GaloisPointComparison.rationalExtend F (AlgebraicClosure F) J g, ?_⟩
    rw [← StableRepresentatives.conj_ext, hg]
  obtain ⟨m⟩ := r.property
  let q : Regular φ := ⟨y, StableRepresentatives.regular_of_geometric hJ m
    (StableRepresentatives.full_torus hJ E.innerUp m) hgeo.symm⟩
  refine Eq.trans ?_ (hy q rfl h (R q)).symm
  apply (R q).sum_translate (R r) E 1 (by rw [map_one, one_mul]; exact hgeo) f f
  intro t s x hx
  rw [map_one, one_mul] at hx
  exact (hinv s t x hx).symm

end RegularSlice

/-- Local constancy of the stable sums on the strongly regular auxiliary locus. -/
theorem stableLocal : StableLocalStatement.{u} := by
  intro F _ _ _ _ _ H J _ _ _ _ _ θ φ E S coh tm k f
  let g := fun r => S.normalized k r f
  have hinv (r s : Regular φ) (x : rationalPoints J)
      (hx : (rationalTwist φ).conj x r.val = s.val) : g r = g s := by
    have he := S.normalized_translate coh k r s 1 (E.project x)
      (by rw [map_one, one_mul, S.action.lifted, hx])
    simp only [map_one, inv_one, Units.val_one, one_smul] at he
    exact congrArg (fun L => L f) he.symm
  have h := RegularSlice.sum_locallyConstant E S.representatives g hinv
    (RegularSlice.normalized_near S tm k f)
  have he : (fun p => (S.tests k).orbital p f) =
      fun p => ∑ r ∈ (S.representatives p).reps, g r := by
    funext p
    change (∑ r ∈ (S.representatives p).reps, S.normalized k r) f = _
    rw [LinearMap.sum_apply]
  exact (congrArg (fun a : Regular φ → ℂ => IsLocallyConstant a) he).mpr h

end Langlands.Endoscopy.SimultaneousTransfer

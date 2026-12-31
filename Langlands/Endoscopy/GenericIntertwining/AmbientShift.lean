import Langlands.Endoscopy.GenericIntertwining.GalleryIntegrals
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Twist.SmoothPartDefinitions

/-! # Transport of a same-Levi integral by an ambient character -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π σ : Representation ℂ M V}

/-- A change of inducing character extending to the group, invisible on the
compact subgroup and the two radicals. -/
structure AmbientShift (P Q : LeviParabolic M) (K : Subgroup G) (π σ : Representation ℂ M V) where
  χ : Induction.SmoothCharacter ℂ G
  compact : ∀ k ∈ K, χ.toMonoidHom k = 1
  source : ∀ n ∈ P.N, χ.toMonoidHom n = 1
  target : ∀ n ∈ Q.N, χ.toMonoidHom n = 1
  acts : ∀ m : M, ∀ v, (χ.toMonoidHom m.val : ℂ) • π m v = σ m v

namespace AmbientShift
variable (d : P.AmbientShift Q K π σ)

/-- Multiplication by the character, including the half modulus of the given parabolic. -/
def induce (R : LeviParabolic M) (hn : ∀ n ∈ R.N, d.χ.toMonoidHom n = 1) :
    (twist d.χ.toMonoidHom (R.toParabolic.ind π)).Equiv (R.toParabolic.ind σ) := by
  let e : (twist (d.χ.toMonoidHom.comp R.P.subtype)
      (twist R.toParabolic.half.toMonoidHom (π.comp R.split.projection))).Equiv
      (twist R.toParabolic.half.toMonoidHom (σ.comp R.split.projection)) := by
    refine .mk (LinearEquiv.refl ℂ V) ?_
    intro p
    ext v
    have h := hn _ (R.split.projection_inv_mul_mem p)
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    change (d.χ.toMonoidHom p.val : ℂ) • (R.toParabolic.half.toMonoidHom p : ℂ) •
      π (R.split.projection p) v = (R.toParabolic.half.toMonoidHom p : ℂ) • σ (R.split.projection p) v
    rw [← h, smul_comm, d.acts]
  exact (Induction.smoothInductionTwistEquiv R.P d.χ _).trans (Induction.smoothInducedEquiv R.P e)

theorem eval_induce (R : LeviParabolic M) (hn : ∀ n ∈ R.N, d.χ.toMonoidHom n = 1)
    (f : R.toParabolic.sections π) (g : G) :
    R.toParabolic.eval σ (d.induce R hn f) g =
      (d.χ.toMonoidHom g : ℂ) • R.toParabolic.eval π f g := rfl

theorem eval_compact (R : LeviParabolic M) (hn : ∀ n ∈ R.N, d.χ.toMonoidHom n = 1)
    (f : R.toParabolic.sections π) (k : G) (hk : k ∈ K) :
    R.toParabolic.eval σ (d.induce R hn f) k = R.toParabolic.eval π f k := by
  rw [d.eval_induce, d.compact k hk, Units.val_one, one_smul]

variable (A : (P.toParabolic.ind π).IntertwiningMap (Q.toParabolic.ind π))

/-- Conjugation on the actual normalized induction spaces. -/
def transport (d : P.AmbientShift Q K π σ)
    (A : (P.toParabolic.ind π).IntertwiningMap (Q.toParabolic.ind π)) :
    (P.toParabolic.ind σ).IntertwiningMap (Q.toParabolic.ind σ) :=
  (d.induce Q d.target).toIntertwiningMap.comp ((twistIntertwining d.χ.toMonoidHom A).comp
    (d.induce P d.source).symm.toIntertwiningMap)

theorem transport_induce (f : P.toParabolic.sections π) :
    d.transport A (d.induce P d.source f) = d.induce Q d.target (A f) := by
  change d.induce Q d.target (A ((d.induce P d.source).symm (d.induce P d.source f))) = _
  rw [Representation.Equiv.symm_apply_apply]

private def dual (d : P.AmbientShift Q K π σ) (ℓ : SmoothDual σ) : SmoothDual π := by
  let e : (twist (d.χ.toMonoidHom.comp M.subtype) π).Equiv σ := by
    refine .mk (LinearEquiv.refl ℂ V) ?_
    intro m
    ext v
    exact d.acts m v
  exact smoothContragredientTwistEquiv (d.χ.toMonoidHom.comp M.subtype) π
    (d.χ.isOpen_ker.preimage continuous_subtype_val) (contragredientMap e.toIntertwiningMap ℓ)

variable [MeasurableSpace (WeylQuotient P.N Q.N 1)] {μ : Measure (WeylQuotient P.N Q.N 1)}

/-- The quotient, its measure and the descended function at the identity are unchanged. -/
theorem integral (h : P.IntegralAtOne Q π μ A) : P.IntegralAtOne Q σ μ (d.transport A) := by
  intro g
  obtain ⟨f, rfl⟩ := (d.induce P d.source).toLinearEquiv.surjective g
  change HasWeylIntegral σ _ _ _ μ (P.toParabolic.eval σ (d.induce P d.source f)) 1
    (Q.toParabolic.eval σ (d.transport A (d.induce P d.source f)) 1)
  rw [d.transport_induce, d.eval_induce, map_one, Units.val_one, one_smul]
  obtain ⟨F, hF, hi⟩ := h f
  refine ⟨F, ?_, fun ℓ => hi (d.dual ℓ)⟩
  intro n
  rw [hF, d.eval_induce, inv_one, one_mul, mul_one, d.target _ n.property, Units.val_one, one_smul]

theorem eq_transport (hM : IsClosed (M : Set G)) (hs : IsSmooth σ)
    {B : (P.toParabolic.ind σ).IntertwiningMap (Q.toParabolic.ind σ)}
    (ha : P.IntegralAtOne Q π μ A) (hb : P.IntegralAtOne Q σ μ B) : B = d.transport A := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨F, hF, h⟩ := hb.realizes f g
  obtain ⟨H, hH, h'⟩ := (d.integral A ha).realizes f g
  have he : F = H := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => rw [hF, hH]
  rw [← he] at h'
  exact h.unique (Plancherel.StandardIntertwining.compactCofinal hM) hs h'

end AmbientShift
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic

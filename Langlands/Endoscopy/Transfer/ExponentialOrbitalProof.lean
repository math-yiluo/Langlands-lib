import Langlands.Endoscopy.Transfer.ExponentialOrbital
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.Representation.Hecke.TestFunction

/-! # Test functions and cosets under the exponential

Proof of `Exponential.ExponentialOrbitalStatement`: transport of tests through a
clopen exponential chart, and comparison of raw orbital integrals coset by coset. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Weighted QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie
attribute [local instance] actualDescentLieTop actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem transport {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsClosed V)
    (e : U ≃ₜ V) (f : SchwartzBruhat Y) :
    ∃ t : SchwartzBruhat X, Function.support t.val ⊆ U ∧ ∀ x : U, t x.val = f (e x).val := by
  let s := Hecke.TestFunction.pullback e (SchwartzBruhat.restrictClosed hV f)
  refine ⟨SchwartzBruhat.extendZero hU s, SchwartzBruhat.support_extendZero_subset hU s, ?_⟩
  intro x
  rw [SchwartzBruhat.extendZero_apply_subtype]
  rfl

private theorem integral_same {A : Type u} [Group A] [TopologicalSpace A]
    {K M : Subgroup A} (m₁ : Measure (LeftQuotient K)) (ν : Measure (LeftQuotient M))
    (f : LeftQuotient K → ℂ) (t : LeftQuotient M → ℂ) (e : K = M) (he : HEq m₁ ν)
    (h : ∀ g : A, f (Quotient.mk _ g) = t (Quotient.mk _ g)) :
    (∫ q, f q ∂m₁) = ∫ q, t q ∂ν := by
  subst M
  have ht : f = t := funext fun q => Quotient.inductionOn q h
  rw [eq_of_heq he, ht]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {S : Stable E} {L : Chart θ}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType H.X.hom] in
private theorem centralizer (x : L.U) {p : rationalPoints H} (h : (L.exp x).val = p) :
    (rationalTwist θ).centralizer p = stabilizer (rationalPoints H) x.val := by
  subst p
  ext g
  change (rationalTwist θ).conj g (L.exp x).val = (L.exp x).val ↔ _
  rw [L.conj, ← Subtype.ext_iff, L.exp.injective.eq_iff, Subtype.ext_iff]
  exact (Subgroup.inv_mem_iff (stabilizer (rationalPoints H) x.val))

namespace Lift
variable (B : Lift S L)

private def weight (p : rationalPoints J) : ℂ := by
  classical
  exact if h : ∃ c, (E.includeCenter c)⁻¹ * p ∈ B.W then ((S.χ h.choose)⁻¹ : ℂˣ).val else 0

omit [LocallyOfFiniteType J.X.hom] in
private theorem on_translate (c : rationalPoints E.C.toGrp) (p) (hp : p ∈ B.W) :
    B.weight (E.includeCenter c * p) = ((S.χ c)⁻¹ : ℂˣ).val := by
  have h : ∃ d, (E.includeCenter d)⁻¹ * (E.includeCenter c * p) ∈ B.W :=
    ⟨c, by simpa using hp⟩
  have e : S.χ h.choose = S.χ c := by
    have h' := B.overlap (h.choose⁻¹ * c) p hp (by
      simpa [mul_assoc] using h.choose_spec)
    simpa [inv_mul_eq_one] using h'
  rw [weight, dite_eq_left h, e]

omit [LocallyOfFiniteType J.X.hom] in
private theorem translate_iff (p : rationalPoints J) :
    (∃ c, (E.includeCenter c)⁻¹ * p ∈ B.W) ↔ E.project p ∈ L.V := by
  rw [← B.image]
  constructor
  · rintro ⟨c,hc⟩
    have h : E.project (E.includeCenter c) = 1 := by
      change E.includeCenter c ∈ E.project.ker
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    exact ⟨_,hc,by rw [map_mul, map_inv, h, inv_one, one_mul]⟩
  · rintro ⟨q,hq,h⟩
    have hker : p * q⁻¹ ∈ E.project.ker := by
      change E.project (p * q⁻¹) = 1
      rw [map_mul, map_inv, h, mul_inv_cancel]
    rw [S.action.kernel] at hker
    obtain ⟨c,hc⟩ := hker
    exact ⟨c, by simpa [hc, mul_assoc] using hq⟩

private theorem weight_local : IsLocallyConstant B.weight := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  by_cases h : E.project p ∈ L.V
  · obtain ⟨c,hc⟩ := (B.translate_iff p).mpr h
    refine ⟨(fun q => E.includeCenter c * q) '' B.W,
      isOpenMap_mul_left _ _ B.isOpen, ⟨_,hc, mul_inv_cancel_left _ _⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    change B.weight (E.includeCenter c * q) = B.weight p
    rw [B.on_translate c q hq, ← B.on_translate c _ hc, mul_inv_cancel_left]
  · refine ⟨E.project ⁻¹' (L.V)ᶜ, L.target.1.isOpen_compl.preimage E.continuous_project, h, ?_⟩
    intro q hq
    rw [weight, weight, dite_eq_right (mt (B.translate_iff q).mp hq), dite_eq_right (mt (B.translate_iff p).mp h)]

omit [LocallyOfFiniteType J.X.hom] in
private theorem weight_left (c : rationalPoints E.C.toGrp) (p : rationalPoints J) :
    B.weight (E.includeCenter c * p) = ((S.χ c)⁻¹ : ℂˣ).val * B.weight p := by
  by_cases h : ∃ d, (E.includeCenter d)⁻¹ * p ∈ B.W
  · obtain ⟨d, hd⟩ := h
    have e : p = E.includeCenter d * ((E.includeCenter d)⁻¹ * p) := by simp
    conv => lhs; rw [e, ← mul_assoc, ← map_mul, B.on_translate _ _ hd]
    conv => rhs; rw [e, B.on_translate _ _ hd]
    simp [mul_comm]
  · have h' : ¬∃ d, (E.includeCenter d)⁻¹ * (E.includeCenter c * p) ∈ B.W := by
      rintro ⟨d,hd⟩
      exact h ⟨c⁻¹ * d, by simpa [mul_assoc] using hd⟩
    rw [weight, weight, dite_eq_right h', dite_eq_right h, mul_zero]

private theorem liftTest (t : SchwartzBruhat (RationalLie.Space H)) :
    ∃ f : E.testSpace S.χ, (∀ p, f.val p ≠ 0 → E.project p ∈ L.V) ∧
      ∀ p ∈ B.W, ∀ x : L.U, (L.exp x).val = E.project p → f.val p = t x.val := by
  obtain ⟨s,hs,he⟩ := transport L.target.2 L.source.1 L.exp.symm t
  let f := fun p => B.weight p * s (E.project p)
  have hf (p) (h : f p ≠ 0) : E.project p ∈ Function.support s :=
    fun hz => h (by simp [f, hz])
  have mem : f ∈ E.testSpace S.χ := by
    refine ⟨B.weight_local.comp₂ (s.locallyConstant.comp_continuous E.continuous_project)
      (· * ·), ?_, Function.support s, Hecke.TestFunction.isCompact_support s, hf⟩
    intro c p
    have h : E.project (E.includeCenter c) = 1 := by
      change E.includeCenter c ∈ E.project.ker
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    simp only [f, B.weight_left, map_mul, h, one_mul, mul_assoc]
  refine ⟨⟨f,mem⟩,fun p hp => hs (hf p hp), ?_⟩
  intro p hp x hx
  have w : B.weight p = 1 := by simpa using B.on_translate 1 p hp
  change B.weight p * s (E.project p) = t x.val
  rw [w, one_mul, ← hx, he (L.exp x), L.exp.symm_apply_apply]

end Lift

set_option maxHeartbeats 600000 in
theorem exponentialOrbital : ExponentialOrbitalStatement.{u} := by
  classical
  constructor
  · intro F _ _ _ _ _ G _ _ _ α D L hω f
    have : T2Space F := Langlands.BruhatTits.localField_t2Space F
    have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
    let b := Module.finBasis F (RationalLie.Space G)
    let e : RationalLie.Space G ≃ₜ (Fin (Module.finrank F (RationalLie.Space G)) → F) :=
      { b.equivFun.toEquiv with
        continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
        continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
    have : T2Space (RationalLie.Space G) := e.isEmbedding.t2Space
    obtain ⟨t,ht,he⟩ := transport L.source.2 L.target.1 L.exp f
    refine ⟨t,ht,he,?_⟩
    intro p x hx
    have eq := centralizer (L := L) x hx
    refine ⟨eq, fun ν hm => ?_⟩
    change orbital (rationalTwist α) p.val le_rfl (D.full p) D.ω f = _
    unfold orbital ActionOrbital.orbitalIntegral
    refine integral_same _ _ _ _ eq hm ?_
    intro g
    have ker : (rationalTwist α).centralizer p.val ≤ D.ω.ker := by simp [hω]
    rw [weightedOrbit, dite_eq_left ker, descend_mk, hω]
    change 1 * f ((rationalTwist α).conj g p.val) = t (g⁻¹ • x.val)
    rw [one_mul, ← hx, L.conj]
    exact (he ⟨_,L.inv g x⟩).symm
  · intro F _ _ _ _ _ H J _ _ _ _ _ θ φ E S L B t
    obtain ⟨f,hf,he⟩ := B.liftTest t
    refine ⟨f,hf,?_⟩
    intro p hp x hx
    refine ⟨he p hp x hx, ?_⟩
    intro r ν hn hm
    unfold auxiliaryOrbital ActionOrbital.orbitalIntegral
    refine integral_same _ _ _ _ (hn.trans (centralizer (L := L) x hx)) hm ?_
    intro g
    change f.val (S.action.act g p) = t (g⁻¹ • x.val)
    refine he _ (B.inv g p hp) ⟨_,L.inv g x⟩ ?_
    rw [S.action.projects, ← hx, L.conj]

end Langlands.Endoscopy.Transfer.Exponential

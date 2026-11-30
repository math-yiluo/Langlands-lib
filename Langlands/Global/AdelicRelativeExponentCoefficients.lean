import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSigns
import Langlands.Global.AdelicRelativeExponentAxis
import Langlands.Global.AdelicSiegelSplitRays
import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Relative simple-root coefficients from character values on split rays -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints RealTorusSpace PositiveRealTorus AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Param(" J ")" => ComplexCharacterParameter F (fam.P J)

/-- Character norms at a parabolic point can be computed in the ambient torus
parameter when the point has the same image as a torus point. -/
private theorem norm_parameterPower_eq_exp_torusPairing (J : Idx)
    (mu : Param(J)) (x : AdelicGroupPoints F (fam.P J)) (t : AdelicGroupPoints F fam.T.toGrp)
    (ht : map F (fam.P J) G (fam.p J) x = map F fam.T.toGrp G fam.i t) :
    ‖parameterPower F (fam.P J) mu x‖ =
      Real.exp (realParameterPairing F fam.T.toGrp
        (fam.chamberEmbedding J (parameterRealPart F (fam.P J) mu)) (characterLog F fam.T.toGrp t)) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let m := fam.torus J ≫ fam.l J
  have hm : m ≫ fam.p J = fam.i := by simpa only [m, Category.assoc] using fam.torus_comp J
  have hx : x = map F fam.T.toGrp (fam.P J) m t := by
    apply (isClosedEmbedding_map F (fam.P J) G (fam.p J)).injective
    rw [← map_comp_apply_of_hom, hm]
    exact ht
  rw [hx, parameterPower, Complex.norm_exp, complexParameterPairing_re, characterLog_map,
    ← realParameterPairing_pullback]
  have h (u : RealCharacterParameter F (fam.P J)) :
      realCharacterParameterPullback m u = fam.chamberEmbedding J u := by
    induction u using TensorProduct.inductionOn with
    | tmul t χ => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h]

/-- Let `Q ≤ I` be standard indices and let `r` assign to each simple relative root a
point of the positive Siegel torus whose root logarithms vanish at the other simple roots
and are positive at its own root. A normalized parameter `mu` of `P_Q` has strictly negative
relative simple-root coefficients when its character has norm one at every point of the
positive split component of `P_Q` with the same image in `G(𝔸)` as a point of the positive
split component of `P_I`, and norm strictly below one at a point of the positive split
component of `P_Q` with the image of `r α` for each simple root `α ∈ I \ Q`. -/
def RelativeExponentCoefficientsOfRaysStatement : Prop :=
  ∀ (I Q : Idx), Q ≤ I → ∀ [Fintype (fam.OmittedLeviSimpleRoot I Q)]
    (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T)
    (r : Δ → intrinsicSubgroup F T₀),
    (∀ α β : Δ, β ≠ α → characterLog F T₀.toGrp (r α).val (j ≫ β.val) = 0) →
    (∀ α : Δ, 0 < characterLog F T₀.toGrp (r α).val (j ≫ α.val)) →
    ∀ mu : Param(Q),
    (∀ (a : fam.positiveSplitComponent I) (b : fam.positiveSplitComponent Q),
      map F (fam.P Q) G (fam.p Q) b.val = map F (fam.P I) G (fam.p I) a.val →
        ‖parameterPower F (fam.P Q) mu b.val‖ = 1) →
    ∀ b : fam.OmittedLeviSimpleRoot I Q → fam.positiveSplitComponent Q,
    (∀ α, map F (fam.P Q) G (fam.p Q) (b α).val = positiveMap F G fam.T fam.i T₀ j (r α.val)) →
    (∀ α, ‖parameterPower F (fam.P Q) mu (b α).val‖ < 1) →
    fam.HasNegativeRelativeExponentCoefficients I Q mu

set_option maxHeartbeats 1800000 in
theorem relativeExponentCoefficientsOfRays : fam.RelativeExponentCoefficientsOfRaysStatement := by
  intro I Q hQI _ T₀ j r hoff hpos mu hunit b hb hstrict
  classical
  let u : Vstar fam.T := fam.chamberEmbedding Q (parameterRealPart F (fam.P Q) mu)
  let res (J : Idx) := rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f J))
  have hu : res I u = 0 := by
    have ha := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
    let : Module.Free ℤ (rationalCharacters (fam.A I).toGrp) :=
      (TorusSurjectionIsogenySection.characterLattice_free_finite ha).1
    apply realParameterPairing_left_eq_zero (F := F)
    intro H
    obtain ⟨x, hx, hlog⟩ := exists_characterLog_eq ha H
    let a : fam.positiveSplitComponent I :=
      ⟨map F (fam.A I).toGrp (fam.P I) (fam.a I ≫ fam.l I) x, ⟨x, hx, rfl⟩⟩
    obtain ⟨b, hab, -⟩ := fam.exists_positiveSplitComponent_lift_with_values hQI a
    let t := map F (fam.A I).toGrp fam.T.toGrp (CommGroupScheme.groupHom (fam.f I)) x
    have ht : map F (fam.P Q) G (fam.p Q) b.val = map F fam.T.toGrp G fam.i t := by
      rw [hab]
      change map F (fam.P I) G (fam.p I) (map F (fam.A I).toGrp (fam.P I) (fam.a I ≫ fam.l I) x) = _
      rw [← map_comp_apply_of_hom, Category.assoc, ← (fam.isCompatible I).factor_comp,
        map_comp_apply_of_hom]
    have h := (fam.norm_parameterPower_eq_exp_torusPairing Q mu b.val t ht).symm.trans (hunit a b hab)
    rw [Real.exp_eq_one_iff] at h
    change realParameterPairing F fam.T.toGrp u (characterLog F fam.T.toGrp t) = 0 at h
    have heq (w : Vstar fam.T) :
        realCharacterParameterPullback (CommGroupScheme.groupHom (fam.f I)) w = res I w := by
      induction w using TensorProduct.inductionOn with
      | tmul t χ => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    simpa only [t, characterLog_map, hlog, ← realParameterPairing_pullback, heq] using h
  let : Fintype ↥I.val :=
    ((fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset I.property).fintype
  let v (α : I.val) : Vstar fam.T := (1 : ℝ) ⊗ₜ[ℤ] α.val
  have hrange : Set.range v = (fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' I.val := by
    ext y
    constructor
    · rintro ⟨⟨α, hα⟩, rfl⟩
      exact ⟨α, hα, rfl⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨⟨α, hα⟩, rfl⟩
  have hspan : u ∈ Submodule.span ℝ (Set.range v) := by
    rw [hrange, ← fam.ker_restrictReal_splitComponent I]
    exact LinearMap.mem_ker.mpr hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hsum : u = ∑ α : I.val, c α ⊗ₜ[ℤ] α.val := by
    rw [← hc]
    simp only [v, smul_tmul', smul_eq_mul, mul_one]
  have hneg (α : fam.OmittedLeviSimpleRoot I Q) : c ⟨α.val.val, α.property.1⟩ < 0 := by
    let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (r α.val).val
    have ht : map F (fam.P Q) G (fam.p Q) (b α).val = map F fam.T.toGrp G fam.i t := by
      rw [hb α]
      change map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) (r α.val).val = _
      rw [map_comp_apply_of_hom]
    have h := hstrict α
    rw [fam.norm_parameterPower_eq_exp_torusPairing Q mu _ t ht, Real.exp_lt_one_iff] at h
    change realParameterPairing F fam.T.toGrp u (characterLog F fam.T.toGrp t) < 0 at h
    rw [hsum] at h
    simp only [map_sum, LinearMap.sum_apply] at h
    have htlog (β : I.val) :
        characterLog F fam.T.toGrp t β.val = characterLog F T₀.toGrp (r α.val).val (j ≫ β.val) := by
      rw [characterLog_map]
      rfl
    have hpair (β : I.val) : realParameterPairing F fam.T.toGrp (c β ⊗ₜ[ℤ] β.val)
        (characterLog F fam.T.toGrp t) = c β * characterLog F T₀.toGrp (r α.val).val (j ≫ β.val) := by
      change c β * characterLog F fam.T.toGrp t β.val = _
      rw [htlog]
    simp_rw [hpair] at h
    rw [Finset.sum_eq_single (⟨α.val.val, α.property.1⟩ : I.val)] at h
    · exact neg_of_mul_neg_left h (hpos α.val).le
    · intro β _ hβα
      rw [hoff α.val ⟨β.val, I.property β.property⟩
        (fun hEq => hβα (Subtype.ext (congrArg (fun (q : Δ) => q.val) hEq))), mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  let X := {α : I.val // α.val ∉ Q.val}
  let e : fam.OmittedLeviSimpleRoot I Q ≃ X :=
    { toFun := fun α => ⟨⟨α.val.val, α.property.1⟩, α.property.2⟩
      invFun := fun α => ⟨⟨α.val.val, I.property α.val.property⟩, α.val.property, α.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  refine ⟨fun α => c (e α).val, hneg, ?_⟩
  rw [show fam.chamberEmbedding Q (parameterRealPart F (fam.P Q) mu) = u from rfl, hsum, map_sum, map_sum]
  change (∑ α : I.val, res Q (c α ⊗ₜ[ℤ] α.val)) =
    ∑ α : fam.OmittedLeviSimpleRoot I Q, res Q (c (e α).val ⊗ₜ[ℤ] α.val.val)
  have he : (∑ α : fam.OmittedLeviSimpleRoot I Q, res Q (c (e α).val ⊗ₜ[ℤ] α.val.val)) =
      ∑ α : X, res Q (c α.val ⊗ₜ[ℤ] α.val.val) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  have hzero : ∑ α : {α : I.val // ¬ α.val ∉ Q.val}, res Q (c α.val ⊗ₜ[ℤ] α.val.val) = 0 := by
    apply Finset.sum_eq_zero
    intro α _
    have ha := fam.selectedRoot_restrict_splitComponent_eq_zero Q (not_not.mp α.property)
    dsimp only [res]
    rw [rationalCharacterRestrictReal_tmul]
    change c α.val ⊗ₜ[ℤ] (fam.f Q ≫ α.val.val) = 0
    rw [ha, tmul_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun α : I.val => α.val ∉ Q.val)
    (fun α => res Q (c α ⊗ₜ[ℤ] α.val)), hzero, add_zero]

end Langlands.Global.StandardParabolicFamily

import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.LinearAlgebra.GMFamiliesRoots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Arthur's splitting formula at zero with an exponential factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Filter Classical
open scoped Topology ContDiff

universe u

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)

/-- Points `H_P ∈ 𝔞_M`, `P ∈ 𝓟(M)`, forming a `(G, M)`-orthogonal set (Arthur 2005, §17, p.94):
`H_P − H_{P'}` is a real multiple of the vector `v` of the restricted root along which the
chambers `P` and `P'` are adjacent. No sign condition is imposed. -/
def IsOrthogonalHeights (H : Finset E → a) : Prop :=
  ∀ S ∈ parabolics R a, ∀ S' ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S S' v →
    ∃ r : ℝ, H S - H S' = r • v

/-- The number `c_M = c_M(0)` of a `(G, M)`-family: the limit at `0` of
`c_M(iΛ) = ∑_P c_P(iΛ) θ_P(iΛ)⁻¹` along the parameters where no `θ_P` vanishes. -/
def familyZeroValue (c : Finset E → StrongDual ℝ a → ℂ) : ℂ :=
  limUnder (𝓝[weightRegular R a] 0) (cM R a c)

/-- The parameters `Λ` at which none of the denominators `θ̂_Q^{Q'}` and `θ_{Q'}` in the
formula `GMFamily.dPrime` for `d'_Q` vanishes. -/
def primeRegular (Q : Finset E) : Set (StrongDual ℝ a) :=
  {Λ | ∀ Q' ∈ (faces R a).filter (· ⊆ Q),
    thetaHat (Q ∩ leviRoots R Q') (restrictParam a (faceSpace R a Q) Λ) ≠ 0 ∧
      theta (faceSpace R a Q') Q' (restrictParam a (faceSpace R a Q') Λ) ≠ 0}

/-- Waldspurger's function `u_Q` (Waldspurger 2009, §4.7): for a face `Q ∈ 𝓕(M)` and a point
`X ∈ 𝔞_M`, the value at `0` of Arthur's function `d'_Q` (Arthur 1981, §6) for the
`(G, M)`-family `d_P(iΛ) = exp(−iΛ(X))` of the constant heights `X`, taken as the limit along
`primeRegular`. Only the projection of `X` to `𝔞_Q = faceSpace R a Q` enters `d'_Q`. -/
def splittingFunction (Q : Finset E) (X : a) : ℂ :=
  limUnder (𝓝[primeRegular R a Q] 0) (dPrime R a (heightFamily a fun _ => X) Q)

/-- The height of a family `H` at a face `Q`: the point `H_P` of a chosen chamber `P ⊇ Q`
(`0` if there is none). For an orthogonal set the projection `H_Q` of `H_P` to `𝔞_Q` does not
depend on the choice of `P`. -/
def faceHeight (H : Finset E → a) (Q : Finset E) : a :=
  if h : ∃ P ∈ parabolics R a, Q ⊆ P then H h.choose else 0

/-- Waldspurger's relative function `u^Q_{Q'}` (Waldspurger 2009, §4.7), for faces `Q' ⊆ Q`
of the parabolic subgroups with Levi component containing `M` (as groups; `Q ⊆ Q'` as sets of
positive roots): the function `u` of the Levi component of `Q`, whose roots are
`leviRoots R Q`, at the face `Q' ∩ leviRoots R Q` of `Q' ∩ M_Q`. -/
def relativeSplittingFunction (Q Q' : Finset E) (X : a) : ℂ :=
  splittingFunction (leviRoots R Q) a (Q' ∩ leviRoots R Q) X

/-- The weight `twistedWeight R a H` is the number of the exponential family of `H`. -/
theorem twistedWeight_eq_familyZeroValue (H : Finset E → a) :
    twistedWeight R a H = familyZeroValue R a (heightFamily a H) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The exponential family of a sum of heights is the product of the exponential families. -/
theorem heightFamily_add (H K : Finset E → a) :
    heightFamily a (H + K) = familyMul a (heightFamily a H) (heightFamily a K) := by
  funext S Λ
  simp only [heightFamily, Pi.add_apply, map_add, Complex.ofReal_add, mul_add, neg_add,
    Complex.exp_add, familyMul]

/-- The exponential family of an orthogonal set is a `(G, M)`-family. -/
theorem isFamily_heightFamily_of_orthogonalHeights {H : Finset E → a} (hH : IsOrthogonalHeights R a H) :
    IsFamily R a (heightFamily a H) := by
  refine ⟨fun S _ => ?_, fun S hS S' hS' v hadj Λ hΛ => ?_⟩
  · have h₁ : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => Λ (H S)) :=
      contDiff_id.clm_apply contDiff_const
    have hev : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => ((Λ (H S) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp h₁
    exact Complex.contDiff_exp.comp (contDiff_const.mul hev).neg
  · obtain ⟨r, hr⟩ := hH S hS S' hS' v hadj
    have h : Λ (H S) = Λ (H S') := by
      have := congrArg Λ hr
      rw [map_sub, map_smul, hΛ, smul_zero, sub_eq_zero] at this
      exact this
    simp only [heightFamily, h]

omit [FiniteDimensional ℝ E] in
/-- The face `∅` (the group `G` itself) belongs to `𝓕(M)`. -/
theorem empty_mem_faces : (∅ : Finset E) ∈ faces R a :=
  Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset R, 0, a.zero_mem, by simp [posSet]⟩

/-- `θ̂` of the empty set of roots is `1`. -/
theorem thetaHat_empty {b : Submodule ℝ E} (Λ : StrongDual ℝ b) :
    thetaHat (∅ : Finset E) Λ = 1 := by
  have : IsEmpty (simpleRoots b (∅ : Finset E)) :=
    ⟨fun v => by simpa [simpleRoots, restrictedRoots] using v.2⟩
  simp [thetaHat, gramVolume, Matrix.det_isEmpty, Finset.univ_eq_empty]

/-- `θ` of the empty set of roots is `1`. -/
theorem theta_empty (b : Submodule ℝ E) (Λ : StrongDual ℝ b) :
    theta b (∅ : Finset E) Λ = 1 := by
  have : IsEmpty (simpleRoots b (∅ : Finset E)) :=
    ⟨fun v => by simpa [simpleRoots, restrictedRoots] using v.2⟩
  simp [theta, thetaOf, gramVolume, Matrix.det_isEmpty, Finset.univ_eq_empty]

/-- **`u_G = 1`.** At the face `∅` (the group `G`) the function `u` is the constant `1`
(Waldspurger 2009, §4.7: `u^Q_Q = 1`). -/
theorem splittingFunction_empty (X : a) : splittingFunction R a ∅ X = 1 := by
  obtain ⟨p, hp⟩ := exists_isRegular R a
  have hP : posSet R p ∈ parabolics R a :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), p, hp, rfl⟩
  have hfaces : (faces R a).filter (· ⊆ (∅ : Finset E)) = {∅} := by
    ext Q
    simp only [Finset.mem_filter, Finset.subset_empty, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨empty_mem_faces R a, rfl⟩
  have hreg : primeRegular R a ∅ = Set.univ := by
    ext Λ
    simp only [primeRegular, hfaces, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    rintro Q' rfl
    simp [thetaHat_empty, theta_empty]
  set L := a.orthogonalProjectionOnto.comp ((faceSpace R a ∅).starProjection.comp a.subtypeL)
  have hd : dPrime R a (heightFamily a fun _ => X) ∅ =
      fun Λ => Complex.exp (-(Complex.I * ((Λ (L X) : ℝ) : ℂ))) := by
    funext Λ
    rw [dPrime, hfaces, Finset.sum_singleton, famRestrict,
      dite_eq_left_of_eq_true (eq_true ⟨_, hP, Finset.empty_subset _⟩)]
    simp only [Finset.empty_inter, thetaHat_empty, theta_empty, inv_one, mul_one, tsub_self,
      pow_zero, one_mul, heightFamily]
    rfl
  rw [splittingFunction, hreg, nhdsWithin_univ, hd]
  apply Tendsto.limUnder_eq
  have hc : Continuous fun Λ : StrongDual ℝ a =>
      Complex.exp (-(Complex.I * ((Λ (L X) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.clm_apply continuous_const))).neg)
  simpa using hc.tendsto 0

end Splitting

/-- **Waldspurger 2009, §4.7, formula (4), Euclidean form.** Let `R` be a root set in the
Euclidean space `E` and `a = 𝔞_M` a Levi space. For a `(G, M)`-family `{c_P}` and a
`(G, M)`-orthogonal set `{H_P}`, the number of the product of `{c_P}` with the exponential family
`exp(−iΛ(H_P))` is
`∑_{Q ∈ 𝓕(M)} c_M^Q · u_Q(H_Q)`,
where `c_M^Q` is the number of the family `S ↦ c_{Q ∪ S}` of the chambers `S` of the Levi
component of `Q` and `u_Q = splittingFunction R a Q` is evaluated at the height of `H` at `Q`.
Waldspurger's relative form for `(Q, M)`-families is the instance in which `R` is the root set
`leviRoots R Q` of the Levi component of `Q`. -/
def SplittingAtZeroStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamily R a c →
    ∀ H : Finset E → a, IsOrthogonalHeights R a H →
      familyZeroValue R a (familyMul a c (heightFamily a H)) =
        ∑ Q ∈ faces R a, familyZeroValue (leviRoots R Q) a (fun S => c (Q ∪ S)) *
          splittingFunction R a Q (faceHeight R a H Q)

/-- **Waldspurger 2009, §4.7, formula (5), Euclidean form**, as a consequence of formula (4):
for orthogonal sets `{H_P}` and `{K_P}`, the weight of `H + K` is
`∑_{Q ∈ 𝓕(M)} v_M^Q(H) · u_Q(K_Q)`, with `v_M^Q(H)` the weight of the Levi component of `Q` at
the heights `S ↦ H_{Q ∪ S}`. -/
theorem twistedWeight_add_of_splitting (hS : SplittingAtZeroStatement.{u})
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {H K : Finset E → a} (hH : IsOrthogonalHeights R a H) (hK : IsOrthogonalHeights R a K) :
    twistedWeight R a (H + K) =
      ∑ Q ∈ faces R a, twistedWeight (leviRoots R Q) a (fun S => H (Q ∪ S)) *
        splittingFunction R a Q (faceHeight R a K Q) := by
  rw [twistedWeight_eq_familyZeroValue, heightFamily_add,
    hS R a hR ha _ (isFamily_heightFamily_of_orthogonalHeights R a hH) K hK]
  rfl

end Langlands.Endoscopy.Weighted

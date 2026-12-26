import Langlands.Endoscopy.GenericIntertwining.RemovableEntry
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction
import Langlands.Endoscopy.GenericIntertwining.LeviSpecialization
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Bounded tests from the Plancherel identity and adjointness -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Every vector has a finite meromorphic expansion near zero. -/
def MeromorphicVectors (A : ℂ → U →ₗ[ℂ] V) : Prop :=
  ∀ x, ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (v : Fin n → V),
    (∀ i, MeromorphicAt (a i) 0) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z x = ∑ i, a i z • v i

variable {A : ℂ → U →ₗ[ℂ] V} {B : ℂ → V →ₗ[ℂ] U}

theorem MeromorphicVectors.test (hA : MeromorphicVectors A) (ℓ : ℂ → Module.Dual ℂ V)
    (hℓ : ∀ v, MeromorphicAt (fun z => ℓ z v) 0) (x : U) :
    MeromorphicAt (fun z => ℓ z (A z x)) 0 := by
  obtain ⟨n, a, v, ha, he⟩ := hA x
  have hm : MeromorphicAt (fun z => ∑ i, a i z * ℓ z (v i)) 0 :=
    MeromorphicAt.fun_sum fun i _ => (ha i).mul (hℓ (v i))
  apply hm.congr
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul, smul_eq_mul]

/-- An accumulating product identity extends as a punctured germ on each
scalar test. The test may be chosen after fixing the vector. -/
theorem MeromorphicVectors.product (hA : MeromorphicVectors A) (hB : MeromorphicVectors B)
    {c : ℂ → ℂ} (hc : MeromorphicAt c 0)
    (h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, B z (A z x) = c z • x)
    (x : U) (ℓ : Module.Dual ℂ U) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℓ (B z (A z x)) = c z * ℓ x := by
  have h₁ : MeromorphicAt (fun z => ℓ (B z (A z x))) 0 :=
    hA.test (fun z => ℓ.comp (B z))
      (fun v => hB.test (fun _ => ℓ) (fun _ => analyticAt_const.meromorphicAt) v) x
  have h₂ : MeromorphicAt (fun z => c z * ℓ x) 0 := hc.mul analyticAt_const.meromorphicAt
  apply (h₁.frequently_eq_iff_eventuallyEq h₂).mp
  exact h.mono fun z hz => by rw [hz x, map_smul, smul_eq_mul]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The unnormalized maps are adjoint and the two normalizers have
equal absolute values along a set accumulating at zero. -/
def AdjointTests (e : U →ₗ[ℂ] E) (f : V →ₗ[ℂ] F)
    (A : ℂ → U →ₗ[ℂ] V) (B : ℂ → V →ₗ[ℂ] U) (r t : ℂ → ℂ) : Prop :=
  ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖t z‖ = ‖r z‖ ∧
    ∀ x y, ⟪f (A z x), f y⟫_ℂ = ⟪e x, e (B z y)⟫_ℂ

private theorem norm_pair (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

theorem AdjointTests.bounded {e : U →ₗ[ℂ] E} {f : V →ₗ[ℂ] F} {r t : ℂ → ℂ}
    (ha : AdjointTests e f A B r t) (hf : Function.Injective f)
    (hA : MeromorphicVectors A) (hB : MeromorphicVectors B)
    (hr : MeromorphicAt r 0) (ht : MeromorphicAt t 0)
    (h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, B z (A z x) = (t z * r z) • x) :
    BoundedTests (fun z => (r z)⁻¹ • A z) := by
  intro x y hy
  refine ⟨(innerSL ℂ (f y)).toLinearMap.comp f, inner_self_ne_zero.mpr ?_,
    ‖f y‖ * ‖e x‖, ?_⟩
  · exact fun hfy => hy (hf (hfy.trans (map_zero f).symm))
  have hp := hA.product hB (ht.mul hr) h x ((innerSL ℂ (e x)).toLinearMap.comp e)
  refine (ha.and_eventually hp).mono ?_
  rintro z ⟨⟨hz, had⟩, he⟩
  change ⟪e x, e (B z (A z x))⟫_ℂ = t z * r z * ⟪e x, e x⟫_ℂ at he
  have hn := congrArg norm ((had x (A z x)).trans he)
  rw [norm_pair, norm_mul, norm_mul, hz, norm_pair, ← sq, ← mul_pow] at hn
  have hnorm : ‖f (A z x)‖ = ‖r z‖ * ‖e x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hn
  change ‖⟪f y, f ((r z)⁻¹ • A z x)⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [map_smul, norm_smul, hnorm, norm_inv]
  by_cases hzero : r z = 0
  · simp [hzero]
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hzero)]

end CompactTesting

open CompactTesting

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {π : ℂ → Representation ℂ M V} {P Q : LeviParabolic M}

theorem LeviParabolic.FlatPicture.meromorphicVectors
    (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (hJ : P.MeromorphicEntry Q K π J) : MeromorphicVectors (X.operator Y J) := by
  intro x
  simpa only [inv_one, one_smul] using
    X.expansion Y J hJ (r := fun _ => 1) analyticAt_const.meromorphicAt x

namespace SameLeviFamily

variable {S : Set (LeviParabolic M)} {J : ∀ z, SameLeviFamily M (π z)}
    {r : ℂ → LeviParabolic M → LeviParabolic M → ℂ}

theorem PlancherelOn.product (hp : PlancherelOn S π J r)
    (X : P.FlatPicture K π) (Y : Q.FlatPicture K π) (hP : P ∈ S) (hQ : Q ∈ S) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x,
      Y.operator X (fun t => J t Q P) z (X.operator Y (fun t => J t P Q) z x) =
        (r z Q P * r z P Q) • x := by
  obtain ⟨O, ho, hd, he⟩ := hp P hP Q hQ
  refine (RationalWeyl.frequent_open (U := Set.univ) univ_mem ho (fun z _ => hd z)).mono ?_
  intro z hz x
  change (X.fiber z).symm (J z Q P (Y.fiber z ((Y.fiber z).symm (J z P Q (X.fiber z x))))) = _
  rw [LinearEquiv.apply_symm_apply, he z hz, map_smul, LinearEquiv.symm_apply_apply]

theorem exists_normalizedValue_of_adjoint
    (X : ∀ P ∈ S, P.FlatPicture K π) (hX : ∀ P hP, (X P hP).RegularAction)
    (hJ : SameLeviFamily.MeromorphicOn K S π J)
    (hr : ∀ P ∈ S, ∀ Q ∈ S, MeromorphicAt (fun z => r z P Q) 0)
    (hp : PlancherelOn S π J r)
    {E : LeviParabolic M → Type*} [∀ P, NormedAddCommGroup (E P)]
    [∀ P, InnerProductSpace ℂ (E P)]
    (e : ∀ P ∈ S, P.toParabolic.sections (π 0) →ₗ[ℂ] E P)
    (hi : ∀ P hP, Function.Injective (e P hP))
    (ha : ∀ P hP Q hQ, AdjointTests (e P hP) (e Q hQ)
      ((X P hP).operator (X Q hQ) (fun t => J t P Q))
      ((X Q hQ).operator (X P hP) (fun t => J t Q P))
      (fun z => r z P Q) (fun z => r z Q P)) :
    ∃ R, IsNormalizedValue K S π J r 0 R := by
  apply exists_normalizedValue_of_boundedTests X hX hJ hr
  intro P hP Q hQ
  exact (ha P hP Q hQ).bounded (hi Q hQ)
    ((X P hP).meromorphicVectors (X Q hQ) _ (hJ P hP Q hQ))
    ((X Q hQ).meromorphicVectors (X P hP) _ (hJ Q hQ P hP))
    (hr P hP Q hQ) (hr Q hQ P hP) (hp.product (X P hP) (X Q hQ) hP hQ)

set_option maxHeartbeats 700000 in
/-- For unramified curves the height conditions and analyticity of the
parameters suffice for both fixed pictures and regular actions. -/
theorem exists_normalizedValue_unramified {ι : Type*} [Fintype ι]
    {H : M →* _root_.Multiplicative (ι → ℤ)} (π₀ : Representation ℂ M V)
    (q : ℝ) (s : ℂ → ι → ℂ) (hs : ∀ i, AnalyticAt ℂ (fun z => s z i) 0)
    (d : ∀ P ∈ S, P.HeightData K H)
    {T : ∀ z, SameLeviFamily M (unramifiedTwist π₀ H q (s z))}
    (hT : SameLeviFamily.MeromorphicOn K S (fun z => unramifiedTwist π₀ H q (s z)) T)
    (hr : ∀ P ∈ S, ∀ Q ∈ S, MeromorphicAt (fun z => r z P Q) 0)
    (hp : PlancherelOn S (fun z => unramifiedTwist π₀ H q (s z)) T r)
    {E : LeviParabolic M → Type*} [∀ P, NormedAddCommGroup (E P)]
    [∀ P, InnerProductSpace ℂ (E P)]
    (e : ∀ P ∈ S, P.toParabolic.sections (unramifiedTwist π₀ H q (s 0)) →ₗ[ℂ] E P)
    (hi : ∀ P hP, Function.Injective (e P hP))
    (ha : ∀ P hP Q hQ, AdjointTests (e P hP) (e Q hQ)
      (((d P hP).picture π₀ q s).operator ((d Q hQ).picture π₀ q s) (fun t => T t P Q))
      (((d Q hQ).picture π₀ q s).operator ((d P hP).picture π₀ q s) (fun t => T t Q P))
      (fun z => r z P Q) (fun z => r z Q P)) :
    ∃ R, IsNormalizedValue K S (fun z => unramifiedTwist π₀ H q (s z)) T r 0 R :=
  exists_normalizedValue_of_adjoint (π := fun z => unramifiedTwist π₀ H q (s z))
    (J := T) (S := S) (r := r) (E := E) (K := K) (fun P hP => (d P hP).picture π₀ q s)
    (fun P hP => (d P hP).regular π₀ q s hs) hT hr hp e hi ha

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining

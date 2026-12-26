import Langlands.Endoscopy.Weighted.OrdinaryPositivity
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVerticesProof

/-! # Positivity of ordinary heights from extremal lines: proof

The theorem `ordinaryPositivity` proves `OrdinaryPositivityStatement`. The
ordinary height of `p * k`, for `p` in a parabolic of an Iwasawa family and `k`
in its compact open subgroup, is the projected local height of the Levi
component of `p` (the vertex clause of `iwasawaVertices`). The norm of an
extremal line is evaluated from this factorization, and positivity follows by
moving to the projection kernel of the second chamber of a wall.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily CentralProjection

universe t e d y w z

section Heights

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {R : Finset E} {a : Submodule ℝ E}

/-- The ordinary height of `p * k` at the chamber of `p` is the projected local
height of the Levi component of `p`. -/
private lemma ordinaryHeight_mul_compact (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a)
    (S : ↥(parabolics R a)) (p : A.par S) (k : D) (hk : k ∈ A.K) :
    ordinaryHeight A π (p.val * k) S.val = π (localHeight M (A.proj S p)).toAdd := by
  classical
  let : MeasurableSpace a := borel a
  let : BorelSpace a := ⟨rfl⟩
  have he := (iwasawaVertices.{t,d,0,e,e,0} A S (volume : Measure a) π ⊥ bot_le).1 S p ⟨k,hk⟩
  simp only [ordinaryHeight, dite_eq_left S.property, Subtype.coe_eta, he, map_neg, neg_neg]

/-- Left translation by an element of a parabolic adds the projected local
height of its Levi component at that chamber. -/
private lemma ordinaryHeight_mul_par (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a)
    (S : ↥(parabolics R a)) (p : A.par S) (x : D) :
    ordinaryHeight A π (p.val * x) S.val = π (localHeight M (A.proj S p)).toAdd +
      ordinaryHeight A π x S.val := by
  obtain ⟨q,hq⟩ := A.factor S x
  obtain ⟨k,hk,rfl⟩ : ∃ k ∈ A.K, x = q.val * k := ⟨_, hq, (mul_inv_cancel_left _ _).symm⟩
  rw [ordinaryHeight_mul_compact A π S q k hk, ← mul_assoc, ← Subgroup.coe_mul,
    ordinaryHeight_mul_compact A π S (p * q) k hk]
  simp [map_mul]

/-- The ordinary heights are right invariant under the compact subgroup. -/
private lemma ordinaryHeight_mul_right (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a)
    (x k : D) (hk : k ∈ A.K) : ordinaryHeight A π (x * k) = ordinaryHeight A π x := by
  classical
  funext S
  by_cases hS : S ∈ parabolics R a
  · let s : ↥(parabolics R a) := ⟨S,hS⟩
    obtain ⟨q,hq⟩ := A.factor s x
    obtain ⟨u,hu,rfl⟩ : ∃ u ∈ A.K, x = q.val * u := ⟨_, hq, (mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc]
    exact (ordinaryHeight_mul_compact A π s q _ (A.K.mul_mem hu hk)).trans
      (ordinaryHeight_mul_compact A π s q u hu).symm
  · simp [ordinaryHeight,hS]

/-- The difference of the heights at two chambers `Q` and `P` is minus the
height at `P` of an element of the projection kernel of `Q`. -/
private lemma exists_kernel_height_sub (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a) (P Q : ↥(parabolics R a)) (g : D) :
    ∃ n : A.par Q, A.proj Q n = 1 ∧ ordinaryHeight A π g Q.val - ordinaryHeight A π g P.val =
      -ordinaryHeight A π n.val P.val := by
  obtain ⟨q,hq⟩ := A.factor Q g
  obtain ⟨k,hk,rfl⟩ : ∃ k ∈ A.K, g = q.val * k := ⟨_,hq,(mul_inv_cancel_left _ _).symm⟩
  let m := A.proj Q q
  let l : A.par Q := ⟨_,A.mem Q m⟩
  let n := l⁻¹ * q
  refine ⟨n, ?_, ?_⟩
  · simp [n, l, A.retract, m]
  · have he := ordinaryHeight_mul_par A π P ⟨_, A.mem P m⟩ n.val
    rw [A.retract] at he
    have e : A.incl m * n.val = q.val := mul_inv_cancel_left l.val q.val
    change ordinaryHeight A π (A.incl m * n.val) P.val = _ at he
    rw [e] at he
    rw [ordinaryHeight_mul_compact A π Q q k hk, ordinaryHeight_mul_right A π q.val k hk, he]
    change π (localHeight M m).toAdd - _ = _
    abel

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- The norm of an extremal line at `g⁻¹` is the exponential of minus its weight
on the ordinary height, divided by the normalization exponent. -/
private lemma exp_weight_eq_norm (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a) (s : ℝ) (hs : 0 < s)
    (hn : ∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ s)
    (P : ↥(parabolics R a)) (wt : a →ₗ[ℝ] ℝ) {κ : Type} [Fintype κ]
    (ρ : D →* Module.End F (κ → F)) (u : κ → F) (h : IwasawaLine A π P wt ρ u) (g : D) :
    Real.exp (-wt (ordinaryHeight A π g P.val) / s) = ‖ρ g⁻¹ u‖ := by
  obtain ⟨hK,χ,hχ,hρ⟩ := h
  obtain ⟨p,hp⟩ := A.factor P g
  obtain ⟨k,hk,rfl⟩ : ∃ k ∈ A.K, g = p.val * k := ⟨_, hp, (mul_inv_cancel_left _ _).symm⟩
  have he : -(localHeight M (A.proj P p)).toAdd = (localHeight M (A.proj P p⁻¹)).toAdd := by
    simp
  rw [ordinaryHeight_mul_compact A π P p k hk, hχ, ← AddMonoidHom.neg_apply, he, div_eq_mul_inv,
    Real.exp_mul, exp_localHeight, hn, Real.rpow_rpow_inv (norm_nonneg _) hs.ne', mul_inv_rev,
    map_mul, Module.End.mul_apply, ← Subgroup.coe_inv, hρ, map_smul, norm_smul,
    hK _ (A.K.inv_mem hk), mul_one]

/-- Separating lines make the negatives of the ordinary heights a positive
orthogonal family. -/
private lemma isPositiveOrthogonalSet_neg_ordinaryHeight
    (A : IwasawaFamily D M ↥(parabolics R a)) (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a)
    (h : SeparatingLines A π) (g : D) :
    IsPositiveOrthogonalSet R a (-ordinaryHeight A π g) := by
  obtain ⟨hf,s,hs,hn⟩ := Langlands.HarmonicAnalysis.haarAbsoluteValueComparison F
  have habs : ∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ s :=
    fun x => (hf x).symm.trans (hn x)
  intro P hP Q hQ v hv
  let p : ↥(parabolics R a) := ⟨P,hP⟩
  let q : ↥(parabolics R a) := ⟨Q,hQ⟩
  obtain ⟨wt,κ,_,ρ,u,hu,hv',⟨i,hi,hfix⟩,hsep⟩ := h p q v hv
  let x := ordinaryHeight A π g Q - ordinaryHeight A π g P
  have hx : 0 ≤ wt x := by
    obtain ⟨n,h1,he⟩ := exists_kernel_height_sub A π p q g
    have hle := norm_le_pi_norm (ρ n.val⁻¹ u) i
    have e := hfix n⁻¹ (by rw [map_inv, h1, inv_one])
    change ρ n.val⁻¹ u i = _ at e
    rw [e, hi, ← exp_weight_eq_norm A π s hs habs p wt ρ u hu] at hle
    change 0 ≤ wt (ordinaryHeight A π g q.val - ordinaryHeight A π g p.val)
    rw [he,map_neg]
    simpa only [zero_mul] using (le_div_iff₀ hs).mp (Real.one_le_exp_iff.mp hle)
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
  refine ⟨wt x / wt v, div_nonneg hx hv'.le, sub_eq_zero.mp (hsep _ ?_ ?_)⟩
  · change wt (x - _ • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv'.ne', sub_self]
  · intro ν κ₀ _ σ w hν hp hq
    have ee := (exp_weight_eq_norm A π s hs habs p ν σ w hp g).trans
      (exp_weight_eq_norm A π s hs habs q ν σ w hq g).symm
    have ee' := congrArg (fun r : ℝ => r * s) (Real.exp_injective ee)
    simp only [div_mul_cancel₀ _ hs.ne', neg_inj] at ee'
    change ν (ordinaryHeight A π g q.val - ordinaryHeight A π g p.val - _ • v) = 0
    rw [map_sub, map_sub, map_smul, hν, smul_zero, ee', sub_self, sub_zero]

end Heights

open Filter _root_.Topology

/-- **MW II.1.5, positivity from extremal lines.** Extremal line norms evaluate
the ordinary heights; separating lines give their positivity and the height
identities for every compatible reference chart. -/
theorem ordinaryPositivity : OrdinaryPositivityStatement.{t,e,d,y,w,z} := by
  intro F _ _ _ _ M _ D _ _ _ E _ _ _ R a A π
  refine ⟨exp_weight_eq_norm A π,
    fun h => ⟨isPositiveOrthogonalSet_neg_ordinaryHeight A π h, ?_⟩⟩
  intro _ Y _ BD N _ _ _ Y₀ _ B₀ J P hk hm hn
  refine ⟨P.property, isPositiveOrthogonalSet_neg_ordinaryHeight A π h, ?_, ?_, ?_, ?_⟩
  · intro S _
    refine continuous_iff_continuousAt.mpr fun g => ?_
    have he : (fun x => ordinaryHeight A π x S) =ᶠ[𝓝 g] fun _ => ordinaryHeight A π g S := by
      have ht : Continuous fun x : D => g⁻¹ * x := continuous_const.mul continuous_id
      have h1 : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ A.K := ht.continuousAt.eventually
        (A.K.isOpen.eventually_mem (by simp))
      filter_upwards [h1] with x hx
      simpa only [mul_inv_cancel_left] using congrFun (ordinaryHeight_mul_right A π g _ hx) S
    exact continuousAt_const.congr he.symm
  · intro n
    obtain ⟨p,hp,h1⟩ := hn n
    rw [← hp]
    simpa [h1] using ordinaryHeight_mul_compact A π P p 1 A.K.one_mem
  · intro l
    obtain ⟨m,he⟩ := hm l
    refine ⟨π (localHeight M m).toAdd, ?_⟩
    intro g S hS
    let s : ↥(parabolics R a) := ⟨S,hS⟩
    have e := ordinaryHeight_mul_par A π s ⟨_,A.mem s m⟩ g
    rw [A.retract] at e
    rw [← he]
    exact e
  · intro g k S _
    exact congrFun (ordinaryHeight_mul_right A π g k.val (hk k.property)) S

end Langlands.Endoscopy.Weighted.Unramified

import Langlands.Stabilization.Local.Weighted.Expansions.CoordinateExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionProof

/-! # Transport of the volume formula to integral coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.3.2(3)–(5),
printed pp. 281–282, with the lattice classes of II.3.1, p. 276, and the half spectral
parameter of II.1.5, p. 194. The volume expansion `rootExpansion` over the restricted roots
is moved to integral character coordinates by the image under `χ`; the Gram volume of the
coefficient vectors becomes `basisWeight`, the subsets with zero volume are dropped to reach
`rootBases`, and `sum_classSum` regroups the result by lattice class. -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace Coordinates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type} {n : ℕ} {S B : Finset (I → ℤ)}

private lemma scale {ι : Type*} [Fintype ι] (x : ι → V) (q : ι → ℝ) :
    gramVolume (fun i => q i • x i) = |∏ i, q i| * gramVolume x := by
  have he : (Matrix.of fun i j => ⟪q i • x i, q j • x j⟫) =
      Matrix.diagonal q * Matrix.of (fun i j => ⟪x i, x j⟫) * Matrix.diagonal q := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [gramVolume, gramVolume, he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm (∏ i, q i) _, mul_assoc, ← sq, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq_eq_abs, mul_comm]

private lemma sign (x : V) (hx : x ≠ 0) (q : ℝ) :
    |q| * Real.sign (innerₗ V x (q • x)) = q := by
  rw [innerₗ_apply_apply, real_inner_smul_right]
  have hp := real_inner_self_pos.mpr hx
  rcases lt_trichotomy q 0 with h | rfl | h
  · have hn := mul_neg_of_neg_of_pos h hp
    simp only [Real.sign, ite_eq_left hn, abs_of_neg h, mul_neg_one, neg_neg]
  · simp
  · have hn := mul_pos h hp
    simp only [Real.sign, ite_eq_right hn.not_gt, ite_eq_left hn, abs_of_pos h, mul_one]

private def weight (q : V → ℝ) (X : (I → ℤ) → V) (B : Finset (I → ℤ)) :=
  basisWeight (fun β => innerₗ V (X β)) (fun β => q (X β) • X β) B

private lemma weight_eq (q : V → ℝ) (X : (I → ℤ) → V) (hX : ∀ β ∈ B, X β ≠ 0) :
    weight q X B = gramVolume (fun β : B => X β) * ∏ β ∈ B, q (X β) := by
  have h : rootVolume (fun β => q (X β) • X β) B =
      |∏ β ∈ B, q (X β)| * gramVolume (fun β : B => X β) := by
    have hs := scale (fun β : B => X β) (fun β => q (X β))
    rw [Finset.prod_coe_sort B (fun β => q (X β))] at hs
    rw [← hs]
    unfold rootVolume gramVolume
    congr!
  rw [weight, basisWeight, h, mul_comm _ (gramVolume _), mul_assoc, Finset.abs_prod,
    ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun β hβ => sign _ (hX _ hβ) _)

private lemma basis_of_nonzero (e : (I → ℝ) →ₗ[ℝ] V)
    (hB : B ∈ S.powersetCard n)
    (hg : gramVolume (fun β : B => e (fun i => (β.val i : ℝ))) ≠ 0) :
    B ∈ rootBases S n := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hB
  let f := (Finset.equivFinOfCardEq hc).symm
  have hi : LinearIndependent ℝ (fun β : B => fun i => (β.val i : ℝ)) :=
    LinearIndependent.of_comp e ((gramVolume_ne_zero_iff _).mp hg)
  refine mem_rootBases.mpr ⟨fun j => (f j).val, ⟨fun j => hs (f j).prop,
    hi.comp f f.injective⟩, ?_⟩
  ext β
  constructor
  · rintro ⟨j,rfl⟩
    exact (f j).prop
  · intro hβ
    exact ⟨f.symm ⟨β,hβ⟩, by simp⟩

private lemma reindex {A : Type*} {D : Type*} [DecidableEq A] [DecidableEq D]
    {s : Finset A} (f : A → D) (g : D → A)
    (hg : ∀ i ∈ s, g (f i) = i) (n : ℕ) (x : Finset A → ℂ) (y : Finset D → ℂ)
    (h : ∀ B ∈ s.powersetCard n, x B = y (B.image f)) :
    ∑ B ∈ s.powersetCard n, x B = ∑ B ∈ (s.image f).powersetCard n, y B := by
  have hf (j : D) (hj : j ∈ s.image f) : f (g j) = j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [hg _ hi]
  have mem (j : D) (hj : j ∈ s.image f) : g j ∈ s := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rwa [hg _ hi]
  have left (B : Finset A) (hb : B ∈ s.powersetCard n) : (B.image f).image g = B := by
    rw [Finset.image_image]
    exact Finset.image_congr (g := id) (fun i hi => hg i ((Finset.mem_powersetCard.mp hb).1 hi))
      |>.trans Finset.image_id
  have right (B : Finset D) (hb : B ∈ (s.image f).powersetCard n) : (B.image g).image f = B := by
    rw [Finset.image_image]
    exact Finset.image_congr (g := id) (fun i hi => hf i ((Finset.mem_powersetCard.mp hb).1 hi))
      |>.trans Finset.image_id
  refine Finset.sum_bij' (fun B _ => B.image f) (fun B _ => B.image g) ?_ ?_ left right h
  · intro B hb
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hb
    refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image hs, ?_⟩
    rw [← hc]
    exact le_antisymm Finset.card_image_le (by
      simpa only [left B hb] using Finset.card_image_le (s := B.image f) (f := g))
  · intro B hb
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hb
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact mem j (hs hj)
    rw [← hc]
    exact le_antisymm Finset.card_image_le (by
      simpa only [right B hb] using Finset.card_image_le (s := B.image g) (f := f))

private lemma vol_image [Fintype I] (χ : V → I → ℤ) (X : (I → ℤ) → V) (A : Finset V)
    (hx : ∀ α ∈ A, X (χ α) = α) :
    gramVolume (fun β : A.image χ => X β) = gramVolume (fun α : A => (α : V)) := by
  let f : ↥A → ↥(A.image χ) :=
    fun α => ⟨χ α,Finset.mem_image_of_mem _ α.prop⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Subtype.ext
      rw [← hx i i.prop, ← hx j j.prop]
      exact congrArg X (congrArg Subtype.val hij)
    · intro β
      obtain ⟨α,hα,he⟩ := Finset.mem_image.mp β.prop
      exact ⟨⟨α,hα⟩,Subtype.ext he⟩
  rw [← gramVolume_reindex (Equiv.ofBijective f hf)]
  exact congrArg gramVolume (funext fun α : A => hx α α.prop)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I]

private lemma transport (q : V → ℝ) (χ : V → I → ℤ) (X : (I → ℤ) → V)
    (A : Finset V) (hc : A.card = n) (hz : 0 ∉ A) (hx : ∀ α ∈ A, X (χ α) = α)
    (t : Torus F I) :
    (gramVolume (fun α : A => (α : V)) : ℂ) *
      ∏ α ∈ A, ((q α * Real.log (rootBase (residueNormalizedAbsoluteValue F)
        (eval (χ α) t : F)) / 2 : ℝ) : ℂ) =
    (((2 : ℝ)⁻¹ ^ n * weight q X (A.image χ) : ℝ) : ℂ) * basisProduct F (A.image χ) t := by
  have hn : ∀ β ∈ A.image χ, X β ≠ 0 := by
    intro β hβ
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hβ
    rw [hx α hα]
    exact fun h => hz (h ▸ hα)
  have hi : Set.InjOn χ A := fun α hα β hβ h => (hx α hα).symm.trans
    ((congrArg X h).trans (hx β hβ))
  rw [weight_eq q X hn, vol_image χ X A hx, Finset.prod_image hi,
    Finset.prod_congr (s₁ := A) (f := fun α => q (X (χ α))) (g := q) rfl
      (fun α hα => congrArg q (hx α hα)), basisProduct, Finset.prod_image hi]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_prod, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, hc, rootBase]
  ring

private lemma drop_dependent (e : (I → ℝ) →ₗ[ℝ] V) (q : V → ℝ)
    (hX : ∀ β ∈ S, e (fun i => (β i : ℝ)) ≠ 0) (t : Torus F I) (n : ℕ) :
    let b := fun B => (2 : ℝ)⁻¹ ^ n * weight q (fun β => e (fun i => (β i : ℝ))) B
    (∑ B ∈ S.powersetCard n, (b B : ℂ) * basisProduct F B t) = basisSum F S n b t := by
  intro b
  simp only [basisSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro B hB
    exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1,
      card_rootBase hB⟩
  · intro B hB hnot
    have hg := not_not.mp (mt (basis_of_nonzero e hB) hnot)
    have hx : ∀ β ∈ B, e (fun i => (β i : ℝ)) ≠ 0 :=
      fun β hβ => hX β ((Finset.mem_powersetCard.mp hB).1 hβ)
    simp [b, weight_eq q _ hx, hg]

end Coordinates
open Coordinates

set_option maxHeartbeats 600000 in
/-- The scalar contribution of the lattices to the inverse row, with the
normalization of `correctionFamily` and both signs of each restricted root. -/
theorem coordinateExpansion : CoordinateExpansionStatement.{u, v} := by
  intro F _ _ _ _ I _ E _ _ _ R a hR ha q χ e X T S n b hX t
  have hn : ∀ β ∈ S, X β ≠ 0 := by
    intro β hβ
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hβ
    rw [hX _ hα]
    exact (Finset.mem_erase.mp hα).1
  have hsum : (∑ J ∈ classes S n, inverseClassSum F S n J b t) =
      (-1 : ℂ) ^ n * basisSum F S n b t := by
    rw [← sum_classSum F S n b, Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [hsum]
  refine congrArg ((-1 : ℂ) ^ n * ·) ?_
  have he := rootExpansion R a hR ha q (perturbationBase a F χ t)
  refine he.trans ?_
  refine Eq.trans ?_ (drop_dependent (S := S) e q hn t n)
  refine reindex (s := T) χ X hX n
    (fun A => (gramVolume (fun α : A => (α : a)) : ℂ) *
      ∏ α ∈ A, ((q α * Real.log (perturbationBase a F χ t α) / 2 : ℝ) : ℂ))
    (fun B => (b B : ℂ) * basisProduct F B t) fun A hA => ?_
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hA
  exact transport q χ X A hc (fun h => Finset.notMem_erase _ _ (hs h))
    (fun α hα => hX _ (hs hα)) t

end Langlands.Stabilization.Local.Weighted.Expansions

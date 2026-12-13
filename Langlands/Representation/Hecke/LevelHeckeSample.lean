import Langlands.Shimura.LevelHeckeBasis
import Langlands.Representation.Hecke.FiniteConvolutionSample

/-! # Finite samples of a level Hecke operator -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Langlands.Induction Finset

variable {G F : Type*} [Group G] [Field F] {K : Subgroup G} (J : Subgroup K)
    [Fintype (K ⧸ J)]

/-- Average over representatives of `K / J`, translated on the left by `g`. -/
def cosetSample (T : G → F) (g : G) : F :=
  (Fintype.card (K ⧸ J) : F)⁻¹ * ∑ u : K ⧸ J, T (g * (u.out : G))

/-- Sample the action on a function from the right, using coset representatives
for the outer sum and a finite average at each representative. -/
def levelSample (a : LevelHeckeAlgebra F K) (T : G → F) (g : G) : F :=
  Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * q.out)) a.val

theorem levelSample_eq (a : LevelHeckeAlgebra F K) (T : G → F) (g : G) :
    levelSample J a T g = ∑ q ∈ a.val.support, a.val q * cosetSample J T (g * q.out) := by
  rw [levelSample, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

theorem levelSample_translationSum (a : LevelHeckeAlgebra F K) :
    levelSample J a = translationSum
      (fun z : a.val.support × (K ⧸ J) => z.1.val.out * (z.2.out : G))
      (fun z => a.val z.1.val * (Fintype.card (K ⧸ J) : F)⁻¹) := by
  funext T g
  rw [levelSample_eq, translationSum, Fintype.sum_prod_type, ← Finset.sum_coe_sort]
  simp only [cosetSample, mul_sum, mul_assoc]

private theorem cosetSample_mul (T : G → F) (g : G) (k : K)
    (h : ∀ t : K, ∀ j : J, T (g * (t : G) * (j.val : G)) = T (g * (t : G))) :
    cosetSample J T (g * k) = cosetSample J T g := by
  unfold cosetSample
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm k) _ _ ?_
  intro u
  have hu : MulAction.toPerm k u = (↑(k * u.out) : K ⧸ J) := by
    change k • u = k • (↑u.out : K ⧸ J)
    rw [QuotientGroup.out_eq']
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (s := J) (k * u.out)
  rw [hu, hj, Subgroup.coe_mul, ← mul_assoc, h, Subgroup.coe_mul, mul_assoc]

private theorem sample_translate (T : G → F) (g x : G) (b : LevelHeckeAlgebra F K)
    (h : ∀ q ∈ b.val.support, ∀ t : K, ∀ j : J,
      T (g * x * q.out * (t : G) * (j.val : G)) = T (g * x * q.out * (t : G))) :
    Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * q.out))
      (permRep F K x b.val) = levelSample J b T (g * x) := by
  let L := Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * q.out))
  let L' := Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * x * q.out))
  have he : L.comp (permRep F K x) = Finsupp.linearCombination F
      (fun q : G ⧸ K => cosetSample J T (g * (x • q).out)) := by
    ext q
    simp [L, permRep]
  change L.comp (permRep F K x) b.val = L' b.val
  unfold L'
  rw [he, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun q hq => ?_
  have hx : x • q = (↑(x * q.out) : G ⧸ K) := by
    change x • q = x • (↑q.out : G ⧸ K)
    rw [QuotientGroup.out_eq']
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := K) (x * q.out)
  rw [hx, hk, ← mul_assoc, ← mul_assoc, cosetSample_mul J T _ k (h q hq)]

/-- Sampling commutes with a product whenever the test is right `J`-invariant
on the translated product of the two supports and the index is invertible. -/
theorem levelSample_mul (hi : (Fintype.card (K ⧸ J) : F) ≠ 0)
    (a b : LevelHeckeAlgebra F K) (T : G → F) (g : G)
    (h : ∀ q ∈ a.val.support, ∀ k : K, ∀ r ∈ b.val.support, ∀ t : K, ∀ j : J,
      T (g * (q.out * (k : G)) * r.out * (t : G) * (j.val : G)) =
        T (g * (q.out * (k : G)) * r.out * (t : G))) :
    levelSample J (a * b) T g = levelSample J a (levelSample J b T) g := by
  let L := Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * q.out))
  change L (heckeAct (permRep F K) K K a b).val = _
  erw [heckeAct_apply (permRep F K) K K a b]
  rw [Finsupp.sum, map_sum, levelSample_eq]
  refine sum_congr rfl fun q hq => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have he (k : K) : levelSample J b T (g * q.out * k) = L (permRep F K q.out b.val) := by
    rw [mul_assoc, ← sample_translate J T _ _ _ (h q hq k), map_mul, Module.End.mul_apply]
    have hb : permRep F K k b.val = b.val := b.property k
    rw [hb]
  simp only [cosetSample, he, sum_const, card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hi]

/-- The sample is linear in the Hecke element. -/
def levelSampleLinear (T : G → F) (g : G) : LevelHeckeAlgebra F K →ₗ[F] F :=
  (Finsupp.linearCombination F (fun q : G ⧸ K => cosetSample J T (g * q.out))).comp
    ((fixedVectors (permRep F K) K).subtype.comp
      (LevelHeckeAlgebra.ofHeckeSpace K).symm.toLinearMap)

theorem levelSampleLinear_apply (T : G → F) (g : G) (a : LevelHeckeAlgebra F K) :
    levelSampleLinear J T g a = levelSample J a T g := rfl

end Langlands.Shimura.LevelHecke

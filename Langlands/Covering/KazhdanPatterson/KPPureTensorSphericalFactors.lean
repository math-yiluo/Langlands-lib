import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalUniqueness
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-!
# The factors of a nonzero induced pure tensor outside a finite set of places

Let `f` be a function on the Kazhdan–Patterson cover of `GL_r(𝔸_K)` which transforms on the left
by `ω' δ_B^{1/2}` under the restricted product of local subgroups `H v`, is left invariant under
the adelic block unipotent lifts, is genuine for an injective character `ε`, and is right
invariant under the lifted level away from a finite set `S` of places. If `f` is a nonzero pure
tensor `f (coverMap x) = ∏ᶠ v, F v (x v)` with `F v = 1` on the lifted level for `v ∉ S`, then at
every tame place `v ∉ S` where `H v` satisfies the hypotheses of `eq_kpLocalSphericalVector`, the
factor `F v` is the normalized spherical vector `kpLocalSphericalVector` of the local character
`kpLocalSphericalCharacter`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

/-- **Factors of a nonzero induced pure tensor.** At a tame place `v` outside the finite set `S`,
the factor `F v` of a nonzero pure tensor `f` with the transformation laws of the induced
representation, right invariant under the lifted level away from `S`, is the normalized local
spherical vector of the local character `kpLocalSphericalCharacter D H hB ω' v`, provided
`H v` contains `K̃_v ∩ H̃_v` and every element of `H̃_v` commuting with `K̃_v ∩ H̃_v` lies in
`H v (K̃_v ∩ H̃_v)`. -/
theorem eq_kpLocalSphericalVector_of_pureTensor
    (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ) (ε : A →* ℂˣ) (hε : Function.Injective ε)
    (L : ∀ {a b : ℕ}, a + b = r → (AdelicBlockUnipotent K a b →* D.cocycle.Extension))
    (hL : ∀ {a b : ℕ} (hab : a + b = r),
      IsUnipotentLift (kpNumberFieldAdelicProjection D) hab (L hab))
    (f : D.cocycle.Extension → ℂ) (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    (S : Set (KTheory.NumberFieldPlace K)) (hS : S.Finite)
    (hF : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v))
    (hne : ∃ x₀ : D.RestrictedLocalCovers, f (D.coverMap x₀) ≠ 0)
    (hlaw : ∀ (m : kpAdelicLocalProduct D H) (e : D.cocycle.Extension),
      f (m * e) = (ω' m : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨m, hB m.2⟩ : ℂ) * f e)
    (hU : ∀ {a b : ℕ} (hab : a + b = r) (X : AdelicBlockUnipotent K a b) (e : D.cocycle.Extension),
      f (L hab X * e) = f e)
    (hgen : ∀ (a : A) (e : D.cocycle.Extension), f (inl D.cocycle a * e) = (ε a : ℂ) * f e)
    (hlevel : ∀ y ∈ D.liftedLevelAway S, ∀ g, f (g * y) = f g)
    (v : KTheory.NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n) (hvS : v ∉ S)
    (hH : H v ≤ kpLocalTorusPreimage D v)
    (hLH : D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v)
    (hcent : ∀ x ∈ kpLocalTorusPreimage D v,
      (∀ y ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, Commute x y) →
      ∃ h ∈ H v, ∃ k ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, x = h * k) :
    F v = kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v) := by
  -- right invariance under the lifted level at `v`
  have hk : ∀ g, ∀ k ∈ D.liftedLevel v, F v (g * k) = F v g := by
    intro g k hk
    have := D.local_right_law F hS hF f hf hne v k 1 (fun e => by
      rw [one_mul]
      apply hlevel
      rw [RestrictedProductCocycleData.mem_liftedLevelAway_iff]
      refine ⟨RestrictedProduct.mulSingle D.liftedLevel v k, fun i => ?_, fun i hi => ?_, rfl⟩
      · by_cases hiv : i = v
        · subst i
          rw [RestrictedProduct.mulSingle_eq_same]
          exact hk
        · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hiv]
          exact one_mem _
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h : i = v => hvS (h ▸ hi))]) g
    rwa [one_mul] at this
  have h1 : F v 1 = 1 := hF v hvS 1 (one_mem _)
  -- left law under `H v`
  have hm : ∀ (m : H v) g, F v (m * g) =
      (kpLocalSphericalCharacter D H hB ω' v m : ℂ) * F v g := by
    intro m g
    refine D.local_left_law F hS hF f hf hne v m _ (fun e => ?_) g
    rw [coe_kpLocalSphericalCharacter]
    exact hlaw (kpLocalSubgroupEmbedding D H v m) e
  -- genuineness
  have hgen' : ∀ (a : A) g, F v (inl (D.localCocycle v) a * g) = (ε a : ℂ) * F v g := by
    intro a g
    refine D.local_left_law F hS hF f hf hne v _ _ (fun e => ?_) g
    rw [RestrictedProductCocycleData.localEmbedding_inl]
    exact hgen a e
  -- left invariance under the lifted upper unipotents
  have hu : ∀ u ∈ kpLocalLiftedUnipotent D hA v, ∀ g, F v (u * g) = F v g := by
    intro u hu'
    let P : Submonoid (D.localCocycle v).Extension :=
      { carrier := {y | ∀ g, F v (y * g) = F v g}
        one_mem' := fun g => by rw [one_mul]
        mul_mem' := fun {y y'} hy hy' g => by
          change ∀ g, F v (y * g) = F v g at hy
          change ∀ g, F v (y' * g) = F v g at hy'
          rw [mul_assoc, hy, hy'] }
    refine kpLocalLiftedUnipotent_le_of_blockUnipotent D hA v P (fun {a b} hab C => ?_) hu'
    intro g
    have := D.local_left_law F hS hF f hf hne v _ 1 (fun e => by
      rw [localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v hab (hL hab) C, one_mul]
      exact hU hab _ e) g
    rwa [one_mul] at this
  -- the local character is trivial on `H v ∩ K̃_v`
  have hχ : ∀ m : H v, (m : (D.localCocycle v).Extension) ∈ D.liftedLevel v →
      kpLocalSphericalCharacter D H hB ω' v m = 1 := by
    intro m hmL
    have h := hm m 1
    rw [mul_one, h1, mul_one, ← one_mul (m : (D.localCocycle v).Extension), hk 1 _ hmL, h1] at h
    exact Units.ext h.symm
  exact eq_kpLocalSphericalVector D hA v _ ε hv hH hLH hcent hχ hε (F v) hk h1 hm hu hgen'

end Langlands.KazhdanPatterson

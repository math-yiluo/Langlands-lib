import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianStatement

/-!
# The restricted product of local maximal abelian subgroups is maximal abelian: proof

This module proves `KPFactorizableTorusMaximalAbelianStatement`: for a restricted product cover
`D` of `GL_r(𝔸_K)` over the tame linear level and a family `H` of local maximal abelian subgroups
as in `IsKPLocalMaximalAbelianFamily`, the restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H`
is a maximal abelian subgroup of the preimage `H̃_𝔸 = kpAdelicTorusPreimage D` of the adelic
diagonal torus (Kazhdan and Patterson, §II.1, p. 107).

* `mem_range_diagonalMatrixUnits_iff`: an invertible matrix over a commutative ring is an
  invertible diagonal matrix exactly when its entries off the diagonal vanish;
* `mem_kpAdelicTorusPreimage_iff`: an element of the adelic cover lies in `H̃_𝔸` exactly when the
  component at every place of its image in the restricted product of the `GL_r(K_v)` is diagonal;
* `kpAdelicLocalProduct_le_kpAdelicTorusPreimage` and `kpAdelicLocalProduct_commute`: `H̃_{*,𝔸}`
  lies in `H̃_𝔸` and is commutative;
* `localEmbedding_mem_kpAdelicLocalProduct` and `coverMap_conj_localEmbedding`: the embedding of
  the local cover at `v` in the adelic cover maps `H v` into `H̃_{*,𝔸}`, and conjugation by the
  image of a restricted family `y` acts on the image of this embedding as conjugation by the
  component `y v`;
* `kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct` and
  `kpFactorizableTorusMaximalAbelian`, the statement.

An element `t = D.coverMap y` of `H̃_𝔸` that commutes with `H̃_{*,𝔸}` commutes with the embedded
local subgroups `H v`; injectivity of the local embeddings makes every `y v` commute with `H v`,
and maximality of `H v` in the local torus preimage puts `y v` in `H v`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

/-- An invertible matrix over a commutative ring lies in the image of the invertible diagonal
matrices with unit diagonal entries exactly when all its entries off the diagonal vanish. -/
theorem mem_range_diagonalMatrixUnits_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι R) :
    g ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range ↔
      ∀ i j, i ≠ j → (g : Matrix ι ι R) i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩ i j hij
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]
  · intro hg
    have hright (i : ι) :
        (g : Matrix ι ι R) i i * ((g⁻¹ : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R) i i = 1 := by
      have h := congrArg (fun M : Matrix ι ι R => M i i) (congrArg Units.val (mul_inv_cancel g))
      simp only [Units.val_mul, Units.val_one, Matrix.one_apply_eq, Matrix.mul_apply] at h
      rwa [Finset.sum_eq_single i (fun k _ hk => by rw [hg i k (Ne.symm hk), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)] at h
    have hleft (i : ι) :
        ((g⁻¹ : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R) i i * (g : Matrix ι ι R) i i = 1 := by
      have h := congrArg (fun M : Matrix ι ι R => M i i) (congrArg Units.val (inv_mul_cancel g))
      simp only [Units.val_mul, Units.val_one, Matrix.one_apply_eq, Matrix.mul_apply] at h
      rwa [Finset.sum_eq_single i (fun k _ hk => by rw [hg k i hk, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)] at h
    refine ⟨fun i => ⟨(g : Matrix ι ι R) i i,
      ((g⁻¹ : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R) i i, hright i, hleft i⟩,
      Units.ext ?_⟩
    ext i j
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij, hg i j hij]

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- An element of the adelic cover lies in the preimage `H̃_𝔸` of the adelic diagonal torus
exactly when, at every place `v`, the component at `v` of its image in the restricted product of
the groups `GL_r(K_v)` is diagonal. -/
theorem mem_kpAdelicTorusPreimage_iff (x : D.cocycle.Extension) :
    x ∈ kpAdelicTorusPreimage D ↔
      ∀ v, x.right v ∈
        (GroupScheme.GeneralLinear.diagonalMatrixUnits (KTheory.placeCompletion K v)).range := by
  change kpNumberFieldAdelicProjection D x ∈
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)).range ↔ _
  simp only [mem_range_diagonalMatrixUnits_iff]
  have hentry (i j : Fin r) :
      (kpNumberFieldAdelicProjection D x : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) i j = 0 ↔
        ∀ v, (x.right v : Matrix (Fin r) (Fin r) (KTheory.placeCompletion K v)) i j = 0 := by
    rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply,
      map_eq_zero_iff _ (kpNumberFieldAdeleEquiv (K := K)).injective]
    constructor
    · intro h v
      have hv := congrArg (fun a : KPNumberFieldRestrictedAdeles (K := K) => a v) h
      simpa only [adelicLinearOfRestricted_apply, RestrictedProduct.zero_apply] using hv
    · intro h
      apply RestrictedProduct.ext
      intro v
      rw [adelicLinearOfRestricted_apply]
      exact h v
  constructor
  · intro h v i j hij
    exact (hentry i j).mp (h i j hij) v
  · intro h i j hij
    exact (hentry i j).mpr fun v => h v i j hij

omit [NeZero n] in
/-- An element of the local cover at `v` lies in the local torus preimage `H̃_v` exactly when its
base component is diagonal. -/
theorem mem_kpLocalTorusPreimage_iff (v : KTheory.NumberFieldPlace K)
    (x : (D.localCocycle v).Extension) :
    x ∈ kpLocalTorusPreimage D v ↔
      x.right ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits (KTheory.placeCompletion K v)).range :=
  Iff.rfl

/-- The restricted product `H̃_{*,𝔸}` of subgroups of the local torus preimages lies in the
preimage `H̃_𝔸` of the adelic diagonal torus. -/
theorem kpAdelicLocalProduct_le_kpAdelicTorusPreimage
    (H : ∀ v, Subgroup (D.localCocycle v).Extension) (hle : ∀ v, H v ≤ kpLocalTorusPreimage D v) :
    kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_kpAdelicTorusPreimage_iff]
  intro v
  exact (mem_kpLocalTorusPreimage_iff D v (y v)).mp (hle v (hy v))

omit [NeZero n] in
/-- The restricted product `H̃_{*,𝔸}` of commutative local subgroups is commutative. -/
theorem kpAdelicLocalProduct_commute (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hcomm : ∀ v, ∀ x ∈ H v, ∀ y ∈ H v, x * y = y * x) {s t : D.cocycle.Extension}
    (hs : s ∈ kpAdelicLocalProduct D H) (ht : t ∈ kpAdelicLocalProduct D H) : s * t = t * s := by
  obtain ⟨y, hy, rfl⟩ := hs
  obtain ⟨z, hz, rfl⟩ := ht
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  exact hcomm v (y v) (hy v) (z v) (hz v)

variable [DecidableEq (KTheory.NumberFieldPlace K)]

omit [NeZero n] in
/-- The local cover at `v` embeds `H v` into the restricted product `H̃_{*,𝔸}`. -/
theorem localEmbedding_mem_kpAdelicLocalProduct (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (v : KTheory.NumberFieldPlace K) {m : (D.localCocycle v).Extension} (hm : m ∈ H v) :
    D.localEmbedding v m ∈ kpAdelicLocalProduct D H := by
  refine ⟨RestrictedProduct.mulSingle D.liftedLevel v m, fun w => ?_, rfl⟩
  by_cases hw : w = v
  · subst hw
    rw [RestrictedProduct.mulSingle_eq_same]
    exact hm
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact (H w).one_mem

omit [NeZero n] in
/-- Conjugation by the image of a restricted family `y` acts on the local cover at `v`, embedded
in the adelic cover, as conjugation by the component `y v`. -/
theorem coverMap_conj_localEmbedding (y : D.RestrictedLocalCovers) (v : KTheory.NumberFieldPlace K)
    (m : (D.localCocycle v).Extension) :
    D.coverMap y * D.localEmbedding v m * (D.coverMap y)⁻¹ =
      D.localEmbedding v (y v * m * (y v)⁻¹) := by
  change D.coverMap y * D.coverMap (RestrictedProduct.mulSingle D.liftedLevel v m) *
      (D.coverMap y)⁻¹ =
    D.coverMap (RestrictedProduct.mulSingle D.liftedLevel v (y v * m * (y v)⁻¹))
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro w
  by_cases hw : w = v
  · subst hw
    change y w * (RestrictedProduct.mulSingle D.liftedLevel w m) w * (y w)⁻¹ =
      (RestrictedProduct.mulSingle D.liftedLevel w (y w * m * (y w)⁻¹)) w
    rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same]
  · change y w * (RestrictedProduct.mulSingle D.liftedLevel v m) w * (y w)⁻¹ =
      (RestrictedProduct.mulSingle D.liftedLevel v (y v * m * (y v)⁻¹)) w
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, RestrictedProduct.mulSingle_eq_of_ne _ _ hw,
      mul_one, mul_inv_cancel]

end Cover

section Statement

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- For a family `H` of local maximal abelian subgroups as in `IsKPLocalMaximalAbelianFamily`,
the restricted product `H̃_{*,𝔸}` is a maximal abelian subgroup of `H̃_𝔸`: it lies in `H̃_𝔸`, it
is commutative, and every element of `H̃_𝔸` commuting with it lies in it. Only the first three
conditions of `IsKPLocalMaximalAbelianFamily` are used. -/
theorem kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct
    (H : ∀ v, Subgroup (D.localCocycle v).Extension) (hH : IsKPLocalMaximalAbelianFamily D H) :
    kpAdelicTorusPreimage D ⊓
        Subgroup.centralizer (kpAdelicLocalProduct D H : Set D.cocycle.Extension) =
      kpAdelicLocalProduct D H := by
  classical
  obtain ⟨hle, hcomm, hmax, -⟩ := hH
  apply le_antisymm
  · rintro t ⟨ht, htc⟩
    obtain ⟨y, rfl⟩ := D.coverMap_surjective t
    refine ⟨y, fun v => ?_, rfl⟩
    have hyv : y v ∈ kpLocalTorusPreimage D v :=
      (mem_kpLocalTorusPreimage_iff D v (y v)).mpr ((mem_kpAdelicTorusPreimage_iff D _).mp ht v)
    -- `y v` commutes with every element of `H v`.
    have hy_comm (m : (D.localCocycle v).Extension) (hm : m ∈ H v) : m * y v = y v * m := by
      have hs := Subgroup.mem_centralizer_iff.mp htc (D.localEmbedding v m)
        (localEmbedding_mem_kpAdelicLocalProduct D H v hm)
      have hconj : D.localEmbedding v (y v * m * (y v)⁻¹) = D.localEmbedding v m := by
        rw [← coverMap_conj_localEmbedding, ← hs, mul_inv_cancel_right]
      have h := D.localEmbedding_injective v hconj
      rw [mul_inv_eq_iff_eq_mul] at h
      exact h.symm
    -- The subgroup generated by `H v` and `y v` is commutative and lies in `H̃_v`.
    let H' : Subgroup (D.localCocycle v).Extension :=
      Subgroup.closure (insert (y v) (H v : Set (D.localCocycle v).Extension))
    have hpair : (insert (y v) (H v : Set (D.localCocycle v).Extension)).Pairwise Commute := by
      intro a ha b hb _
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Commute.refl _
      · exact (hy_comm b hb).symm
      · exact hy_comm a ha
      · exact hcomm v a ha b hb
    have hcl : IsMulCommutative H' := Subgroup.isMulCommutative_closure hpair
    have hH'comm : ∀ a ∈ H', ∀ b ∈ H', a * b = b * a := fun a ha b hb =>
      Subgroup.mem_centralizer_iff.mp
        (Subgroup.le_centralizer_iff_isMulCommutative.mpr hcl hb) a ha
    have hH'le : H' ≤ kpLocalTorusPreimage D v :=
      (Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr ⟨hyv, hle v⟩)
    have hHH' : H v ≤ H' := fun m hm => Subgroup.subset_closure (Set.mem_insert_of_mem (y v) hm)
    exact hmax v H' hHH' hH'le hH'comm (Subgroup.subset_closure (Set.mem_insert (y v) _))
  · intro t ht
    refine ⟨kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hle ht,
      Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩
    exact kpAdelicLocalProduct_commute D H hcomm hs ht

end Statement

/-- Kazhdan and Patterson, §II.1, p. 107: the restricted product `H̃_{*,𝔸}` of local maximal
abelian subgroups of the local torus covers is a maximal abelian subgroup of the preimage `H̃_𝔸`
of the adelic diagonal torus. -/
theorem kpFactorizableTorusMaximalAbelian : KPFactorizableTorusMaximalAbelianStatement.{u, w} := by
  intro K _ _ n _ r A _ D H hH
  exact kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D H hH

end Langlands.KazhdanPatterson

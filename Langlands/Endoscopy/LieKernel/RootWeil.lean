import Langlands.Endoscopy.TransferFactor.ADataChangeReduction
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Rational components of a Galois-stable weight decomposition -/

noncomputable section

open TensorProduct Langlands.Endoscopy.TransferFactor

universe u v w

namespace Langlands.Endoscopy.LieKernel.RootWeil

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {V : Type v} [AddCommGroup V] [Module F V]
  {X : Type w} [AddCommGroup X] [DecidableEq X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}

def act (σ : K ≃ₐ[F] K) : K ⊗[F] V →ₗ[F] K ⊗[F] V := σ.toLinearMap.rTensor V

@[simp] theorem act_tmul (σ : K ≃ₐ[F] K) (c : K) (v : V) :
    act σ (c ⊗ₜ[F] v) = σ c ⊗ₜ[F] v := rfl

theorem act_smul (σ : K ≃ₐ[F] K) (c : K) (z : K ⊗[F] V) :
    act σ (c • z) = σ c • act σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp only [TensorProduct.smul_tmul', smul_eq_mul, act_tmul, map_mul]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]

theorem descend [IsGalois F K] [FiniteDimensional F V] (z : K ⊗[F] V)
    (hz : ∀ σ : K ≃ₐ[F] K, act σ z = z) : ∃ v : V, (1 : K) ⊗ₜ[F] v = z := by
  let b := Module.finBasis F V
  let c := b.baseChange K
  have h (i) : ∃ a : F, algebraMap F K a = c.repr z i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have key (y : K ⊗[F] V) : σ (c.repr y i) = c.repr (act σ y) i := by
      induction y using TensorProduct.inductionOn with
      | tmul x v => simp only [c, act_tmul, Module.Basis.baseChange_repr_tmul, map_smul]
      | add a d ha hd => simp only [map_add, Finsupp.add_apply, ha, hd]
    rw [key, hz]
  choose a ha using h
  refine ⟨∑ i, a i • b i, ?_⟩
  conv_rhs => rw [← c.sum_repr z]
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha, TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]
  rw [show c i = (1 : K) ⊗ₜ[F] b i from b.baseChange_apply K i]

/-- The weights and their Galois action on a scalar extension. -/
structure Splitting (V : Type v) [AddCommGroup V] [Module F V]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) where
  W : X → Submodule K (K ⊗[F] V)
  internal : DirectSum.IsInternal W
  stable : IsGaloisRootSet ρ R
  support : ∀ i, i ≠ 0 → i ∉ R → W i = ⊥
  line : ∀ i ∈ R, Module.finrank K (W i) = 1
  galois : ∀ σ i z, z ∈ W i → act σ z ∈ W (ρ σ i)

namespace Splitting

variable (D : Splitting V ρ R)

def proj (i : X) : K ⊗[F] V →ₗ[K] K ⊗[F] V := by
  let := D.internal.chooseDecomposition
  exact { toFun := fun z => (DirectSum.decompose D.W z i).val
          map_add' := by intros; rw [DirectSum.decompose_add]; rfl
          map_smul' := by intros; rw [DirectSum.decompose_smul]; rfl }

theorem proj_mem (i : X) (z : K ⊗[F] V) : D.proj i z ∈ D.W i := by
  let := D.internal.chooseDecomposition
  exact (DirectSum.decompose D.W z i).property

theorem proj_of_mem {i : X} {z : K ⊗[F] V} (hz : z ∈ D.W i) (j : X) :
    D.proj j z = if i = j then z else 0 := by
  let := D.internal.chooseDecomposition
  split
  · subst j; exact DirectSum.decompose_of_mem_same D.W hz
  · exact DirectSum.decompose_of_mem_ne D.W hz ‹_›

theorem vanish {i : X} (hi : i ∉ insert 0 R) {z : K ⊗[F] V} (hz : z ∈ D.W i) : z = 0 := by
  rw [Finset.mem_insert, not_or] at hi
  rwa [D.support i hi.1 hi.2, Submodule.mem_bot] at hz

theorem sum_proj (z : K ⊗[F] V) : ∑ i ∈ insert 0 R, D.proj i z = z := by
  have hz : z ∈ iSup D.W := D.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction D.W (motive := fun y => ∑ i ∈ insert 0 R, D.proj i y = y)
    hz ?_ (by simp) ?_
  · intro i y hy
    by_cases hi : i ∈ insert 0 R
    · simp [D.proj_of_mem hy, hi]
    · simp [D.vanish hi hy]
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib, ha, hb]

theorem act_proj (σ : K ≃ₐ[F] K) (j : X) (z : K ⊗[F] V) :
    act σ (D.proj j z) = D.proj (ρ σ j) (act σ z) := by
  have hz : z ∈ iSup D.W := D.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction D.W (motive := fun y =>
    act σ (D.proj j y) = D.proj (ρ σ j) (act σ y)) hz ?_ (by simp) ?_
  · intro i y hy
    have inj : Function.Injective (ρ σ) := Function.LeftInverse.injective
      (show Function.LeftInverse (ρ σ⁻¹) (ρ σ) from ρ.inv_self_apply σ)
    simp only [D.proj_of_mem hy, D.proj_of_mem (D.galois σ _ y hy), inj.eq_iff]
    split <;> simp
  · intro a b ha hb
    simp only [map_add, ha, hb]

def coord (i : X) : V →ₗ[F] K ⊗[F] V :=
  ((D.proj i).restrictScalars F).comp (TensorProduct.mk F K V 1)

theorem coord_mem (i : X) (v : V) : D.coord i v ∈ D.W i := D.proj_mem i _

theorem act_coord (σ : K ≃ₐ[F] K) (i : X) (v : V) :
    act σ (D.coord i v) = D.coord (ρ σ i) v := by
  change act σ (D.proj i (1 ⊗ₜ[F] v)) = _
  rw [D.act_proj, act_tmul, map_one]; rfl

theorem sum_coord (v : V) : ∑ i ∈ insert 0 R, D.coord i v = (1 : K) ⊗ₜ[F] v :=
  D.sum_proj _

theorem realize [IsGalois F K] [FiniteDimensional F V] (f : X → K ⊗[F] V)
    (hf : ∀ i, f i ∈ D.W i) (hg : ∀ σ i, act σ (f i) = f (ρ σ i)) :
    ∃ v : V, ∀ i, D.coord i v = f i := by
  have hs (σ : K ≃ₐ[F] K) : act σ (∑ i ∈ insert 0 R, f i) = ∑ i ∈ insert 0 R, f i := by
    have h (τ : K ≃ₐ[F] K) (i) (hi : i ∈ insert 0 R) : ρ τ i ∈ insert 0 R := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · exact Finset.mem_insert_of_mem (D.stable.galois_mem τ i hi)
    rw [map_sum]
    exact Finset.sum_nbij' (ρ σ) (ρ σ⁻¹) (h _) (h _)
      (fun i _ => ρ.inv_self_apply σ i) (fun i _ => ρ.self_inv_apply σ i) (fun i _ => hg σ i)
  obtain ⟨v, hv⟩ := descend _ hs
  refine ⟨v, fun i => ?_⟩
  change D.proj i (1 ⊗ₜ[F] v) = _
  rw [hv, map_sum]
  simp only [fun j => D.proj_of_mem (hf j) i, Finset.sum_ite_eq', ite_eq_left_iff]
  exact fun hi => (D.vanish hi (hf i)).symm

theorem coord_ext {v w : V} (h : ∀ i, D.coord i v = D.coord i w) : v = w := by
  have ht : (1 : K) ⊗ₜ[F] v = (1 : K) ⊗ₜ[F] w := by
    rw [← D.sum_coord v, ← D.sum_coord w]
    exact Finset.sum_congr rfl fun i _ => h i
  let b := Module.Free.chooseBasis F V
  apply b.repr.injective
  ext i
  apply (algebraMap F K).injective
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using
    congrArg (fun y => (b.baseChange K).repr y i) ht

theorem coord_nonzero {i : X} (hi : i ∈ R) : ∃ v, D.coord i v ≠ 0 := by
  by_contra! h
  have hzero (z : K ⊗[F] V) : D.proj i z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      have hv : D.proj i (1 ⊗ₜ[F] v) = 0 := h v
      rw [show c ⊗ₜ[F] v = c • ((1 : K) ⊗ₜ[F] v) by rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul, hv, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have hb : D.W i = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have he := D.proj_of_mem hz i
    simpa [hzero] using he.symm
  have h1 := D.line i hi
  rw [hb, finrank_bot] at h1
  exact Nat.zero_ne_one h1

/-- Rational vectors supported in a set of weights. -/
def piece (s : X → Prop) : Submodule F V where
  carrier := {v | ∀ i, ¬ s i → D.coord i v = 0}
  zero_mem' := fun i _ => map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' := fun c x hx i hi => by rw [map_smul, hx i hi, smul_zero]

theorem piece_internal [IsGalois F K] [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (t : X → ι) (ht : ∀ σ i, t (ρ σ i) = t i) :
    DirectSum.IsInternal (fun j => D.piece (fun i => t i = j)) := by
  let U := fun j => D.piece (fun i => t i = j)
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro j
    apply Submodule.disjoint_def.mpr
    intro v hv hv'
    apply D.coord_ext
    intro i
    rw [map_zero]
    by_cases h : t i = j
    · have hl : (⨆ k, ⨆ (_ : k ≠ j), U k) ≤ LinearMap.ker (D.coord i) := by
        refine iSup_le fun k => iSup_le fun hk x hx => ?_
        exact hx i (fun he => hk (he.symm.trans h))
      exact hl hv'
    · exact hv i h
  · apply top_unique
    intro v _
    have h (j : ι) : ∃ w : V, ∀ i, D.coord i w = if t i = j then D.coord i v else 0 := by
      apply D.realize
      · intro i; split
        · exact D.coord_mem _ _
        · exact zero_mem _
      · intro σ i; rw [ht]; split <;> simp [D.act_coord]
    choose w hw using h
    have hw' (j : ι) : w j ∈ U j := fun i hi => by rw [hw, ite_eq_right hi]
    have he : v = ∑ j, w j := by
      apply D.coord_ext
      intro i; simp [map_sum, hw]
    rw [he]
    exact Submodule.sum_mem _ fun j _ => le_iSup U j (hw' j)

theorem scale [IsGalois F K] [FiniteDimensional F V] (s : X → Prop) (f : X → K)
    (hg : ∀ σ i, f (ρ σ i) = σ (f i)) (hn : ∀ i, s i → f i ≠ 0) :
    ∃ e : D.piece s ≃ₗ[F] D.piece s, ∀ (x : D.piece s) i,
      D.coord i (e x) = f i • D.coord i x := by
  have h (v : D.piece s) : ∃ w : D.piece s, ∀ i, D.coord i w = f i • D.coord i v := by
    obtain ⟨w, hw⟩ := D.realize (fun i => f i • D.coord i v)
      (fun i => Submodule.smul_mem _ _ (D.coord_mem i v))
      (fun σ i => by rw [act_smul, D.act_coord, hg])
    exact ⟨⟨w, fun i hi => by rw [hw, v.property i hi, smul_zero]⟩, hw⟩
  choose g hg' using h
  let A : D.piece s →ₗ[F] D.piece s := {
    toFun := g
    map_add' := fun x y => Subtype.ext <| D.coord_ext fun i => by
      simp only [Submodule.coe_add, map_add, hg', smul_add]
    map_smul' := fun c x => Subtype.ext <| D.coord_ext fun i => by
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul, hg']
      exact smul_comm _ _ _ }
  have hi : Function.Injective A := by
    intro x y he
    apply Subtype.ext
    apply D.coord_ext
    intro i
    by_cases hs : s i
    · apply smul_right_injective _ (hn i hs)
      dsimp only
      rw [← hg', ← hg', show g x = g y from he]
    · rw [x.property _ hs, y.property _ hs]
  exact ⟨LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, hg'⟩

/-- Pairings whose scalar extension only couples opposite weights. -/
def Opposite (B : LinearMap.BilinForm F V) : Prop :=
  ∀ i j, j ≠ -i → ∀ x ∈ D.W i, ∀ y ∈ D.W j, B.baseChange K x y = 0

theorem pairing {B : LinearMap.BilinForm F V} (ho : D.Opposite B) (x y : V) :
    algebraMap F K (B x y) =
      ∑ i ∈ insert 0 R, B.baseChange K (D.coord i x) (D.coord (-i) y) := by
  have h (i) (hi : i ∈ insert 0 R) : -i ∈ insert 0 R := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · exact Finset.mem_insert_of_mem (D.stable.neg_mem _ hi)
  have he : algebraMap F K (B x y) = B.baseChange K (1 ⊗ₜ[F] x) (1 ⊗ₜ[F] y) := by
    simp [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  rw [he, ← D.sum_coord x, ← D.sum_coord y, map_sum (B.baseChange K), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum]
  exact Finset.sum_eq_single_of_mem (-i) (h i hi) fun j _ hne =>
    ho i j hne _ (D.coord_mem _ _) _ (D.coord_mem _ _)

theorem piece_orthogonal {B : LinearMap.BilinForm F V} (ho : D.Opposite B)
    {ι : Type*} (t : X → ι) (ht : ∀ i, t (-i) = t i) (j k : ι) (hne : j ≠ k)
    (x : V) (hx : x ∈ D.piece (fun i => t i = j)) (y : V)
    (hy : y ∈ D.piece (fun i => t i = k)) : B x y = 0 := by
  apply (algebraMap F K).injective
  rw [D.pairing ho, map_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : t i = j
  · rw [hy (-i) (fun he => hne (hi.symm.trans ((ht i).symm.trans he))), map_zero]
  · rw [hx i hi, map_zero, LinearMap.zero_apply]

end Splitting
end Langlands.Endoscopy.LieKernel.RootWeil

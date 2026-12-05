import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.WellFounded

/-! # Specialization of nonzero solutions of Laurent families of linear equations

A family `f : ι → E` of vectors is Laurent in a family `c : ι → ℂˣ` of nonzero scalars when
`f i = ∑_{m ∈ s} (c i)^m • w m` for one finite set `s` of integers and fixed vectors `w m`.
When `c` is injective, a family of linear equations on a finite-dimensional space whose
coefficients are Laurent in `c` and which has a nonzero solution for infinitely many indices has
a nonzero solution for every index. -/

noncomputable section

open scoped BigOperators

namespace Langlands.LaurentFamily

universe uι uE uF uG uκ uV uW

variable {ι : Type uι} (c : ι → ℂˣ)

/-- A family of vectors is Laurent in `c` when it is a finite combination of fixed vectors whose
coefficients are integral powers of `c i`. -/
def IsLaurent {E : Type uE} [AddCommGroup E] [Module ℂ E] (f : ι → E) : Prop :=
  ∃ (s : Finset ℤ) (w : ℤ → E), ∀ i, f i = ∑ m ∈ s, ((c i ^ m : ℂˣ) : ℂ) • w m

variable {c}
variable {E : Type uE} [AddCommGroup E] [Module ℂ E] {F : Type uF} [AddCommGroup F] [Module ℂ F]

/-- A finite combination of monomials indexed by any finite set is Laurent. -/
theorem isLaurent_of_eq_sum {κ : Type uκ} (u : Finset κ) (e : κ → ℤ) (w : κ → E) {f : ι → E}
    (hf : ∀ i, f i = ∑ k ∈ u, ((c i ^ e k : ℂˣ) : ℂ) • w k) : IsLaurent c f := by
  classical
  refine ⟨u.image e, fun m => ∑ k ∈ u with e k = m, w k, fun i => ?_⟩
  have hfib : ∀ m ∈ u.image e, ((c i ^ m : ℂˣ) : ℂ) • ∑ k ∈ u with e k = m, w k =
      ∑ k ∈ u with e k = m, ((c i ^ e k : ℂˣ) : ℂ) • w k := by
    intro m _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl hfib,
    Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem e hk), hf i]

theorem isLaurent_const (v : E) : IsLaurent c (fun _ => v) :=
  ⟨{0}, fun _ => v, fun i => by simp⟩

theorem IsLaurent.add {f g : ι → E} (hf : IsLaurent c f) (hg : IsLaurent c g) :
    IsLaurent c (fun i => f i + g i) := by
  obtain ⟨s, w, hf⟩ := hf
  obtain ⟨t, v, hg⟩ := hg
  refine isLaurent_of_eq_sum (s.disjSum t) (Sum.elim id id) (Sum.elim w v) (fun i => ?_)
  rw [hf, hg, Finset.sum_disjSum]
  rfl

theorem IsLaurent.map {f : ι → E} (hf : IsLaurent c f) (L : E →ₗ[ℂ] F) :
    IsLaurent c (fun i => L (f i)) := by
  obtain ⟨s, w, hf⟩ := hf
  refine ⟨s, fun m => L (w m), fun i => ?_⟩
  change L (f i) = _
  rw [hf i, map_sum]
  simp only [map_smul]

theorem IsLaurent.sub {f g : ι → E} (hf : IsLaurent c f) (hg : IsLaurent c g) :
    IsLaurent c (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg, LinearMap.neg_apply, LinearMap.id_apply] using
    hf.add (hg.map (-LinearMap.id))

theorem IsLaurent.sum {κ : Type uκ} (u : Finset κ) {f : κ → ι → E}
    (hf : ∀ k ∈ u, IsLaurent c (f k)) : IsLaurent c (fun i => ∑ k ∈ u, f k i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using isLaurent_const (c := c) (0 : E)
  | insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The image of two Laurent families under a bilinear map is Laurent. -/
theorem IsLaurent.bilinear {H : Type uG} [AddCommGroup H] [Module ℂ H]
    (β : E →ₗ[ℂ] F →ₗ[ℂ] H) {f : ι → E} {g : ι → F}
    (hf : IsLaurent c f) (hg : IsLaurent c g) : IsLaurent c (fun i => β (f i) (g i)) := by
  obtain ⟨s, w, hf⟩ := hf
  obtain ⟨t, v, hg⟩ := hg
  refine isLaurent_of_eq_sum (s ×ˢ t) (fun p => p.1 + p.2) (fun p => β (w p.1) (v p.2))
    (fun i => ?_)
  rw [hf, hg, Finset.sum_product]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, zpow_add, Units.val_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm]

theorem IsLaurent.mul {f g : ι → ℂ} (hf : IsLaurent c f) (hg : IsLaurent c g) :
    IsLaurent c (fun i => f i * g i) :=
  hf.bilinear (LinearMap.mul ℂ ℂ) hg

theorem IsLaurent.prod {κ : Type uκ} (u : Finset κ) {f : κ → ι → ℂ}
    (hf : ∀ k ∈ u, IsLaurent c (f k)) : IsLaurent c (fun i => ∏ k ∈ u, f k i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using isLaurent_const (c := c) (1 : ℂ)
  | insert a u ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).mul
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- A family of functions on a finite type is Laurent when each coordinate is. -/
theorem IsLaurent.pi {κ : Type uκ} [Fintype κ] [DecidableEq κ] {f : ι → κ → E}
    (hf : ∀ k, IsLaurent c (fun i => f i k)) : IsLaurent c f := by
  have hsum : f = fun i => ∑ k, Pi.single k (f i k) :=
    funext fun i => (Finset.univ_sum_single (f i)).symm
  rw [hsum]
  exact IsLaurent.sum _ fun k _ => (hf k).map (LinearMap.single ℂ (fun _ : κ => E) k)

/-- A scalar Laurent family that vanishes at infinitely many indices vanishes everywhere, when
`c` is injective. -/
theorem IsLaurent.eq_zero_of_infinite (hc : Function.Injective c) {f : ι → ℂ}
    (hf : IsLaurent c f) (h : {i | f i = 0}.Infinite) (i : ι) : f i = 0 := by
  classical
  obtain ⟨s, w, hf⟩ := hf
  let N : ℕ := ∑ m ∈ s, m.natAbs
  have hN : ∀ m ∈ s, 0 ≤ m + N := by
    intro m hm
    have h1 : m.natAbs ≤ N := Finset.single_le_sum (f := fun m : ℤ => m.natAbs)
      (fun _ _ => Nat.zero_le _) hm
    have h2 : -m ≤ (m.natAbs : ℤ) := by
      rw [← Int.natAbs_neg]
      exact Int.le_natAbs
    omega
  let p : Polynomial ℂ := ∑ m ∈ s, Polynomial.C (w m) * Polynomial.X ^ (m + N).toNat
  have hp : ∀ j, p.eval (c j : ℂ) = (c j : ℂ) ^ N * f j := by
    intro j
    have hc0 : (c j : ℂ) ≠ 0 := (c j).ne_zero
    rw [hf j, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul, Units.val_zpow_eq_zpow_val, ← zpow_natCast (c j : ℂ) (m + N).toNat,
      Int.toNat_of_nonneg (hN m hm), zpow_add₀ hc0, zpow_natCast]
    ring
  have hroots : {x | p.IsRoot x}.Infinite := by
    have hinj : Function.Injective (fun j => (c j : ℂ)) :=
      fun a b hab => hc (Units.ext hab)
    refine (h.image hinj.injOn).mono ?_
    rintro _ ⟨j, hj, rfl⟩
    change p.eval (c j : ℂ) = 0
    rw [hp j, show f j = 0 from hj, mul_zero]
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hroots
  have hi := hp i
  rw [hp0, Polynomial.eval_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (pow_ne_zero _ (c i).ne_zero)

/-- **Specialization of solutions.** Let `L g i : E → F` be linear maps on a
finite-dimensional space, Laurent in an injective family `c`. If for infinitely many `i` some
nonzero vector is killed by every `L g i`, then this happens for every `i`. -/
theorem exists_ne_zero_forall_eq_zero [FiniteDimensional ℂ E] {κ : Type uκ}
    (L : κ → ι → E →ₗ[ℂ] F) (hL : ∀ g x, IsLaurent c (fun i => L g i x))
    (hc : Function.Injective c)
    (h : {i | ∃ x : E, x ≠ 0 ∧ ∀ g, L g i x = 0}.Infinite) (i : ι) :
    ∃ x : E, x ≠ 0 ∧ ∀ g, L g i x = 0 := by
  classical
  by_contra hi
  push Not at hi
  let S : Finset κ → Submodule ℂ E := fun t => ⨅ g ∈ t, LinearMap.ker (L g i)
  let t : Finset κ := Function.argmin (fun t => Module.finrank ℂ (S t))
  have hSt : ∀ g, S t ≤ LinearMap.ker (L g i) := by
    intro g
    have hle : S (insert g t) ≤ S t := by
      intro x hx
      simp only [S, Submodule.mem_iInf] at hx ⊢
      exact fun k hk => hx k (Finset.mem_insert_of_mem hk)
    have heq : S (insert g t) = S t :=
      Submodule.eq_of_le_of_finrank_le hle
        (Function.argmin_le (fun t => Module.finrank ℂ (S t)) (insert g t))
    rw [← heq]
    intro x hx
    simp only [S, Submodule.mem_iInf] at hx
    exact hx g (Finset.mem_insert_self g t)
  let M : ι → E →ₗ[ℂ] (t → F) := fun j => LinearMap.pi (fun g : t => L g j)
  have hMker : LinearMap.ker (M i) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨g, hg⟩ := hi x hx0
    apply hg
    have hxS : x ∈ S t := by
      simp only [S, Submodule.mem_iInf]
      intro k hk
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩
      exact LinearMap.mem_ker.mpr this
    exact LinearMap.mem_ker.mp (hSt g hxS)
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (M i) hMker
  let N : ι → E →ₗ[ℂ] E := fun j => R ∘ₗ M j
  have hN : ∀ x, IsLaurent c (fun j => N j x) := fun x =>
    (IsLaurent.pi (fun g : t => hL g.val x)).map R
  let b := Module.finBasis ℂ E
  let d : ι → ℂ := fun j => LinearMap.det (N j)
  have hd : IsLaurent c d := by
    have hentry : ∀ a k, IsLaurent c (fun j => LinearMap.toMatrix b b (N j) a k) :=
      fun a k => by
        simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
          (hN (b k)).map (b.coord a)
    have hexp : d = fun j => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ E)),
        (Equiv.Perm.sign σ : ℂ) * ∏ k, LinearMap.toMatrix b b (N j) (σ k) k := by
      funext j
      simp only [d, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    rw [hexp]
    exact IsLaurent.sum _ fun σ _ =>
      (isLaurent_const _).mul (IsLaurent.prod _ fun k _ => hentry (σ k) k)
  have hdi : d i = 1 := by
    simp only [d, N, hR, LinearMap.det_id]
  have hfin : {j | d j = 0}.Finite := by
    by_contra hinf
    have h0 := hd.eq_zero_of_infinite hc hinf i
    rw [hdi] at h0
    exact one_ne_zero h0
  apply h
  refine hfin.subset ?_
  rintro j ⟨x, hx0, hx⟩
  by_contra hdj
  have hunit : IsUnit (N j) :=
    (LinearMap.isUnit_iff_isUnit_det (N j)).mpr (isUnit_iff_ne_zero.mpr hdj)
  have hMx : M j x = 0 := funext fun g => hx g.val
  have hNx : N j x = 0 := by
    change R (M j x) = 0
    rw [hMx, map_zero]
  exact hx0 (((Module.End.isUnit_iff (N j)).mp hunit).1 (hNx.trans (map_zero _).symm))

/-- **Specialization of commuting maps.** Let `A g i` and `B g i` be operators on
finite-dimensional spaces `V` and `W`, Laurent in an injective family `c`. If for infinitely many
`i` some nonzero linear map `V → W` intertwines every `A g i` with `B g i`, then such a map
exists for every `i`. -/
theorem exists_ne_zero_commuting {V : Type uE} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Type uF} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {κ : Type uκ} (A : κ → ι → Module.End ℂ V) (B : κ → ι → Module.End ℂ W)
    (hA : ∀ g v, IsLaurent c (fun i => A g i v)) (hB : ∀ g w, IsLaurent c (fun i => B g i w))
    (hc : Function.Injective c)
    (h : {i | ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, T ∘ₗ A g i = B g i ∘ₗ T}.Infinite) (i : ι) :
    ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, T ∘ₗ A g i = B g i ∘ₗ T := by
  classical
  let L : κ → ι → (V →ₗ[ℂ] W) →ₗ[ℂ] (V →ₗ[ℂ] W) := fun g j =>
    { toFun := fun T => T ∘ₗ A g j - B g j ∘ₗ T
      map_add' := fun T T' => by
        ext v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun a T => by
        ext v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_sub] }
  have hLapply : ∀ g j T, L g j T = T ∘ₗ A g j - B g j ∘ₗ T := fun _ _ _ => rfl
  let bV := Module.finBasis ℂ V
  have hL : ∀ g T, IsLaurent c (fun j => L g j T) := by
    intro g T
    simp only [hLapply]
    have h1 : IsLaurent c (fun j => T ∘ₗ A g j) := by
      have he : ∀ j, T ∘ₗ A g j = bV.constr ℂ (fun k => T (A g j (bV k))) :=
        fun j => (bV.constr_self ℂ (T ∘ₗ A g j)).symm
      simp only [he]
      exact (IsLaurent.pi fun k => (hA g (bV k)).map T).map (bV.constr ℂ).toLinearMap
    have h2 : IsLaurent c (fun j => B g j ∘ₗ T) := by
      have he : ∀ j, B g j ∘ₗ T = bV.constr ℂ (fun k => B g j (T (bV k))) :=
        fun j => (bV.constr_self ℂ (B g j ∘ₗ T)).symm
      simp only [he]
      exact (IsLaurent.pi fun k => hB g (T (bV k))).map (bV.constr ℂ).toLinearMap
    exact h1.sub h2
  have hset : {j | ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, L g j T = 0} =
      {j | ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, T ∘ₗ A g j = B g j ∘ₗ T} := by
    ext j
    simp only [Set.mem_ofPred_eq, hLapply, sub_eq_zero]
  obtain ⟨T, hT0, hT⟩ := exists_ne_zero_forall_eq_zero L hL hc (hset ▸ h) i
  exact ⟨T, hT0, fun g => sub_eq_zero.mp (hT g)⟩

/-- **Specialization of commuting maps between varying spaces.** Let `A g i` and `B g i` be
operators on spaces `V i` and `W i` identified with fixed finite-dimensional spaces `V` and `W` by
linear equivalences `eV i` and `eW i`, such that the transported operators are Laurent in an
injective family `c`. If for infinitely many `i` some nonzero linear map `V i → W i` intertwines
every `A g i` with `B g i`, then such a map exists for every `i`. -/
theorem exists_ne_zero_commuting_of_equiv {V : Type uE} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Type uF} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {Vi : ι → Type uV} [∀ i, AddCommGroup (Vi i)] [∀ i, Module ℂ (Vi i)]
    {Wi : ι → Type uW} [∀ i, AddCommGroup (Wi i)] [∀ i, Module ℂ (Wi i)]
    (eV : ∀ i, Vi i ≃ₗ[ℂ] V) (eW : ∀ i, Wi i ≃ₗ[ℂ] W)
    {κ : Type uκ} (A : κ → ∀ i, Module.End ℂ (Vi i)) (B : κ → ∀ i, Module.End ℂ (Wi i))
    (hA : ∀ g v, IsLaurent c (fun i => eV i (A g i ((eV i).symm v))))
    (hB : ∀ g w, IsLaurent c (fun i => eW i (B g i ((eW i).symm w))))
    (hc : Function.Injective c)
    (h : {i | ∃ T : Vi i →ₗ[ℂ] Wi i, T ≠ 0 ∧ ∀ g, T ∘ₗ A g i = B g i ∘ₗ T}.Infinite) (i : ι) :
    ∃ T : Vi i →ₗ[ℂ] Wi i, T ≠ 0 ∧ ∀ g, T ∘ₗ A g i = B g i ∘ₗ T := by
  let A' : κ → ι → Module.End ℂ V := fun g j =>
    (eV j).toLinearMap ∘ₗ A g j ∘ₗ (eV j).symm.toLinearMap
  let B' : κ → ι → Module.End ℂ W := fun g j =>
    (eW j).toLinearMap ∘ₗ B g j ∘ₗ (eW j).symm.toLinearMap
  have key : ∀ j, (∃ T : Vi j →ₗ[ℂ] Wi j, T ≠ 0 ∧ ∀ g, T ∘ₗ A g j = B g j ∘ₗ T) ↔
      (∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, T ∘ₗ A' g j = B' g j ∘ₗ T) := by
    intro j
    constructor
    · rintro ⟨T, hT0, hT⟩
      refine ⟨(eW j).toLinearMap ∘ₗ T ∘ₗ (eV j).symm.toLinearMap, fun h0 => hT0 ?_, fun g => ?_⟩
      · ext v
        have h1 := LinearMap.congr_fun h0 (eV j v)
        simpa using h1
      · ext v
        have h1 := LinearMap.congr_fun (hT g) ((eV j).symm v)
        simp only [LinearMap.comp_apply] at h1
        simp [A', B', h1]
    · rintro ⟨T, hT0, hT⟩
      refine ⟨(eW j).symm.toLinearMap ∘ₗ T ∘ₗ (eV j).toLinearMap, fun h0 => hT0 ?_, fun g => ?_⟩
      · ext v
        have h1 := LinearMap.congr_fun h0 ((eV j).symm v)
        simpa using h1
      · ext v
        have h1 := LinearMap.congr_fun (hT g) (eV j v)
        simp only [A', B', LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply] at h1 ⊢
        rw [h1, LinearEquiv.symm_apply_apply]
  have hset : {j | ∃ T : Vi j →ₗ[ℂ] Wi j, T ≠ 0 ∧ ∀ g, T ∘ₗ A g j = B g j ∘ₗ T} =
      {j | ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ g, T ∘ₗ A' g j = B' g j ∘ₗ T} := Set.ext key
  rw [hset] at h
  exact (key i).mpr (exists_ne_zero_commuting A' B' (fun g v => hA g v) (fun g w => hB g w) hc h i)

end Langlands.LaurentFamily

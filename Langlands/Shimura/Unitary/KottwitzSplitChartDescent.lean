import Langlands.Shimura.Unitary.KottwitzSplitChartNormFibre
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Regular centralizers and Frobenius descent at a split chart

Algebraic tools for comparing an ordinary centralizer with a Frobenius twisted centralizer:

* matrices over any commutative `F`-algebra that commute with a matrix over the field `F` with
  separable characteristic polynomial commute with each other
  (`commute_of_commute_map_of_separable`);
* fixed points of `φ ⊗ id` on `L ⊗[F] R` come from `F ⊗[F] R` when the fixed points of `φ` on
  `L` are the scalars (`tensorProductMap_fixed_mem_range`);
* the ordered product `u · τ(u) ⋯ τ^{l-1}(u)` and its behaviour under twisted conjugation
  (`iteratedNorm`, `iteratedNorm_twistedConj`, `inv_mul_iteratedNorm_mul`);
* descent of similitude points along an injective coefficient map
  (`AlgebraInvolution.exists_pointsMap_eq_of_fixed`).

See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

section RegularCommutant

open _root_.Polynomial

/-- Over an algebraically closed field, two matrices commuting with a matrix whose
characteristic polynomial is separable commute with each other. -/
theorem commute_of_separable_charpoly_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k]
    {m : ℕ} {a b b' : Matrix (Fin m) (Fin m) k} (ha : a.charpoly.Separable)
    (hb : Commute a b) (hb' : Commute a b') : Commute b b' := by
  let toEnd : Matrix (Fin m) (Fin m) k ≃ₐ[k] Module.End k (Fin m → k) :=
    Matrix.toLinAlgEquiv'
  let α := toEnd a
  let β := toEnd b
  let β' := toEnd b'
  have hβ : Commute α β := hb.map toEnd
  have hβ' : Commute α β' := hb'.map toEnd
  have hsep : α.charpoly.Separable := by
    change a.toLin'.charpoly.Separable
    rwa [Matrix.charpoly_toLin']
  have hs : α.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree α.aeval_self_charpoly
  apply toEnd.injective
  rw [map_mul, map_mul, ← LinearMap.eqLocus_eq_top, eq_top_iff, ← hs.iSup_eigenspace_eq_top]
  apply iSup_le
  intro μ
  have hdim : Module.finrank k (α.eigenspace μ) ≤ 1 :=
    (α.finrank_eigenspace_le μ).trans (rootMultiplicity_le_one_of_separable hsep μ)
  obtain ⟨v, hv⟩ := ((α.eigenspace μ).finrank_le_one_iff_isPrincipal.mp hdim).principal
  have hv' : v ∈ α.eigenspace μ := hv.symm ▸ Submodule.mem_span_singleton_self v
  have hvb : β v ∈ α.eigenspace μ := Module.End.mapsTo_genEigenspace_of_comm hβ μ 1 hv'
  have hvb' : β' v ∈ α.eigenspace μ := Module.End.mapsTo_genEigenspace_of_comm hβ' μ 1 hv'
  rw [hv, Submodule.span_le]
  intro w hw
  have hw' : w = v := Set.mem_singleton_iff.mp hw
  subst w
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hv ▸ hvb)
  obtain ⟨s, hs'⟩ := Submodule.mem_span_singleton.mp (hv ▸ hvb')
  change β (β' v) = β' (β v)
  rw [← ht, ← hs', map_smul, map_smul, ← ht, ← hs', smul_smul, smul_smul, mul_comm s t]

/-- Over a field, two matrices commuting with a matrix whose characteristic polynomial is
separable commute with each other. -/
theorem commute_of_separable_charpoly {k : Type*} [Field k] {m : ℕ}
    {a b b' : Matrix (Fin m) (Fin m) k} (ha : a.charpoly.Separable)
    (hb : Commute a b) (hb' : Commute a b') : Commute b b' := by
  let f := (algebraMap k (AlgebraicClosure k)).mapMatrix (m := Fin m)
  have hs : (f a).charpoly.Separable := by
    change (a.map (algebraMap k (AlgebraicClosure k))).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact ha.map
  have h := commute_of_separable_charpoly_of_isAlgClosed hs (hb.map f) (hb'.map f)
  change b * b' = b' * b
  exact Matrix.map_injective (algebraMap k (AlgebraicClosure k)).injective
    (show f (b * b') = f (b' * b) by rw [map_mul, map_mul, h.eq])

variable {F : Type*} [Field F] (C : Type*) [CommRing C] [Algebra F C] {m : ℕ}

variable (m) in
/-- The commutator map `y ↦ y a - a y` on matrices over `F`. -/
def commutatorMap (a : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) (Fin m) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
  LinearMap.mulRight F a - LinearMap.mulLeft F a

theorem lTensor_commutatorMap (a : Matrix (Fin m) (Fin m) F)
    (u : C ⊗[F] Matrix (Fin m) (Fin m) F) :
    TensorProduct.AlgebraTensorModule.lTensor C C (commutatorMap m a) u =
      u * ((1 : C) ⊗ₜ a) - ((1 : C) ⊗ₜ a) * u := by
  induction u using TensorProduct.inductionOn with
  | tmul c y =>
    simp [commutatorMap, Algebra.TensorProduct.tmul_mul_tmul]
  | add u v hu hv =>
    rw [map_add, hu, hv, add_mul, mul_add]
    abel

theorem commute_of_mem_range_lTensor {a : Matrix (Fin m) (Fin m) F} (ha : a.charpoly.Separable)
    {u v : C ⊗[F] Matrix (Fin m) (Fin m) F}
    (hu : u ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor C C
      (LinearMap.ker (commutatorMap m a)).subtype))
    (hv : v ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor C C
      (LinearMap.ker (commutatorMap m a)).subtype)) :
    Commute u v := by
  have hcomm : ∀ y : LinearMap.ker (commutatorMap m a), Commute a y.1 := by
    intro y
    have hy : y.1 * a - a * y.1 = 0 := y.2
    exact (sub_eq_zero.mp hy).symm
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  induction u using TensorProduct.inductionOn with
  | tmul c y =>
    induction v using TensorProduct.inductionOn with
    | tmul c' y' =>
      simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply]
      change (c ⊗ₜ[F] y.1) * (c' ⊗ₜ[F] y'.1) = (c' ⊗ₜ[F] y'.1) * (c ⊗ₜ[F] y.1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm c,
        (commute_of_separable_charpoly ha (hcomm y) (hcomm y')).eq]
    | add v w hv hw =>
      rw [map_add]
      exact hv.add_right hw
  | add u w hu hw =>
    rw [map_add]
    exact hu.add_left hw

/-- Two matrices over a commutative `F`-algebra that commute with the image of a matrix over `F`
with separable characteristic polynomial commute with each other. -/
theorem commute_of_commute_map_of_separable {a : Matrix (Fin m) (Fin m) F}
    (ha : a.charpoly.Separable) {b b' : Matrix (Fin m) (Fin m) C}
    (hb : Commute b (a.map (algebraMap F C))) (hb' : Commute b' (a.map (algebraMap F C))) :
    Commute b b' := by
  let e := matrixEquivTensor (Fin m) F C
  have hea : e (a.map (algebraMap F C)) = (1 : C) ⊗ₜ a := by
    have h1 : (matrixEquivTensor (Fin m) F C).symm ((1 : C) ⊗ₜ a) = a.map (algebraMap F C) := by
      rw [matrixEquivTensor_apply_symm, one_smul]
    rw [← h1]
    exact e.apply_symm_apply _
  have hker : ∀ y : Matrix (Fin m) (Fin m) C, Commute y (a.map (algebraMap F C)) →
      e y ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor C C
        (LinearMap.ker (commutatorMap m a)).subtype) := by
    intro y hy
    rw [← Module.Flat.ker_lTensor_eq C C (commutatorMap m a), LinearMap.mem_ker,
      lTensor_commutatorMap, ← hea, ← map_mul, ← map_mul, hy.eq, sub_self]
  have h := commute_of_mem_range_lTensor C ha (hker b hb) (hker b' hb')
  change b * b' = b' * b
  apply e.injective
  rw [map_mul, map_mul, h.eq]

end RegularCommutant

section FlatDescent

variable {k N P M : Type*} [CommRing k] [AddCommGroup N] [AddCommGroup P] [AddCommGroup M]
variable [Module k N] [Module k P] [Module k M]

/-- Fixed points descend along a flat scalar extension: if every fixed point of `Φ` lies in
the range of `ι`, then every fixed point of `Φ ⊗ M` lies in the range of `ι ⊗ M`. -/
theorem rTensor_mem_range_of_fixed [Module.Flat k M] (ι : N →ₗ[k] P) (Φ : P →ₗ[k] P)
    (hfix : ∀ t, Φ t = t → t ∈ LinearMap.range ι) (t : P ⊗[k] M)
    (ht : Φ.rTensor M t = t) : t ∈ LinearMap.range (ι.rTensor M) := by
  let g : P →ₗ[k] P := Φ - LinearMap.id
  have hex := Module.Flat.rTensor_exact M (LinearMap.exact_subtype_ker_map g)
  have hg : g.rTensor M t = 0 := by
    simp only [g, LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply,
      LinearMap.id_apply, ht, sub_self]
  obtain ⟨y, rfl⟩ := (hex t).mp hg
  clear ht hg hex
  induction y using TensorProduct.inductionOn with
  | tmul e m =>
    have he : Φ e.1 = e.1 := by
      have h0 : (Φ - LinearMap.id : P →ₗ[k] P) e.1 = 0 := e.2
      rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
    obtain ⟨a, ha⟩ := hfix e.1 he
    refine ⟨a ⊗ₜ m, ?_⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ha]
    rfl
  | add y y' hy hy' =>
    rw [map_add]
    exact Submodule.add_mem _ hy hy'

variable {F L R : Type*} [Field F] [CommRing L] [Algebra F L] [CommRing R] [Algebra F R]

theorem tensorProductMap_id_eq_rTensor {L' : Type*} [CommRing L'] [Algebra F L']
    (f : L →ₐ[F] L') (t : L ⊗[F] R) :
    Algebra.TensorProduct.map f (AlgHom.id F R) t = f.toLinearMap.rTensor R t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Scalar extension of an injective map of `F`-algebras along any `F`-algebra is injective. -/
theorem tensorProductMap_id_injective {L' : Type*} [CommRing L'] [Algebra F L']
    {f : L →ₐ[F] L'} (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id F R)) := by
  intro x y hxy
  rw [tensorProductMap_id_eq_rTensor, tensorProductMap_id_eq_rTensor] at hxy
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf hxy

/-- If the fixed points of `φ` on `L` are the scalars, the fixed points of `φ ⊗ id` on
`L ⊗[F] R` are the scalar extensions of `F ⊗[F] R`. -/
theorem tensorProductMap_fixed_mem_range (φ : L →ₐ[F] L)
    (hφ : ∀ a, φ a = a → a ∈ Set.range (algebraMap F L)) (t : L ⊗[F] R)
    (ht : Algebra.TensorProduct.map φ (AlgHom.id F R) t = t) :
    t ∈ Set.range (Algebra.TensorProduct.map (Algebra.ofId F L) (AlgHom.id F R)) := by
  rw [tensorProductMap_id_eq_rTensor] at ht
  obtain ⟨y, hy⟩ := rTensor_mem_range_of_fixed (Algebra.ofId F L).toLinearMap φ.toLinearMap
    (fun a ha => by
      obtain ⟨c, hc⟩ := hφ a ha
      exact ⟨c, hc⟩) t ht
  exact ⟨y, by rw [tensorProductMap_id_eq_rTensor]; exact hy⟩

end FlatDescent

section IteratedNorm

variable {G : Type*} [Group G] (τ : G →* G)

/-- The ordered product `u · τ(u) ⋯ τ^{l-1}(u)`. -/
def iteratedNorm (l : ℕ) (u : G) : G :=
  ((List.range l).map fun i => τ^[i] u).prod

theorem iteratedNorm_succ (l : ℕ) (u : G) :
    iteratedNorm τ (l + 1) u = iteratedNorm τ l u * τ^[l] u := by
  simp [iteratedNorm, List.range_succ]

/-- Twisted conjugation of `u` by `t` conjugates its ordered product, up to `τ^l(t)`. -/
theorem iteratedNorm_twistedConj (l : ℕ) (t u : G) :
    iteratedNorm τ l (t⁻¹ * u * τ t) = t⁻¹ * iteratedNorm τ l u * τ^[l] t := by
  induction l with
  | zero => simp [iteratedNorm]
  | succ l ih =>
    rw [iteratedNorm_succ, iteratedNorm_succ, ih, iterate_map_mul, iterate_map_mul,
      iterate_map_inv, ← Function.iterate_succ_apply]
    group

/-- If `τ^l` fixes `u`, then `u` conjugates its ordered product to `τ` of it. -/
theorem inv_mul_iteratedNorm_mul (l : ℕ) (u : G) (hu : τ^[l] u = u) :
    u⁻¹ * iteratedNorm τ l u * u = τ (iteratedNorm τ l u) := by
  induction l generalizing u with
  | zero => simp [iteratedNorm]
  | succ l _ =>
    have h1 : iteratedNorm τ (l + 1) u = u * ((List.range l).map fun i => τ^[i + 1] u).prod := by
      unfold iteratedNorm
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      rfl
    have h2 : τ (iteratedNorm τ (l + 1) u) =
        ((List.range l).map fun i => τ^[i + 1] u).prod * τ^[l + 1] u := by
      rw [iteratedNorm_succ, map_mul, ← Function.iterate_succ_apply' τ l u]
      unfold iteratedNorm
      rw [map_list_prod, List.map_map]
      congr 2
      apply List.map_congr_left
      intro i _
      exact (Function.iterate_succ_apply' τ i u).symm
    rw [h2, hu, h1]
    group

end IteratedNorm

end Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Shimura.KottwitzLocal

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
variable {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]

theorem changeCoefficients_eq_rTensor (f : S →ₐ[ℚ] T) (x : S ⊗[ℚ] A) :
    changeCoefficients (A := A) f x =
      f.toLinearMap.rTensor A x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem changeCoefficients_injective {f : S →ₐ[ℚ] T} (hf : Function.Injective f) :
    Function.Injective (changeCoefficients (A := A) f) := by
  intro x y hxy
  rw [changeCoefficients_eq_rTensor, changeCoefficients_eq_rTensor] at hxy
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf hxy

/-- An injective coefficient map induces an injective map of similitude points. -/
theorem pointsMap_injective {f : S →ₐ[ℚ] T} (hf : Function.Injective f) :
    Function.Injective (σ.pointsMap f) := by
  intro g g' h
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply changeCoefficients_injective hf
    exact congrArg (fun z : σ.Points T => ((z.1.1 : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)) h
  · apply Units.ext
    apply hf
    exact congrArg (fun z : σ.Points T => ((z.1.2 : Tˣ) : T)) h

/-- **Descent of similitude points.** Let `ι : S → T` be injective and let every fixed point
of `Φ` on `T` lie in the range of `ι`. Then every point over `T` fixed by `Φ` comes from a
point over `S`. -/
theorem exists_pointsMap_eq_of_fixed {ι : S →ₐ[ℚ] T} (hι : Function.Injective ι)
    (Φ : T →ₐ[ℚ] T) (hfix : ∀ t, Φ t = t → t ∈ Set.range ι) (g : σ.Points T)
    (hg : σ.pointsMap Φ g = g) : ∃ g₀ : σ.Points S, σ.pointsMap ι g₀ = g := by
  have hfixA : ∀ y : T ⊗[ℚ] A,
      changeCoefficients (A := A) Φ y = y →
        ∃ y₀, changeCoefficients (A := A) ι y₀ = y := by
    intro y hy
    rw [changeCoefficients_eq_rTensor] at hy
    obtain ⟨y₀, hy₀⟩ := rTensor_mem_range_of_fixed ι.toLinearMap Φ.toLinearMap
      (fun t ht => by
        obtain ⟨s, hs⟩ := hfix t ht
        exact ⟨s, hs⟩) y hy
    exact ⟨y₀, by rw [changeCoefficients_eq_rTensor]; exact hy₀⟩
  have hcc := changeCoefficients_injective (A := A) hι
  have h1 : changeCoefficients (A := A) Φ
      ((g.1.1 : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A) = g.1.1 :=
    congrArg (fun z : σ.Points T => ((z.1.1 : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)) hg
  have h1' : changeCoefficients (A := A) Φ
      (((g.1.1)⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A) = ((g.1.1)⁻¹ : (T ⊗[ℚ] A)ˣ) :=
    congrArg (fun z : σ.Points T => (((z.1.1)⁻¹ : (T ⊗[ℚ] A)ˣ) : T ⊗[ℚ] A)) hg
  have h2 : Φ (g.1.2 : T) = g.1.2 := congrArg (fun z : σ.Points T => ((z.1.2 : Tˣ) : T)) hg
  have h2' : Φ ((g.1.2⁻¹ : Tˣ) : T) = (g.1.2⁻¹ : Tˣ) :=
    congrArg (fun z : σ.Points T => (((z.1.2)⁻¹ : Tˣ) : T)) hg
  obtain ⟨u₀, hu₀⟩ := hfixA _ h1
  obtain ⟨v₀, hv₀⟩ := hfixA _ h1'
  obtain ⟨m₀, hm₀⟩ := hfix _ h2
  obtain ⟨n₀, hn₀⟩ := hfix _ h2'
  have huv : u₀ * v₀ = 1 := hcc (by rw [_root_.map_mul, hu₀, hv₀, Units.mul_inv, _root_.map_one])
  have hvu : v₀ * u₀ = 1 := hcc (by rw [_root_.map_mul, hu₀, hv₀, Units.inv_mul, _root_.map_one])
  have hmn : m₀ * n₀ = 1 := hι (by rw [_root_.map_mul, hm₀, hn₀, Units.mul_inv, _root_.map_one])
  have hnm : n₀ * m₀ = 1 := hι (by rw [_root_.map_mul, hm₀, hn₀, Units.inv_mul, _root_.map_one])
  let U : (S ⊗[ℚ] A)ˣ := ⟨u₀, v₀, huv, hvu⟩
  let μ : Sˣ := ⟨m₀, n₀, hmn, hnm⟩
  have hmem : (U, μ) ∈ (σ.baseChange S).similitudes := by
    rw [mem_similitudes_iff]
    apply hcc
    change changeCoefficients (A := A) ι
        (u₀ * σ.baseChange S u₀) =
      changeCoefficients (A := A) ι
        (algebraMap S (S ⊗[ℚ] A) m₀)
    rw [_root_.map_mul, changeCoefficients_involution, hu₀,
      changeCoefficients_scalar, hm₀]
    exact (mem_similitudes_iff _ _).mp g.2
  refine ⟨⟨(U, μ), hmem⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact hu₀
  · apply Units.ext
    exact hm₀

end Langlands.Shimura.AlgebraInvolution

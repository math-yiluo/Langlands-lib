import Langlands.Shimura.LevelHeckeHomLocallyFinite
import Langlands.LinearAlgebra.OperatorIntertwinerScalarExtension

/-! # Counting intertwiners into a locally finite direct sum

Let `X` and `M` carry families of operators `x i` and `m i` indexed by the same type, and let
`M` be the locally finite direct sum of modules `N t` with operators `n t i`, the inclusions
intertwining `n t i` with `m i`. If the intertwiners `X → N t` are the multiples of one
intertwiner `φ t`, and `φ t ≠ 0` exactly for `t` in a finite set `S`, then the intertwiners
`X → M` form a space of dimension `|S|`:

* `mem_operatorIntertwiners_iff_comp`: membership in `Langlands.operatorIntertwiners` as
  equalities of composites;
* `LocallyFiniteDecomposition.finrank_operatorIntertwiners_eq_card`;
* `LocallyFiniteDecomposition.congr`: transport of a decomposition along a linear equivalence;
* `directSumSingleEquiv`: a direct sum all of whose summands but one vanish is that summand.

See `LocallyFiniteIntertwinerCount.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

section Intertwiners

variable {k : Type*} [Field k] {I : Type*} {X M : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup M] [Module k M]

/-- A linear map `f : X → M` intertwines the families `x` and `m` if and only if
`f ∘ x i = m i ∘ f` for every index `i`. -/
theorem mem_operatorIntertwiners_iff_comp {x : I → Module.End k X} {m : I → Module.End k M}
    {f : X →ₗ[k] M} : f ∈ operatorIntertwiners x m ↔ ∀ i, f ∘ₗ x i = m i ∘ₗ f := by
  simp only [mem_operatorIntertwiners, LinearMap.ext_iff, LinearMap.comp_apply]

end Intertwiners

namespace LocallyFiniteDecomposition

section Congr

variable {R : Type*} [Semiring R] {Y Y' : Type*} [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid Y'] [Module R Y'] {T : Type*} {N : T → Type*} [∀ t, AddCommMonoid (N t)]
  [∀ t, Module R (N t)]

/-- The decomposition of `Y'` obtained from a decomposition of `Y` and a linear equivalence
`e : Y ≃ Y'`: the inclusions are `e ∘ i t` and the projections `p t ∘ e⁻¹`. -/
def congr (d : LocallyFiniteDecomposition R Y N) (e : Y ≃ₗ[R] Y') :
    LocallyFiniteDecomposition R Y' N where
  inclusion t := e.toLinearMap ∘ₗ d.inclusion t
  projection t := d.projection t ∘ₗ e.symm.toLinearMap
  projection_inclusion t := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
    exact LinearMap.congr_fun (d.projection_inclusion t) x
  projection_inclusion_ne s t hst := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply]
    exact LinearMap.congr_fun (d.projection_inclusion_ne s t hst) x
  exists_sum y := by
    obtain ⟨S, hS, hsum⟩ := d.exists_sum (e.symm y)
    refine ⟨S, fun t ht => hS t ht, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← map_sum, hsum, LinearEquiv.apply_symm_apply]

theorem congr_inclusion (d : LocallyFiniteDecomposition R Y N) (e : Y ≃ₗ[R] Y') (t : T) :
    (d.congr e).inclusion t = e.toLinearMap ∘ₗ d.inclusion t :=
  rfl

end Congr

section Count

variable {k : Type*} [Field k] {I : Type*} {X M : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup M] [Module k M] {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)]
  [∀ t, Module k (N t)]

/-- **Counting intertwiners into a locally finite direct sum.** Let the inclusions of a
decomposition of `M` into the `N t` intertwine operators `n t i` with `m i`. If every
intertwiner `X → N t` is a multiple of an intertwiner `φ t`, and `φ t ≠ 0` exactly for the
`t` in the finite set `S`, then the intertwiners `X → M` form a space of dimension `|S|`. -/
theorem finrank_operatorIntertwiners_eq_card (d : LocallyFiniteDecomposition k M N)
    (x : I → Module.End k X) (m : I → Module.End k M) (n : ∀ t, I → Module.End k (N t))
    (hd : ∀ t i, d.inclusion t ∘ₗ n t i = m i ∘ₗ d.inclusion t)
    (φ : ∀ t, X →ₗ[k] N t) (hφ : ∀ t, φ t ∈ operatorIntertwiners x (n t))
    (hspan : ∀ t, ∀ f ∈ operatorIntertwiners x (n t), ∃ c : k, f = c • φ t)
    (S : Finset T) (hS : ∀ t, t ∈ S ↔ φ t ≠ 0) :
    Module.finrank k (operatorIntertwiners x m) = S.card := by
  classical
  have hmem : ∀ t : S, d.inclusion t ∘ₗ φ t ∈ operatorIntertwiners x m := by
    intro t
    refine mem_operatorIntertwiners_iff_comp.mpr fun i => ?_
    rw [LinearMap.comp_assoc, mem_operatorIntertwiners_iff_comp.mp (hφ t) i,
      ← LinearMap.comp_assoc, hd t i, LinearMap.comp_assoc]
  let L : (S → k) →ₗ[k] operatorIntertwiners x m :=
    { toFun := fun c => ∑ t : S, c t • ⟨d.inclusion t ∘ₗ φ t, hmem t⟩
      map_add' := fun c c' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }
  have hL : ∀ c : S → k, ((L c : operatorIntertwiners x m) : X →ₗ[k] M) =
      ∑ t : S, c t • (d.inclusion t ∘ₗ φ t) := by
    intro c
    change ((∑ t : S, c t • (⟨d.inclusion t ∘ₗ φ t, hmem t⟩ : operatorIntertwiners x m) :
      operatorIntertwiners x m) : X →ₗ[k] M) = _
    rw [Submodule.coe_sum]
    rfl
  -- the projection of `L c` to the summand `t ∈ S` is `c t • φ t`
  have hproj : ∀ (c : S → k) (t : S),
      d.projection t ∘ₗ ((L c : operatorIntertwiners x m) : X →ₗ[k] M) = c t • φ t := by
    intro c t
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, hL, LinearMap.sum_apply, map_sum, Finset.sum_eq_single t]
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        ← LinearMap.comp_apply (d.projection t), d.projection_inclusion, LinearMap.id_apply,
        LinearMap.smul_apply]
    · intro s _ hst
      rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        ← LinearMap.comp_apply (d.projection t),
        d.projection_inclusion_ne t s (fun h => hst (Subtype.ext h).symm), LinearMap.zero_apply,
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun c hc => ?_
    funext t
    have h := hproj c t
    rw [hc, Submodule.coe_zero, LinearMap.comp_zero] at h
    have hne : φ t ≠ 0 := (hS t).1 t.2
    exact ((smul_eq_zero.mp h.symm).resolve_right hne)
  have hsurj : Function.Surjective L := by
    intro f
    have hpf : ∀ t, d.projection t ∘ₗ (f : X →ₗ[k] M) ∈ operatorIntertwiners x (n t) := by
      intro t
      refine mem_operatorIntertwiners_iff_comp.mpr fun i => ?_
      rw [LinearMap.comp_assoc, mem_operatorIntertwiners_iff_comp.mp f.2 i, ← LinearMap.comp_assoc,
        d.projection_comp_of_inclusion_comp (m i) (fun t => n t i) (fun t => (hd t i).symm) t,
        LinearMap.comp_assoc]
    choose c hc using fun t => hspan t _ (hpf t)
    refine ⟨fun t => c t, Subtype.ext (LinearMap.ext fun v => ?_)⟩
    have hzero : ∀ t ∉ S, d.projection t ((f : X →ₗ[k] M) v) = 0 := by
      intro t ht
      have h0 : φ t = 0 := by
        by_contra h
        exact ht ((hS t).2 h)
      have := LinearMap.congr_fun (hc t) v
      rw [LinearMap.comp_apply, h0, smul_zero, LinearMap.zero_apply] at this
      exact this
    rw [hL, ← d.sum_eq_of_support_subset _ S hzero, LinearMap.sum_apply, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := LinearMap.congr_fun (hc t) v
    rw [LinearMap.comp_apply] at this
    rw [LinearMap.smul_apply, LinearMap.comp_apply, this, LinearMap.smul_apply, map_smul]
  rw [← (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

end Count

end LocallyFiniteDecomposition

section DirectSum

variable {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] {β : ι → Type*}
  [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]

/-- If every summand other than `β i₀` is zero, the inclusion of `β i₀` into the direct sum is
a linear equivalence. -/
def directSumSingleEquiv (i₀ : ι) (h : ∀ i, i ≠ i₀ → Subsingleton (β i)) :
    β i₀ ≃ₗ[R] DirectSum ι β :=
  LinearEquiv.ofBijective (DirectSum.lof R ι β i₀)
    ⟨DirectSum.of_injective i₀, fun y => ⟨y i₀, by
      ext i
      by_cases hi : i = i₀
      · subst hi
        exact DirectSum.of_eq_same _ _
      · have := h i hi
        exact Subsingleton.elim _ _⟩⟩

theorem directSumSingleEquiv_apply (i₀ : ι) (h : ∀ i, i ≠ i₀ → Subsingleton (β i)) (b : β i₀) :
    directSumSingleEquiv (R := R) i₀ h b = DirectSum.lof R ι β i₀ b :=
  rfl

end DirectSum

end Langlands.Shimura.LevelHecke

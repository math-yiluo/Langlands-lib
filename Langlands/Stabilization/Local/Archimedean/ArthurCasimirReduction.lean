import Langlands.Stabilization.Local.Archimedean.ArthurCasimirWeights

/-! # Harish-Chandra's map on the Casimir element -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct Langlands.Algebra.HarishChandra Langlands.Algebra.UniversalEnveloping

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

section Symmetric

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem one_mem_symmetricTensors : (1 : TensorAlgebra ℂ M) ∈ symmetricTensors M :=
  Submodule.subset_span ⟨((0 : M), 0), pow_zero _⟩

theorem ι_mem_symmetricTensors (x : M) : TensorAlgebra.ι ℂ x ∈ symmetricTensors M :=
  Submodule.subset_span ⟨(x, 1), pow_one _⟩

theorem ι_mul_add_mem_symmetricTensors (x y : M) :
    TensorAlgebra.ι ℂ x * TensorAlgebra.ι ℂ y + TensorAlgebra.ι ℂ y * TensorAlgebra.ι ℂ x ∈
      symmetricTensors M := by
  have h : TensorAlgebra.ι ℂ x * TensorAlgebra.ι ℂ y + TensorAlgebra.ι ℂ y * TensorAlgebra.ι ℂ x =
      TensorAlgebra.ι ℂ (x + y) ^ 2 - TensorAlgebra.ι ℂ x ^ 2 - TensorAlgebra.ι ℂ y ^ 2 := by
    rw [map_add]
    noncomm_ring
  rw [h]
  exact sub_mem (sub_mem (Submodule.subset_span ⟨(x + y, 2), rfl⟩)
    (Submodule.subset_span ⟨(x, 2), rfl⟩)) (Submodule.subset_span ⟨(y, 2), rfl⟩)

end Symmetric

section Formulas

variable (σ : L →ₗ[ℂ] L)

theorem harishChandraMap_tmul (t : TensorAlgebra ℂ (rootSubmodule H))
    (s : SymmetricAlgebra ℂ H) :
    harishChandraMap H σ (t ⊗ₜ s) = twistedCommutatorAlgebra H σ t (cartanEnveloping H s) := by
  simp [harishChandraMap]

theorem symmetricHarishChandraMap_tmul (t : symmetricTensors (rootSubmodule H))
    (s : SymmetricAlgebra ℂ H) :
    symmetricHarishChandraMap H σ (t ⊗ₜ s) =
      harishChandraMap H σ ((t : TensorAlgebra ℂ (rootSubmodule H)) ⊗ₜ s) := by
  simp [symmetricHarishChandraMap]

theorem twistedCommutatorAlgebra_ι (x : rootSubmodule H) (Y : U) :
    twistedCommutatorAlgebra H σ (TensorAlgebra.ι ℂ x) Y = Y * ιU (σ x) - ιU (x : L) * Y := by
  simp [twistedCommutatorAlgebra, twistedCommutator]

theorem cartanEnveloping_one : cartanEnveloping H 1 = 1 := by
  simp [cartanEnveloping]

theorem harishChandraMap_one_tmul (s : SymmetricAlgebra ℂ H) :
    harishChandraMap H σ (1 ⊗ₜ s) = cartanEnveloping H s := by
  rw [harishChandraMap_tmul, map_one, Module.End.one_apply]

theorem harishChandraMap_ι_tmul_one (x : rootSubmodule H) :
    harishChandraMap H σ (TensorAlgebra.ι ℂ x ⊗ₜ 1) = ιU (σ x - x) := by
  rw [harishChandraMap_tmul, cartanEnveloping_one, twistedCommutatorAlgebra_ι, one_mul, mul_one,
    map_sub]

/-- `Γ_σ((x ⊗ y + y ⊗ x) ⊗ 1) = (σ-1)x (σ-1)y + (σ-1)y (σ-1)x + [σx, y] + [σy, x]`. -/
theorem harishChandraMap_sym_tmul_one (x y : rootSubmodule H) :
    harishChandraMap H σ ((TensorAlgebra.ι ℂ x * TensorAlgebra.ι ℂ y +
        TensorAlgebra.ι ℂ y * TensorAlgebra.ι ℂ x) ⊗ₜ 1) =
      ιU (σ x - x) * ιU (σ y - y) + ιU (σ y - y) * ιU (σ x - x) +
        ιU (⁅σ x, (y : L)⁆ + ⁅σ y, (x : L)⁆) := by
  rw [harishChandraMap_tmul, cartanEnveloping_one, map_add, map_mul, map_mul,
    LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, twistedCommutatorAlgebra_ι,
    twistedCommutatorAlgebra_ι, twistedCommutatorAlgebra_ι, twistedCommutatorAlgebra_ι]
  simp only [map_add, map_sub, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  noncomm_ring

/-- `2 (σ-1)x (σ-1)y = Γ_σ((x ⊗ y + y ⊗ x) ⊗ 1) + ([(σ-1)x, (σ-1)y] - [σx, y] - [σy, x])`. -/
theorem two_smul_mul_eq (x y : rootSubmodule H) :
    (2 : ℂ) • (ιU (σ x - x) * ιU (σ y - y)) =
      harishChandraMap H σ ((TensorAlgebra.ι ℂ x * TensorAlgebra.ι ℂ y +
        TensorAlgebra.ι ℂ y * TensorAlgebra.ι ℂ x) ⊗ₜ 1) +
      ιU (⁅σ x - x, σ y - y⁆ - (⁅σ x, (y : L)⁆ + ⁅σ y, (x : L)⁆)) := by
  rw [harishChandraMap_sym_tmul_one, two_smul]
  simp only [map_add, map_sub, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  noncomm_ring

end Formulas

section Cartan

/-- Elements of an abelian Lie subalgebra have commuting images in `U(𝔤)`. -/
theorem commute_ι_of_mem (hH : IsLieAbelian H) {x y : L} (hx : x ∈ H) (hy : y ∈ H) :
    Commute (ιU x) (ιU y) := by
  have h : ⁅x, y⁆ = 0 := by
    have := hH
    have h0 := trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg ((↑) : H → L) h0
  have h2 := LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ (L := L)) x y
  rw [h, map_zero, LieRing.of_associative_ring_bracket] at h2
  exact sub_eq_zero.1 h2.symm

/-- The normalized symmetrization of pairwise commuting generators is their ordered product. -/
theorem symmetricWord_eq_word_of_commute (l : List L)
    (hl : ∀ x ∈ l, ∀ y ∈ l, Commute (ιU x) (ιU y)) :
    symmetricWord ℂ L l.length l.get = word ℂ L l := by
  rw [symmetricWord_apply]
  have h : ∀ e : Equiv.Perm (Fin l.length),
      orderedWord ℂ L l.length (l.get ∘ e) = word ℂ L l := by
    intro e
    rw [orderedWord_apply, word, word]
    have hp := e.ofFn_comp_perm l.get
    rw [List.ofFn_get] at hp
    apply (hp.map _).prod_eq'
    rw [List.pairwise_map, List.pairwise_ofFn]
    intro i j _
    exact hl _ (List.get_mem _ _) _ (List.get_mem _ _)
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- On the abelian `𝔥`, `cartanEnveloping` sends a monomial to the product of its factors. -/
theorem cartanEnveloping_list_prod (hH : IsLieAbelian H) (l : List H) :
    cartanEnveloping H (l.map (SymmetricAlgebra.ι ℂ H)).prod =
      (l.map fun h : H => ιU (h : L)).prod := by
  have h1 : SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ H.toSubmodule.subtype)
      (l.map (SymmetricAlgebra.ι ℂ H)).prod =
        ((l.map ((↑) : H → L)).map (SymmetricAlgebra.ι ℂ L)).prod := by
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro h _
    exact SymmetricAlgebra.lift_ι_apply _ _
  rw [cartanEnveloping, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h1,
    symmetricAlgebraSymmetrize_prod, symmetricWord_eq_word_of_commute, word, List.map_map]
  · rfl
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    exact commute_ι_of_mem hH a.2 b.2

/-- The subalgebra of `U(𝔤)` generated by `𝔥` is the image of `cartanEnveloping`. -/
theorem exists_cartanEnveloping_eq (hH : IsLieAbelian H) {u : U}
    (hu : u ∈ Algebra.adjoin ℂ (ιU '' (H : Set L))) : ∃ s, cartanEnveloping H s = u := by
  have hlist : ∀ l : List U, (∀ y ∈ l, y ∈ ιU '' (H : Set L)) →
      ∃ l' : List H, l.prod = (l'.map fun h : H => ιU (h : L)).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons y l ih =>
      intro hl
      obtain ⟨l', hl'⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      obtain ⟨h, hh, rfl⟩ := hl y List.mem_cons_self
      exact ⟨⟨h, hh⟩ :: l', by rw [List.prod_cons, hl', List.map_cons, List.prod_cons]⟩
  have hle : Submodule.span ℂ (Submonoid.closure (ιU '' (H : Set L)) : Set U) ≤
      LinearMap.range (cartanEnveloping H) := by
    rw [Submodule.span_le]
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
    obtain ⟨l', hl'⟩ := hlist l hl
    exact ⟨_, (cartanEnveloping_list_prod hH l').trans hl'.symm⟩
  have hu' : u ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (ιU '' (H : Set L))) := hu
  rw [Algebra.adjoin_eq_span] at hu'
  exact hle hu'

end Cartan

section Reduction

universe w

/-- `e d = Γ_σ(½ (Φe ⊗ Φd + Φd ⊗ Φe) ⊗ 1) + ½ ([e, d] - [σ Φe, Φd] - [σ Φd, Φe])` when
`(σ - 1) Φ = 1` on `𝔮`. -/
theorem ι_mul_ι_eq (σ : L →ₗ[ℂ] L) (Φ : rootSubmodule H → rootSubmodule H)
    (hΦ : ∀ x, σ (Φ x : L) - Φ x = x) (e d : rootSubmodule H) :
    ιU (e : L) * ιU (d : L) =
      harishChandraMap H σ ((1 / 2 : ℂ) • (TensorAlgebra.ι ℂ (Φ e) * TensorAlgebra.ι ℂ (Φ d) +
        TensorAlgebra.ι ℂ (Φ d) * TensorAlgebra.ι ℂ (Φ e)) ⊗ₜ 1) +
      ιU ((1 / 2 : ℂ) • (⁅(e : L), (d : L)⁆ -
        (⁅σ (Φ e), ((Φ d : rootSubmodule H) : L)⁆ + ⁅σ (Φ d), ((Φ e : rootSubmodule H) : L)⁆))) := by
  have h := two_smul_mul_eq σ (Φ e) (Φ d)
  rw [hΦ, hΦ] at h
  have h2 : ιU (e : L) * ιU (d : L) = (1 / 2 : ℂ) • ((2 : ℂ) • (ιU (e : L) * ιU (d : L))) := by
    rw [smul_smul]
    norm_num
  rw [h2, h, smul_add, ← map_smul, ← map_smul]

variable [FiniteDimensional ℂ L]

/-- The indices of the root vectors of a weight basis. -/
abbrev RootIndex (W : WeightBasis H) := {i : Fin W.n // ⇑(W.w i) ≠ 0}

/-- The root vector `e_r` of a weight basis, as an element of `𝔮`. -/
def rootVec (W : WeightBasis H) (r : RootIndex W) : rootSubmodule H :=
  ⟨W.b r, weightSpace_le_rootSubmodule r.2 (W.mem r)⟩

/-- The vector `d_r` of the dual basis (of weight `-α_r`), as an element of `𝔮`. -/
def corootVec (B : LinearMap.BilinForm ℂ L) (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hB : B.Nondegenerate) (W : WeightBasis H) (r : RootIndex W) : rootSubmodule H :=
  ⟨B.dualBasis hB W.b r, weightSpace_le_rootSubmodule (neg_ne_zero.2 r.2)
    (dualBasis_mem_weightSpace B hInv hB W.b (fun i => ⇑(W.w i)) W.mem r)⟩

open Classical in
/-- `t = ∑_r ½ (Φ e_r ⊗ Φ d_r + Φ d_r ⊗ Φ e_r)`. -/
def casimirTensor (Φ : rootSubmodule H → rootSubmodule H) (B : LinearMap.BilinForm ℂ L)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hB : B.Nondegenerate) (W : WeightBasis H) :
    TensorAlgebra ℂ (rootSubmodule H) :=
  ∑ r : RootIndex W, (1 / 2 : ℂ) •
    (TensorAlgebra.ι ℂ (Φ (rootVec W r)) * TensorAlgebra.ι ℂ (Φ (corootVec B hInv hB W r)) +
      TensorAlgebra.ι ℂ (Φ (corootVec B hInv hB W r)) * TensorAlgebra.ι ℂ (Φ (rootVec W r)))

omit [FiniteDimensional ℂ L] in
theorem casimirTensor_mem (Φ : rootSubmodule H → rootSubmodule H) (B : LinearMap.BilinForm ℂ L)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hB : B.Nondegenerate) (W : WeightBasis H) :
    casimirTensor Φ B hInv hB W ∈ symmetricTensors (rootSubmodule H) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ι_mul_add_mem_symmetricTensors _ _)

open Classical in
/-- `Ω + w` is the image under `Γ_σ` of `(t + z) ⊗ 1 + 1 ⊗ s` for some `z ∈ 𝔮` and `s ∈ Sym(𝔥)`,
when `(σ - 1) Φ = 1` on `𝔮` and `w` lies in the subalgebra generated by the centre of `𝔤`. -/
theorem exists_symmetricHarishChandraMap_eq (hC : IsSplitCartan H) (W : WeightBasis H)
    (B : LinearMap.BilinForm ℂ L) (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hB : B.Nondegenerate) (σ : L →ₗ[ℂ] L) (Φ : rootSubmodule H → rootSubmodule H)
    (hΦ : ∀ x, σ (Φ x : L) - Φ x = x) {w : U}
    (hw : w ∈ Algebra.adjoin ℂ (ιU '' {x : L | ∀ y : L, ⁅y, x⁆ = 0})) :
    ∃ (z : rootSubmodule H) (s : SymmetricAlgebra ℂ H),
      symmetricHarishChandraMap H σ
        (⟨casimirTensor Φ B hInv hB W + TensorAlgebra.ι ℂ z,
            add_mem (casimirTensor_mem Φ B hInv hB W) (ι_mem_symmetricTensors z)⟩ ⊗ₜ 1 +
          ⟨1, one_mem_symmetricTensors⟩ ⊗ₜ s) =
        Langlands.Algebra.LieCasimir.casimir B hB + w := by
  classical
  have hroot : ∑ r : RootIndex W, ιU (W.b r) * ιU (B.dualBasis hB W.b r) =
      harishChandraMap H σ (casimirTensor Φ B hInv hB W ⊗ₜ 1) +
        ιU (∑ r : RootIndex W, (1 / 2 : ℂ) • (⁅W.b r, B.dualBasis hB W.b r⁆ -
          (⁅σ (Φ (rootVec W r)), ((Φ (corootVec B hInv hB W r) : rootSubmodule H) : L)⁆ +
            ⁅σ (Φ (corootVec B hInv hB W r)), ((Φ (rootVec W r) : rootSubmodule H) : L)⁆))) := by
    rw [casimirTensor, TensorProduct.sum_tmul, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact ι_mul_ι_eq σ Φ hΦ (rootVec W r) (corootVec B hInv hB W r)
  set Z := ∑ r : RootIndex W, (1 / 2 : ℂ) • (⁅W.b r, B.dualBasis hB W.b r⁆ -
          (⁅σ (Φ (rootVec W r)), ((Φ (corootVec B hInv hB W r) : rootSubmodule H) : L)⁆ +
            ⁅σ (Φ (corootVec B hInv hB W r)), ((Φ (rootVec W r) : rootSubmodule H) : L)⁆))
  have hZmem : Z ∈ H.toSubmodule ⊔ rootSubmodule H := by
    rw [(isCompl_cartan_rootSubmodule hC).sup_eq_top]
    trivial
  obtain ⟨zH, hzH, zq, hzq, hZsum⟩ := Submodule.mem_sup.1 hZmem
  have hzero : ∀ i : {i : Fin W.n // ¬⇑(W.w i) ≠ 0}, W.b i ∈ H ∧ B.dualBasis hB W.b i ∈ H := by
    intro i
    have h0 : ⇑(W.w i) = 0 := not_not.1 i.2
    have hb := W.mem i
    have hd := dualBasis_mem_weightSpace B hInv hB W.b (fun i => ⇑(W.w i)) W.mem i
    simp only [h0, neg_zero] at hd
    rw [h0] at hb
    rw [← LieSubmodule.mem_toSubmodule, hC.weightSpace_zero] at hb hd
    exact ⟨hb, hd⟩
  have hadj : (∑ i : {i : Fin W.n // ¬⇑(W.w i) ≠ 0}, ιU (W.b i) * ιU (B.dualBasis hB W.b i)) +
      ιU zH + w ∈ Algebra.adjoin ℂ (ιU '' (H : Set L)) := by
    refine add_mem (add_mem (Subalgebra.sum_mem _ fun i _ => mul_mem ?_ ?_) ?_) ?_
    · exact Algebra.subset_adjoin ⟨_, (hzero i).1, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, (hzero i).2, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, hzH, rfl⟩
    · exact Algebra.adjoin_mono (Set.image_mono fun x hx => mem_cartan_of_central hC hx) hw
  obtain ⟨s, hs⟩ := exists_cartanEnveloping_eq hC.isLieAbelian hadj
  refine ⟨Φ ⟨zq, hzq⟩, s, ?_⟩
  rw [map_add, symmetricHarishChandraMap_tmul, symmetricHarishChandraMap_tmul]
  dsimp only
  rw [add_tmul, map_add, harishChandraMap_ι_tmul_one, hΦ, harishChandraMap_one_tmul, hs,
    Langlands.Algebra.LieCasimir.casimir_eq_sum B hB W.b,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => ⇑(W.w i) ≠ 0), hroot, ← hZsum, map_add]
  abel

omit [FiniteDimensional ℂ L] in
/-- If `Γ_σ` is injective, a linear functional `f` on `U(𝔤)` with `f(1) = 0` evaluates the symbol
`∑ a_{k,l} f(Y_k) H_l` of an expansion of `Γ_σ(t ⊗ 1 + 1 ⊗ s)` to the constant `f(t)`. -/
theorem symbol_eq_of_injective (σ : L →ₗ[ℂ] L)
    (hinj : Function.Injective (symmetricHarishChandraMap H σ)) {ιY ιB : Type w}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (Bs : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (a : ιY × ιB →₀ ℂ) (f : U →ₗ[ℂ] ℂ)
    (hf1 : f 1 = 0) (t : symmetricTensors (rootSubmodule H)) (s : SymmetricAlgebra ℂ H)
    (h : IsHarishChandraExpansion H σ Y Bs
      (symmetricHarishChandraMap H σ (t ⊗ₜ 1 + ⟨1, one_mem_symmetricTensors⟩ ⊗ₜ s)) a) :
    a.sum (fun p c =>
        (c * f (rootTensorEnveloping H (Y p.1 : TensorAlgebra ℂ (rootSubmodule H)))) • Bs p.2) =
      algebraMap ℂ (SymmetricAlgebra ℂ H)
        (f (rootTensorEnveloping H (t : TensorAlgebra ℂ (rootSubmodule H)))) := by
  classical
  set F : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ]
      SymmetricAlgebra ℂ H :=
    (TensorProduct.lid ℂ _).toLinearMap ∘ₗ TensorProduct.map (f ∘ₗ (rootTensorEnveloping H).toLinearMap ∘ₗ
      (symmetricTensors (rootSubmodule H)).subtype) LinearMap.id with hF
  have hFv : ∀ (y : symmetricTensors (rootSubmodule H)) (b : SymmetricAlgebra ℂ H),
      F (y ⊗ₜ b) = f (rootTensorEnveloping H (y : TensorAlgebra ℂ (rootSubmodule H))) • b := by
    intro y b
    simp [hF]
  have hT : Finsupp.linearCombination ℂ (fun p : ιY × ιB => Y p.1 ⊗ₜ[ℂ] Bs p.2) a =
      t ⊗ₜ 1 + ⟨1, one_mem_symmetricTensors⟩ ⊗ₜ s := by
    apply hinj
    rw [Finsupp.apply_linearCombination]
    exact h
  have h2 := congrArg F hT
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, map_add, hFv, hFv] at h2
  simp only [Function.comp_apply, hFv, smul_smul] at h2
  rw [h2]
  simp [hf1, Algebra.algebraMap_eq_smul_one]

end Reduction

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir

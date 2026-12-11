import Langlands.Representation.Jacquet.IwahoriContractionTrace
import Langlands.Representation.Jacquet.StablePairingProof
import Langlands.Representation.Jacquet.WeakIwahoriBasis
import Mathlib.LinearAlgebra.Projection

/-!
# Twisted traces through an Iwahori compression

Let `K` be a compact open subgroup with an Iwahori factorization relative to
`(Nbar, M, N)` and let `g` be a contracting element, central in `M`. Let `σ` be an
automorphism preserving `K`, `N`, `M` and `Nbar`, and let `A` be an endomorphism with
`A ρ(x) = ρ(σ x) A` and `A ^ l = 1` for some `l > 0`. The trace of the compression
`e_K ρ(g)` followed by `A` on the `K`-fixed vectors equals the trace of any
endomorphism of the `K ∩ M`-fixed coinvariants that this operator induces through
the quotient map. Unlike `trace_compressedAction_mul_of_iwahoriContraction`, `A` need
not commute with the compression: `σ g` may differ from `g`.

The proof uses a linear-algebra lemma: if a surjection `π` intertwines `T` with `Z` and
a power of `T` vanishes on `ker π`, then `T` and `Z` have the same trace. Here
`ker π` is the generalized kernel of the compression, and the `l`-th power of the
twisted operator is the compression by `g` times an operator commuting with it.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Jacquet

universe uG uV

section LinearAlgebra

variable {R W U : Type*} [Field R] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- If a surjection `π` intertwines `T` with `Z` and some power of `T` vanishes on the
kernel of `π`, then `T` and `Z` have the same trace. -/
theorem trace_eq_of_surjective_of_pow_eq_zero_on_ker [FiniteDimensional R W]
    (π : W →ₗ[R] U) (hπ : Function.Surjective π) (T : Module.End R W) (Z : Module.End R U)
    (hTZ : ∀ x, π (T x) = Z (π x)) (k : ℕ) (hk : ∀ x ∈ LinearMap.ker π, (T ^ k) x = 0) :
    LinearMap.trace R W T = LinearMap.trace R U Z := by
  classical
  set P := LinearMap.ker π with hPdef
  have hTP : ∀ x ∈ P, T x ∈ P := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hTZ, hx, map_zero]
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl P
  let q : Module.End R W := S.projection P hS.symm
  have hq_mem : ∀ y, q y ∈ S := fun y => Submodule.projection_apply_mem hS.symm y
  have hq_S : ∀ y ∈ S, q y = y := fun y hy => Submodule.projection_apply_of_mem_left hS.symm hy
  have hq_P : ∀ y ∈ P, q y = 0 := fun y hy =>
    Submodule.projection_apply_of_mem_right hS.symm hy
  have hsub : ∀ y, y - q y ∈ P := fun y => Submodule.sub_projection_mem hS.symm y
  have hπq : ∀ y, π (q y) = π y := by
    intro y
    have h := hsub y
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  -- The off-diagonal part `T₂ = (1 - q) T q` has square zero.
  let T₂ : Module.End R W := (1 - q) * T * q
  let T₁ : Module.End R W := T - T₂
  have hT₂_apply : ∀ y, T₂ y = T (q y) - q (T (q y)) := fun y => rfl
  have hT₂_mem : ∀ y, T₂ y ∈ P := fun y => by
    rw [hT₂_apply]
    exact hsub _
  have hT₂_P : ∀ y ∈ P, T₂ y = 0 := fun y hy => by
    rw [hT₂_apply, hq_P y hy, map_zero, map_zero, sub_zero]
  have hnil₂ : IsNilpotent T₂ := ⟨2, LinearMap.ext fun y => by
    rw [pow_two, Module.End.mul_apply, hT₂_P _ (hT₂_mem y), LinearMap.zero_apply]⟩
  have htr₂ : LinearMap.trace R W T₂ = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil₂).eq_zero
  have hT₁_P : ∀ y ∈ P, T₁ y = T y := fun y hy => by
    change T y - T₂ y = T y
    rw [hT₂_P y hy, sub_zero]
  have hT₁_S : ∀ y ∈ S, T₁ y = q (T y) := fun y hy => by
    change T y - T₂ y = q (T y)
    rw [hT₂_apply, hq_S y hy, sub_sub_cancel]
  have hmapsP : Set.MapsTo T₁ P P := fun y hy => by
    rw [SetLike.mem_coe, hT₁_P y hy]
    exact hTP y hy
  have hmapsS : Set.MapsTo T₁ S S := fun y hy => by
    rw [SetLike.mem_coe, hT₁_S y hy]
    exact hq_mem _
  have hsplit : T = T₁ + T₂ := (sub_add_cancel T T₂).symm
  rw [hsplit, map_add, htr₂, add_zero]
  -- `T₁` preserves the decomposition `W = P ⊕ S`.
  let Nb : Bool → Submodule R W := fun b => cond b P S
  have hint : DirectSum.IsInternal Nb :=
    (DirectSum.isInternal_submodule_iff_isCompl Nb (i := true) (j := false) (by decide)
      (by ext b; cases b <;> simp)).mpr hS
  have hYb : ∀ b, Set.MapsTo T₁ (Nb b) (Nb b) := by
    intro b
    cases b
    · exact hmapsS
    · exact hmapsP
  rw [LinearMap.trace_eq_sum_trace_restrict hint hYb, Fintype.sum_bool]
  -- On `P`, the operator `T₁` agrees with `T`, whose `k`-th power vanishes there.
  have hpowP : ∀ (j : ℕ) (x : Nb true),
      (((T₁.restrict (hYb true)) ^ j) x : W) = (T ^ j) (x : W) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih x]
      exact hT₁_P _ (((T₁.restrict (hYb true)) ^ j) x).property
  have hnilP : IsNilpotent (T₁.restrict (hYb true)) := ⟨k, LinearMap.ext fun x => Subtype.ext (by
    rw [hpowP k x, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact hk (x : W) x.property)⟩
  rw [(LinearMap.isNilpotent_trace_of_isNilpotent hnilP).eq_zero, zero_add]
  -- On `S`, the quotient map conjugates `T₁` to `Z`.
  let f : Nb false →ₗ[R] U := π ∘ₗ (Nb false).subtype
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hxP : (x : W) ∈ P := hx
      rw [Submodule.mem_bot]
      exact Subtype.ext ((Submodule.disjoint_def.mp hS.disjoint) _ hxP x.property)
    · intro u
      obtain ⟨w, rfl⟩ := hπ u
      exact ⟨⟨q w, hq_mem w⟩, hπq w⟩
  let e := LinearEquiv.ofBijective f hf
  have hconj : e.conj (T₁.restrict (hYb false)) = Z := by
    apply LinearMap.ext
    intro u
    obtain ⟨s, rfl⟩ := e.surjective u
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change π (T₁ (s : W)) = Z (π (s : W))
    rw [hT₁_S _ s.property, hπq, hTZ]
  rw [← hconj, LinearMap.trace_conj']

end LinearAlgebra

section Automorphism

variable {G : Type uG} [Group G]

/-- A subgroup preserved by an automorphism in both directions is preserved by its
powers. -/
theorem mulAut_pow_mem_iff {σ : MulAut G} {H : Subgroup G} (hσ : ∀ x, σ x ∈ H ↔ x ∈ H)
    (k : ℕ) (x : G) : (σ ^ k) x ∈ H ↔ x ∈ H := by
  induction k generalizing x with
  | zero => rw [pow_zero, MulAut.one_apply]
  | succ k ih => rw [pow_succ, MulAut.mul_apply, ih, hσ]

private theorem mulAut_symm_mem {τ : MulAut G} {H : Subgroup G} (hτ : ∀ x, τ x ∈ H ↔ x ∈ H)
    {x : G} (hx : x ∈ H) : τ.symm x ∈ H :=
  (hτ _).mp (by rwa [MulEquiv.apply_symm_apply])

variable [TopologicalSpace G] {K : OpenSubgroup G} {N M Nbar : Subgroup G} {g : G}

/-- An automorphism preserving `K`, `N`, `M` and `Nbar` carries weakly contracting
elements to weakly contracting elements. -/
theorem IsWeakIwahoriContraction.map_mulAut (h : IsWeakIwahoriContraction K N M Nbar g)
    (τ : MulAut G) (hK : ∀ x, τ x ∈ K.toSubgroup ↔ x ∈ K.toSubgroup)
    (hN : ∀ x, τ x ∈ N ↔ x ∈ N) (hM : ∀ x, τ x ∈ M ↔ x ∈ M)
    (hNbar : ∀ x, τ x ∈ Nbar ↔ x ∈ Nbar) :
    IsWeakIwahoriContraction K N M Nbar (τ g) := by
  have hKH : ∀ {H : Subgroup G}, (∀ x, τ x ∈ H ↔ x ∈ H) →
      ∀ x, τ x ∈ K.toSubgroup ⊓ H ↔ x ∈ K.toSubgroup ⊓ H := fun hH x => by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, hK, hH]
  refine ⟨(hM g).mpr h.mem_levi, ?_, ?_, ?_⟩
  · intro u hu
    have hu' := mulAut_symm_mem (hKH hN) hu
    have e : τ g * u * (τ g)⁻¹ = τ (g * τ.symm u * g⁻¹) := by
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [e, hKH hN]
    exact h.upper _ hu'
  · intro m hm
    have hm' := mulAut_symm_mem (hKH hM) hm
    have e : (τ g)⁻¹ * m * τ g = τ (g⁻¹ * τ.symm m * g) := by
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [e, hKH hM]
    exact h.levi _ hm'
  · intro l hl
    have hl' := mulAut_symm_mem (hKH hNbar) hl
    have e : (τ g)⁻¹ * l * τ g = τ (g⁻¹ * τ.symm l * g) := by
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [e, hKH hNbar]
    exact h.lower _ hl'

end Automorphism

section Twisted

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
  {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) {N M Nbar : Subgroup G} {g : G}

omit [IsTopologicalGroup G] in
/-- A `σ`-intertwiner preserves the `K`-fixed vectors when `σ` preserves `K`. -/
theorem twist_mem_fixedVectors (σ : MulAut G)
    (hσK : ∀ x, σ x ∈ K.toSubgroup ↔ x ∈ K.toSubgroup) (A : Module.End ℂ V)
    (hA : ∀ x v, A (ρ x v) = ρ (σ x) (A v)) {w : V} (hw : w ∈ fixedVectors ρ K.toSubgroup) :
    A w ∈ fixedVectors ρ K.toSubgroup := by
  intro k
  have hk : σ.symm (k : G) ∈ K.toSubgroup := (hσK _).mp (by
    rw [MulEquiv.apply_symm_apply]
    exact k.property)
  have h := hA (σ.symm (k : G)) w
  rw [MulEquiv.apply_symm_apply, show ρ (σ.symm (k : G)) w = w from hw ⟨_, hk⟩] at h
  exact h.symm

/-- A `σ`-intertwiner commutes with averaging over `K` when `σ` preserves `K`. -/
theorem averageMap_twist (σ : MulAut G) (hσK : ∀ x, σ x ∈ K.toSubgroup ↔ x ∈ K.toSubgroup)
    (A : Module.End ℂ V) (hA : ∀ x v, A (ρ x v) = ρ (σ x) (A v)) (v : V) :
    Compact.averageMap ρ hρ K hK (A v) = A (Compact.averageMap ρ hρ K hK v) := by
  have hmem := twist_mem_fixedVectors ρ σ hσK A hA
    (Compact.averageMap_mem_fixedVectors ρ hρ K hK v)
  rw [← Compact.averageMap_id ρ hρ K hK _ hmem]
  symm
  apply map_averageMap_of_forall_eq ρ hρ K hK ((Compact.averageMap ρ hρ K hK).comp A)
  intro k
  change Compact.averageMap ρ hρ K hK (A (ρ k.val v)) = _
  rw [hA]
  exact averageMap_apply_of_mem ρ hρ K hK ((hσK k.val).mpr k.property) _

/-- **Twisted trace through an Iwahori compression.** For a contracting element `g`
central in `M`, an automorphism `σ` preserving `K`, `N`, `M`, `Nbar`, and an
endomorphism `A` with `A ρ(x) = ρ(σ x) A` and `A ^ l = 1` (`l > 0`), the trace of the
compression by `g` followed by `A` on the `K`-fixed vectors equals the trace of any
endomorphism `Z` of the `K ∩ M`-fixed coinvariants that it induces through the
quotient map. -/
theorem trace_compressedAction_mul_twist_of_iwahoriContraction
    (h : IsIwahoriContraction K N M Nbar g) (hMN : M ≤ Subgroup.normalizer N)
    (hcent : ∀ m ∈ M, m * g = g * m)
    (hfin : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup))
    (σ : MulAut G) (hσK : ∀ x, σ x ∈ K.toSubgroup ↔ x ∈ K.toSubgroup)
    (hσN : ∀ x, σ x ∈ N ↔ x ∈ N) (hσM : ∀ x, σ x ∈ M ↔ x ∈ M)
    (hσNbar : ∀ x, σ x ∈ Nbar ↔ x ∈ Nbar)
    (A : Module.End ℂ V) (hA : ∀ x v, A (ρ x v) = ρ (σ x) (A v))
    (l : ℕ) (hl : 0 < l) (hAl : A ^ l = 1)
    (hAK : ∀ w ∈ fixedVectors ρ K.toSubgroup, A w ∈ fixedVectors ρ K.toSubgroup)
    (Z : Module.End ℂ (fixedVectors (action ρ N M hMN) (K.toSubgroup.comap M.subtype)))
    (hZ : ∀ x, fixedJacquetMap ρ N M hMN K.toSubgroup
        (compressedAction ρ hρ K hK g (A.restrict hAK x)) =
      Z (fixedJacquetMap ρ N M hMN K.toSubgroup x)) :
    LinearMap.trace ℂ _ (compressedAction ρ hρ K hK g * A.restrict hAK) =
      LinearMap.trace ℂ _ Z := by
  classical
  -- The twist intertwines compressions: `A e_K ρ(x) = e_K ρ(σ x) A`.
  have hAC : ∀ x, A.restrict hAK * compressedAction ρ hρ K hK x =
      compressedAction ρ hρ K hK (σ x) * A.restrict hAK := by
    intro x
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change A (Compact.averageMap ρ hρ K hK (ρ x w)) =
      Compact.averageMap ρ hρ K hK (ρ (σ x) (A w))
    rw [← averageMap_twist ρ hρ hK σ hσK A hA, hA]
  have hAkC : ∀ (k : ℕ) (x : G), A.restrict hAK ^ k * compressedAction ρ hρ K hK x =
      compressedAction ρ hρ K hK ((σ ^ k) x) * A.restrict hAK ^ k := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, MulAut.one_apply, one_mul, mul_one]
    | succ k ih =>
      intro x
      calc A.restrict hAK ^ (k + 1) * compressedAction ρ hρ K hK x
          = A.restrict hAK ^ k * (A.restrict hAK * compressedAction ρ hρ K hK x) := by
            rw [pow_succ, mul_assoc]
        _ = A.restrict hAK ^ k * compressedAction ρ hρ K hK (σ x) * A.restrict hAK := by
            rw [hAC, mul_assoc]
        _ = compressedAction ρ hρ K hK ((σ ^ k) (σ x)) * A.restrict hAK ^ k *
              A.restrict hAK := by rw [ih]
        _ = compressedAction ρ hρ K hK ((σ ^ (k + 1)) x) * A.restrict hAK ^ (k + 1) := by
            rw [pow_succ σ, MulAut.mul_apply, pow_succ (A.restrict hAK), mul_assoc]
  -- Every `σ ^ i g` is weakly contracting, so its compression commutes with that of `g`.
  have hw : ∀ i : ℕ, IsWeakIwahoriContraction K N M Nbar ((σ ^ i) g) := fun i =>
    h.isWeakIwahoriContraction.map_mulAut (σ ^ i) (mulAut_pow_mem_iff hσK i)
      (mulAut_pow_mem_iff hσN i) (mulAut_pow_mem_iff hσM i) (mulAut_pow_mem_iff hσNbar i)
  have hcomm : ∀ i : ℕ, Commute (compressedAction ρ hρ K hK g)
      (compressedAction ρ hρ K hK ((σ ^ i) g)) := by
    intro i
    have hgi : g * (σ ^ i) g = (σ ^ i) g * g := (hcent _ (hw i).mem_levi).symm
    change compressedAction ρ hρ K hK g * compressedAction ρ hρ K hK ((σ ^ i) g) =
      compressedAction ρ hρ K hK ((σ ^ i) g) * compressedAction ρ hρ K hK g
    rw [← compressedAction_mul_of_factor ρ hρ K hK N M Nbar h.factor g ((σ ^ i) g)
        (fun u hu => (h.upper u hu).1) (fun l hl => ((hw i).lower l hl).1)
        (fun m hm => ((hw i).levi m hm).1),
      ← compressedAction_mul_of_factor ρ hρ K hK N M Nbar h.factor ((σ ^ i) g) g
        (fun u hu => ((hw i).upper u hu).1) (fun l hl => (h.lower l hl).1)
        (fun m hm => (h.levi m hm).1), hgi]
  -- Powers of the twisted operator: `(C A)^(k+1) = C Q A^(k+1)` with `Q` commuting with `C`.
  have hpowT : ∀ k : ℕ, ∃ Q : Module.End ℂ (fixedVectors ρ K.toSubgroup),
      Commute (compressedAction ρ hρ K hK g) Q ∧
      (compressedAction ρ hρ K hK g * A.restrict hAK) ^ (k + 1) =
        compressedAction ρ hρ K hK g * Q * A.restrict hAK ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨1, Commute.one_right _, by rw [zero_add, pow_one, pow_one, mul_one]⟩
    | succ k ih =>
      obtain ⟨Q, hQ, hk⟩ := ih
      refine ⟨Q * compressedAction ρ hρ K hK ((σ ^ (k + 1)) g), hQ.mul_right (hcomm (k + 1)),
        ?_⟩
      calc (compressedAction ρ hρ K hK g * A.restrict hAK) ^ (k + 1 + 1)
          = compressedAction ρ hρ K hK g * Q * A.restrict hAK ^ (k + 1) *
              (compressedAction ρ hρ K hK g * A.restrict hAK) := by rw [pow_succ _ (k + 1), hk]
        _ = compressedAction ρ hρ K hK g * Q *
              (A.restrict hAK ^ (k + 1) * compressedAction ρ hρ K hK g) * A.restrict hAK := by
            simp only [mul_assoc]
        _ = compressedAction ρ hρ K hK g * Q *
              (compressedAction ρ hρ K hK ((σ ^ (k + 1)) g) * A.restrict hAK ^ (k + 1)) *
              A.restrict hAK := by rw [hAkC]
        _ = compressedAction ρ hρ K hK g * (Q * compressedAction ρ hρ K hK ((σ ^ (k + 1)) g)) *
              A.restrict hAK ^ (k + 1 + 1) := by
            rw [pow_succ (A.restrict hAK) (k + 1)]
            simp only [mul_assoc]
  -- The restricted twist has order dividing `l`.
  have hApow : ∀ (k : ℕ) (x : fixedVectors ρ K.toSubgroup),
      ((A.restrict hAK ^ k) x : V) = (A ^ k) (x : V) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih x]
      rfl
  have hA'l : A.restrict hAK ^ l = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hApow, hAl]
    rfl
  -- The generalized kernel of the compression is the kernel of the quotient map.
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (compressedAction ρ hρ K hK g).eventually_iSup_ker_pow_eq
  have hP : powerKernelSup ρ hρ K hK g = LinearMap.ker (compressedAction ρ hρ K hK g ^ n) :=
    hn n le_rfl
  have hker := powerKernelSup_eq_ker_of_iwahoriContraction ρ hρ hK h hMN
  refine trace_eq_of_surjective_of_pow_eq_zero_on_ker (fixedJacquetMap ρ N M hMN K.toSubgroup)
    (fixedJacquetMap_surjective_of_iwahoriContraction ρ hρ hK h hMN hfin) _ Z hZ (l * n) ?_
  intro x hx
  rw [← hker, hP, LinearMap.mem_ker] at hx
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨Q, hQ, hTl⟩ := hpowT l'
  rw [hA'l, mul_one] at hTl
  rw [pow_mul, hTl, hQ.mul_pow, (hQ.pow_pow n n).eq, Module.End.mul_apply, hx, map_zero]

end Twisted

end Langlands.Jacquet

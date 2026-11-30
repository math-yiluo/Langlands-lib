import Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence

/-! # Independence of the Lagrangian subgroup

Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): the Lagrangian induction does not depend on the
Lagrangian subgroup. Let `(H, N)` be a special pair with kernel `A` in a group `G`, let `L` and
`L'` be Lagrangian subgroups of `N`, let `θ`, `θ'` be characters of `L`, `L'` that agree on
`L ∩ L'`, and let `τ` be a representation of `H` that is locally-`θ` on `L ∩ H` and
locally-`θ'` on `L' ∩ H`. The operator `T_{L,L'} f (g) = ∑_{γ ∈ (L ∩ L') \ L'} τ[θ'](γ)⁻¹ f(γ g)`
intertwines `Ind_{LH}^G τ[θ]` with `Ind_{L'H}^G τ[θ']`. If moreover `A ≤ L` is central and
finite and `θ` is injective on `A`, then `T_{L',L} ∘ T_{L,L'}` is multiplication by
`[L : L ∩ L']`, and the two induced representations are isomorphic. Combined with the
independence of the character, the same holds when `θ` and `θ'` only agree on `Z(N)`, for `A`
also cyclic. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open Subgroup Representation

universe uG uV

section FiniteOrder

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- An endomorphism `X` with `X ^ n = 1` for some `n ≠ 0` acts on a generalized `a`-eigenvector
by `a`: `X` is semisimple, its minimal polynomial dividing the separable `t ^ n - 1`. -/
theorem apply_eq_smul_of_pow_eq_one {X : Module.End ℂ V} {n : ℕ} (hn : n ≠ 0) (hX : X ^ n = 1)
    {a : ℂ} {m : ℕ} {v : V} (hv : ((X - algebraMap ℂ (Module.End ℂ V) a) ^ m) v = 0) :
    X v = a • v := by
  have hs : X.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ n - 1)
      (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn)).squarefree ?_
    simp [hX]
  have hmem : v ∈ X.maxGenEigenspace a :=
    (Module.End.mem_maxGenEigenspace X a v).mpr
      ⟨m, by rwa [Algebra.algebraMap_eq_smul_one] at hv⟩
  rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hmem
  exact Module.End.mem_eigenspace_iff.mp hmem

end FiniteOrder

section Transfer

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L L' : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N))
  (hL'N : L' ≤ N) (hLag' : IsLagrangian (L'.subgroupOf N))
  (θ : L →* ℂˣ) (θ' : L' →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V)
  (hτ : LocallyCharacterCompatible L H θ τ) (hτ' : LocallyCharacterCompatible L' H θ' τ)

include hLN hL'N in
/-- The extended actions of a Lagrangian subgroup `L` and of another Lagrangian subgroup `L'`
on the space of `τ` commute: they are built from `τ` on `p ^ [G : H]` and `q ^ [G : H]`, which
lie in `H ∩ N ≤ Z(N)`. -/
theorem commute_lagrangianExtension (p : L) (q : L') :
    Commute (lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left p))
      (lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left q)) := by
  unfold lagrangianExtension
  rw [locallyCharacterExtension_inclusion_left, locallyCharacterExtension_inclusion_left]
  refine (Commute.smul_right ?_ _).smul_left _
  refine commute_unipotentRoot _ _ (commute_unipotentRoot _ _ ?_).symm
  unfold rootBase normalizedAction
  refine (Commute.smul_right ?_ _).smul_left _
  refine Commute.map (Subtype.ext ?_) τ
  exact h.inf_le_centralizer_right ⟨h.pow_index_mem (p : G), hLN (p ^ H.index).2⟩ _
    (hL'N (q ^ H.index).2)

include hLN hL'N in
/-- On `L ∩ L'`, the extended actions for characters `θ` of `L` and `θ'` of `L'` agreeing
there coincide. -/
theorem lagrangianExtension_inclusion_left_eq
    (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩)
    {x : G} (hx : x ∈ L) (hx' : x ∈ L') :
    lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left ⟨x, hx'⟩) =
      lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left ⟨x, hx⟩) := by
  unfold lagrangianExtension
  rw [locallyCharacterExtension_inclusion_left, locallyCharacterExtension_inclusion_left,
    hθθ' x hx hx']
  congr 1
  refine unipotentRoot_congr _ _ ?_
  unfold rootBase normalizedAction
  have e : θ' (⟨x, hx'⟩ ^ H.index) = θ (⟨x, hx⟩ ^ H.index) := by
    rw [map_pow, map_pow, hθθ' x hx hx']
  rw [e]
  rfl

include hτ in
/-- For `A ≤ L` finite, a representation of `H` that is locally-`θ` on `L ∩ H` acts on `A` by
`θ`: the operators `τ(a)`, `a ∈ A`, have finite order, hence are semisimple. -/
theorem apply_eq_smul_of_mem_kernel (hAL : A ≤ L) [Finite A] (a : A) (v : V) :
    τ ⟨a, h.le_left a.2⟩ v = (θ (Subgroup.inclusion hAL a) : ℂ) • v := by
  obtain ⟨m, hm⟩ := hτ v
  refine apply_eq_smul_of_pow_eq_one (Nat.card_pos (α := A)).ne' ?_
    (hm (Subgroup.inclusion hAL a) (h.le_left a.2))
  have ha : (⟨a, h.le_left a.2⟩ : H) ^ Nat.card A = 1 := by
    have e : ((a ^ Nat.card A : A) : G) = ((1 : A) : G) :=
      congrArg Subtype.val (pow_card_eq_one' (G := A) (x := a))
    exact Subtype.ext e
  rw [← map_pow, ha, map_one]

/-- For `A ≤ L` finite, the Lagrangian extension acts on `A` by `θ`. -/
theorem lagrangianExtension_inclusion_kernel (hAL : A ≤ L) [Finite A] (a : A) (v : V) :
    lagrangianExtension h hLN hLag θ τ hτ
        (Subgroup.inclusion le_sup_left (Subgroup.inclusion hAL a)) v =
      (θ (Subgroup.inclusion hAL a) : ℂ) • v := by
  have e : (Subgroup.inclusion le_sup_left (Subgroup.inclusion hAL a) : (L ⊔ H : Subgroup G)) =
      Subgroup.inclusion le_sup_right (⟨(a : G), h.le_left a.2⟩ : H) := rfl
  rw [e, lagrangianExtension_inclusion_right]
  exact apply_eq_smul_of_mem_kernel h θ τ hτ hAL a v

/-- The summand `f ↦ (g ↦ τ[θ'](γ⁻¹) f(γ g))` of the operator `T_{L,L'}`, for `γ ∈ L'`. -/
def transferTerm (γ : L') :
    coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ) →ₗ[ℂ] (G → V) :=
  LinearMap.pi fun g : G =>
    lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left γ⁻¹) ∘ₗ
      (LinearMap.proj ((γ : G) * g) : (G → V) →ₗ[ℂ] V) ∘ₗ
        (coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)).subtype

theorem transferTerm_apply (γ : L')
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (g : G) :
    transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' γ f g =
      lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left γ⁻¹)
        (f.1 ((γ : G) * g)) :=
  rfl

variable (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩)

include hθθ' in
/-- The summand for `γ δ` with `δ ∈ L ∩ L'` is the summand for `γ`. -/
theorem transferTerm_mul_of_mem (γ δ : L') (hδ : (δ : G) ∈ L) :
    transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' (γ * δ) =
      transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' γ := by
  refine LinearMap.ext fun f => funext fun g => ?_
  have hc : γ * δ = δ * γ :=
    (commute_of_le_centralizer_self L' (le_centralizer_self_of_isLagrangian hL'N hLag') γ δ).eq
  have hf : f.1 (((γ * δ : L') : G) * g) =
      lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left ⟨δ, hδ⟩)
        (f.1 ((γ : G) * g)) := by
    rw [hc, Subgroup.coe_mul, mul_assoc]
    exact f.2 (Subgroup.inclusion le_sup_left ⟨δ, hδ⟩) ((γ : G) * g)
  rw [transferTerm_apply, transferTerm_apply, hf,
    ← lagrangianExtension_inclusion_left_eq h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' hδ δ.2,
    ← Module.End.mul_apply, ← map_mul, ← map_mul, hc, mul_inv_rev, inv_mul_cancel_right]

include hθθ' in
/-- The summand depends only on the coset `γ (L ∩ L')`. -/
theorem transferTerm_eq_of_mk_eq {γ₁ γ₂ : L'}
    (he : (γ₁ : L' ⧸ L.subgroupOf L') = (γ₂ : L' ⧸ L.subgroupOf L')) :
    transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' γ₂ =
      transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' γ₁ := by
  have hδ : ((γ₁⁻¹ * γ₂ : L') : G) ∈ L := mem_subgroupOf.mp (QuotientGroup.eq.mp he)
  have := transferTerm_mul_of_mem h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' γ₁ (γ₁⁻¹ * γ₂) hδ
  rwa [mul_inv_cancel_left] at this

/-- The function `f ↦ (g ↦ ∑_{γ ∈ L' / (L ∩ L')} τ[θ'](γ⁻¹) f(γ g))`, summed over chosen
representatives of the cosets. -/
def transferFun [Fintype (L' ⧸ L.subgroupOf L')] :
    coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ) →ₗ[ℂ] (G → V) :=
  ∑ q : L' ⧸ L.subgroupOf L', transferTerm h hLN hLag hL'N hLag' θ θ' τ hτ hτ' q.out

theorem transferFun_apply [Fintype (L' ⧸ L.subgroupOf L')]
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (g : G) :
    transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f g =
      ∑ q : L' ⧸ L.subgroupOf L',
        lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left q.out⁻¹)
          (f.1 ((q.out : G) * g)) := by
  simp only [transferFun, LinearMap.sum_apply, Finset.sum_apply, transferTerm_apply]

include hθθ' in
/-- `T_{L,L'} f (l g) = τ[θ'](l) (T_{L,L'} f (g))` for `l ∈ L'`. -/
theorem transferFun_mul_left [Fintype (L' ⧸ L.subgroupOf L')]
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (l : L') (g : G) :
    transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f ((l : G) * g) =
      lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left l)
        (transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f g) := by
  rw [transferFun_apply, transferFun_apply, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm l) _ _ fun q => ?_
  have he : ((l * q.out : L') : L' ⧸ L.subgroupOf L') =
      (((MulAction.toPerm l q : L' ⧸ L.subgroupOf L').out : L') : L' ⧸ L.subgroupOf L') := by
    rw [QuotientGroup.out_eq', MulAction.toPerm_apply]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  have ht := congrArg (fun T => T f g)
    (transferTerm_eq_of_mk_eq h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' he)
  simp only [transferTerm_apply] at ht
  have hc : l * q.out = q.out * l :=
    (commute_of_le_centralizer_self L' (le_centralizer_self_of_isLagrangian hL'N hLag') l
      q.out).eq
  rw [ht, ← Module.End.mul_apply, ← map_mul, ← map_mul, hc, mul_inv_rev, mul_inv_cancel_left,
    Subgroup.coe_mul, mul_assoc]

/-- `T_{L,L'} f (η g) = τ(η) (T_{L,L'} f (g))` for `η ∈ H`. -/
theorem transferFun_mul_left_right [Fintype (L' ⧸ L.subgroupOf L')]
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (η : H) (g : G) :
    transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f ((η : G) * g) =
      τ η (transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f g) := by
  rw [transferFun_apply, transferFun_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc : (q.out : G) * ((η : G) * g) = (η : G) * ((q.out : G) * g) := by
    rw [← mul_assoc, ← mul_assoc, (h.le_centralizer (hL'N q.out.2) η η.2).symm]
  have hf := f.2 (Subgroup.inclusion le_sup_right η) ((q.out : G) * g)
  rw [hc]
  refine (congrArg _ hf).trans ?_
  rw [lagrangianExtension_inclusion_right,
    ← lagrangianExtension_inclusion_right h hL'N hLag' θ' τ hτ' η,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  exact Subtype.ext (h.le_centralizer (hL'N (q.out⁻¹).2) η η.2).symm

include hθθ' in
/-- `T_{L,L'} f` lies in `Ind_{L'H}^G τ[θ']`. -/
theorem transferFun_mem [Fintype (L' ⧸ L.subgroupOf L')]
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) :
    transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f ∈
      coindV (L' ⊔ H).subtype (lagrangianExtension h hL'N hLag' θ' τ hτ') := by
  rw [Representation.mem_coindV]
  intro x g
  obtain ⟨⟨l, η⟩, rfl⟩ :=
    commutingProductHom_surjective L' H (h.le_centralizer_of_le hL'N) x
  rw [commutingProductHom_eq_mul, map_mul (lagrangianExtension h hL'N hLag' θ' τ hτ'),
    Module.End.mul_apply, lagrangianExtension_inclusion_right,
    ← transferFun_mul_left_right, ← transferFun_mul_left h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ']
  simp only [map_mul, Subgroup.coe_subtype, Subgroup.coe_inclusion, mul_assoc]

/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): for `θ`, `θ'` agreeing on `L ∩ L'`, the
operator `T_{L,L'} : Ind_{LH}^G τ[θ] → Ind_{L'H}^G τ[θ']`,
`T_{L,L'} f (g) = ∑_{γ ∈ (L ∩ L') \ L'} τ[θ'](γ)⁻¹ f(γ g)`, summed over chosen representatives `γ`
of the cosets of `L ∩ L'` in the commutative group `L'`. -/
def transferMap [Fintype (L' ⧸ L.subgroupOf L')] :
    coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ) →ₗ[ℂ]
      coindV (L' ⊔ H).subtype (lagrangianExtension h hL'N hLag' θ' τ hτ') :=
  LinearMap.codRestrict _ (transferFun h hLN hLag hL'N hLag' θ θ' τ hτ hτ')
    (transferFun_mem h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ')

theorem transferMap_apply [Fintype (L' ⧸ L.subgroupOf L')]
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (g : G) :
    (transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' f).1 g =
      ∑ q : L' ⧸ L.subgroupOf L',
        lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left q.out⁻¹)
          (f.1 ((q.out : G) * g)) :=
  transferFun_apply h hLN hLag hL'N hLag' θ θ' τ hτ hτ' f g

/-- `T_{L,L'}` intertwines the actions of `G`. -/
theorem transferMap_comp_coind [Fintype (L' ⧸ L.subgroupOf L')] (x : G) :
    transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' ∘ₗ
        lagrangianInduction h hLN hLag θ τ hτ x =
      lagrangianInduction h hL'N hLag' θ' τ hτ' x ∘ₗ
        transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
  change (transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ'
      (lagrangianInduction h hLN hLag θ τ hτ x f)).1 g =
    (transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' f).1 (g * x)
  rw [transferMap_apply, transferMap_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc]
  rfl

variable (hAc : A ≤ center G)

/-- The term of `T_{L',L} ∘ T_{L,L'}` for `a ∈ L'` and `b ∈ L`, for `A ≤ L` central and finite:
`τ[θ](b)⁻¹ τ[θ'](a)⁻¹ f(a b g) = θ(⁅a, b⁆) τ[θ'](a)⁻¹ f(a g)`. -/
theorem transferTerm_comp_apply [Finite A] (hAL : A ≤ L) (a : L') (b : L)
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) (g : G) :
    lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left b⁻¹)
        (lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left a⁻¹)
          (f.1 ((a : G) * ((b : G) * g)))) =
      (θ (Subgroup.inclusion hAL
        (mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a b)) : ℂ) •
        lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left a⁻¹)
          (f.1 ((a : G) * g)) := by
  set c : A := mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a b with hc
  have hg : (a : G) * ((b : G) * g) =
      ((Subgroup.inclusion hAL c * b : L) : G) * ((a : G) * g) := by
    change _ = ⁅(a : G), (b : G)⁆ * b * (a * g)
    simp only [commutatorElement_def]
    group
  have hf : f.1 (((Subgroup.inclusion hAL c * b : L) : G) * ((a : G) * g)) =
      lagrangianExtension h hLN hLag θ τ hτ
        (Subgroup.inclusion le_sup_left (Subgroup.inclusion hAL c * b)) (f.1 ((a : G) * g)) :=
    f.2 (Subgroup.inclusion le_sup_left (Subgroup.inclusion hAL c * b)) ((a : G) * g)
  have key : ∀ w : V, lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left b⁻¹)
      (lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left a⁻¹)
        (lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_left b) w)) =
      lagrangianExtension h hL'N hLag' θ' τ hτ' (Subgroup.inclusion le_sup_left a⁻¹) w := by
    intro w
    have hcomm := congrArg (fun T => T w)
      (commute_lagrangianExtension h hLN hLag hL'N hLag' θ θ' τ hτ hτ' b a⁻¹).eq
    simp only [Module.End.mul_apply] at hcomm
    rw [← hcomm, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      Module.End.one_apply]
  rw [hg, hf, map_mul (Subgroup.inclusion (le_sup_left : L ≤ L ⊔ H)),
    map_mul (lagrangianExtension h hLN hLag θ τ hτ), Module.End.mul_apply,
    lagrangianExtension_inclusion_kernel h hLN hLag θ τ hτ hAL c, map_smul, map_smul, key]

include hLag hL'N hLag' in
/-- For `A ≤ L` central, `θ` injective on `A` and `a ∈ L'` outside `L`,
`∑_{p ∈ L / (L ∩ L')} θ(⁅a, p⁆) = 0`, summed over chosen representatives `p`: `p ↦ θ(⁅a, p⁆)` is
a character of `L / (L ∩ L')`, nontrivial since `a` does not centralize `L` (`Z_N(L) = L`). -/
theorem sum_mixedCommutatorLeft_eq_zero [Fintype (L ⧸ L'.subgroupOf L)] (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL))) (a : L') (ha : (a : G) ∉ L) :
    ∑ p : L ⧸ L'.subgroupOf L,
      (θ (Subgroup.inclusion hAL
        (mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a p.out)) : ℂ) = 0 := by
  have hn : (L'.subgroupOf L).Normal := ⟨fun n _ g => by
    have hgn : g * n = n * g :=
      Subtype.ext (le_centralizer_self_of_isLagrangian hLN hLag g.2 n n.2).symm
    rwa [hgn, mul_inv_cancel_right]⟩
  let χ : L →* ℂˣ := (θ.comp (Subgroup.inclusion hAL)).comp
    (mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a)
  have hker : L'.subgroupOf L ≤ χ.ker := fun b hb => by
    have h1 : mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a b = 1 := Subtype.ext (by
      rw [coe_mixedCommutatorLeft, OneMemClass.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact le_centralizer_self_of_isLagrangian hL'N hLag' (mem_subgroupOf.mp hb) a a.2)
    rw [MonoidHom.mem_ker]
    change θ (Subgroup.inclusion hAL
      (mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a b)) = 1
    rw [h1, map_one, map_one]
  let f : L ⧸ L'.subgroupOf L →* ℂ := (Units.coeHom ℂ).comp (QuotientGroup.lift _ χ hker)
  have hf : f ≠ 1 := by
    intro hf1
    have hnc : (a : G) ∉ centralizer (L : Set G) := fun hc =>
      ha ((inf_centralizer_eq_of_isLagrangian hLN hLag).le ⟨hL'N a.2, hc⟩)
    rw [Subgroup.mem_centralizer_iff] at hnc
    simp only [not_forall] at hnc
    obtain ⟨b, hb, hba⟩ := hnc
    have h1 : χ ⟨b, hb⟩ = 1 :=
      Units.ext (DFunLike.congr_fun hf1 ((⟨b, hb⟩ : L) : L ⧸ L'.subgroupOf L))
    have h2 : mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) a ⟨b, hb⟩ = 1 := hθ (by
      change θ (Subgroup.inclusion hAL _) = θ (Subgroup.inclusion hAL 1)
      rw [map_one, map_one]
      exact h1)
    have h3 : ⁅(a : G), b⁆ = 1 := congrArg Subtype.val h2
    rw [commutatorElement_eq_one_iff_mul_comm] at h3
    exact hba h3.symm
  rw [← sum_hom_units_eq_zero f hf]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' p]
  rfl

include hθθ' hAc in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): for `θ`, `θ'` agreeing on `L ∩ L'`, `A ≤ L`
central and finite and `θ` injective on `A`, `T_{L',L} ∘ T_{L,L'} = [L : L ∩ L']`. -/
theorem transferMap_transferMap [Fintype (L' ⧸ L.subgroupOf L')] [Fintype (L ⧸ L'.subgroupOf L)]
    [Finite A] (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
    (f : coindV (L ⊔ H).subtype (lagrangianExtension h hLN hLag θ τ hτ)) :
    transferMap h hL'N hLag' hLN hLag θ' θ τ hτ' hτ (fun x hx hx' => (hθθ' x hx' hx).symm)
        (transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' f) =
      (Fintype.card (L ⧸ L'.subgroupOf L) : ℂ) • f := by
  refine Subtype.ext (funext fun g => ?_)
  rw [transferMap_apply]
  simp only [transferMap_apply, map_sum,
    transferTerm_comp_apply h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hAc hAL]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single ((1 : L') : L' ⧸ L.subgroupOf L')]
  · set γ : L' := ((1 : L') : L' ⧸ L.subgroupOf L').out with hγ
    have hγL : (γ : G) ∈ L := by
      have he : ((1 : L') : L' ⧸ L.subgroupOf L') = (γ : L' ⧸ L.subgroupOf L') :=
        (QuotientGroup.out_eq' _).symm
      have := mem_subgroupOf.mp (QuotientGroup.eq.mp he)
      simpa using this
    have hsum : ∀ p : L ⧸ L'.subgroupOf L,
        (θ (Subgroup.inclusion hAL
          (mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) γ p.out)) : ℂ) = 1 := by
      intro p
      have h1 : mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) γ p.out = 1 :=
        Subtype.ext (by
          rw [coe_mixedCommutatorLeft, OneMemClass.coe_one, commutatorElement_eq_one_iff_mul_comm]
          exact (le_centralizer_self_of_isLagrangian hLN hLag p.out.2 γ hγL))
      rw [h1, map_one, map_one, Units.val_one]
    have ht := congrArg (fun T => T f g)
      (transferTerm_eq_of_mk_eq h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ'
        (QuotientGroup.out_eq' ((1 : L') : L' ⧸ L.subgroupOf L')).symm)
    simp only [transferTerm_apply, ← hγ] at ht
    rw [Finset.sum_congr rfl fun p _ => hsum p, Finset.sum_const, Finset.card_univ, ht,
      inv_one, map_one, map_one, Module.End.one_apply, OneMemClass.coe_one, one_mul,
      Submodule.coe_smul, Pi.smul_apply, nsmul_eq_mul, mul_one]
  · intro q _ hq
    have hqL : ((q.out : L') : G) ∉ L := by
      intro hm
      refine hq ?_
      rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
      exact mem_subgroupOf.mpr (by simpa using L.inv_mem hm)
    rw [sum_mixedCommutatorLeft_eq_zero h hLN hLag hL'N hLag' θ hAc hAL hθ q.out hqL, zero_smul]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

include h hLag hL'N in
/-- `L ∩ L'` has finite index in `L'`: it contains `H ∩ L'`, and `H` has finite index. -/
theorem finite_quotient_subgroupOf : Finite (L' ⧸ L.subgroupOf L') := by
  have : H.FiniteIndex := ⟨h.index_ne_zero⟩
  have hle : H.subgroupOf L' ≤ L.subgroupOf L' := fun x hx =>
    mem_subgroupOf.mpr (h.inf_le_of_isLagrangian hLag ⟨mem_subgroupOf.mp hx, hL'N x.2⟩)
  have := Subgroup.finiteIndex_of_le hle
  infer_instance

include hθθ' hAc in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): for Lagrangian subgroups `L`, `L'` of `N`,
characters `θ`, `θ'` agreeing on `L ∩ L'`, `A ≤ L` central and finite, `θ` injective on `A`, and
`τ` locally-`θ` on `L ∩ H` and locally-`θ'` on `L' ∩ H`, `T_{L,L'}` is an isomorphism
`Ind_{LH}^G τ[θ] ≅ Ind_{L'H}^G τ[θ']`. -/
def lagrangianInductionTransferEquiv [Finite A] (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL))) :
    (lagrangianInduction h hLN hLag θ τ hτ).Equiv (lagrangianInduction h hL'N hLag' θ' τ hτ') :=
  letI := @Fintype.ofFinite _ (finite_quotient_subgroupOf h hLag hL'N)
  letI := @Fintype.ofFinite _ (finite_quotient_subgroupOf h hLag' hLN)
  have hAL' : A ≤ L' := h.le_of_isLagrangian hLag' hAc
  have hθ' : Function.Injective (θ'.comp (Subgroup.inclusion hAL')) := by
    have he : θ'.comp (Subgroup.inclusion hAL') = θ.comp (Subgroup.inclusion hAL) :=
      MonoidHom.ext fun a => hθθ' a (hAL a.2) (hAL' a.2)
    rw [he]
    exact hθ
  have hθ'θ : ∀ (x : G) (hx : x ∈ L') (hx' : x ∈ L), θ ⟨x, hx'⟩ = θ' ⟨x, hx⟩ :=
    fun x hx hx' => (hθθ' x hx' hx).symm
  have h₁ := transferMap_transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ' hAc hAL hθ
  have h₂ := transferMap_transferMap h hL'N hLag' hLN hLag θ' θ τ hτ' hτ hθ'θ hAc hAL' hθ'
  have hc : (Fintype.card (L ⧸ L'.subgroupOf L) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc' : (Fintype.card (L' ⧸ L.subgroupOf L') : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (transferMap h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ')
      ⟨fun f₁ f₂ he => by
        have := congrArg (transferMap h hL'N hLag' hLN hLag θ' θ τ hτ' hτ hθ'θ) he
        rw [h₁, h₁] at this
        exact smul_right_injective _ hc this,
      fun f => ⟨(Fintype.card (L' ⧸ L.subgroupOf L') : ℂ)⁻¹ •
          transferMap h hL'N hLag' hLN hLag θ' θ τ hτ' hτ hθ'θ f, by
        rw [map_smul, h₂, smul_smul, inv_mul_cancel₀ hc', one_smul]⟩⟩)
    (transferMap_comp_coind h hLN hLag hL'N hLag' θ θ' τ hτ hτ' hθθ')

end Transfer

section Center

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L L' : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N))
  (hL'N : L' ≤ N) (hLag' : IsLagrangian (L'.subgroupOf N))
  (θ : L →* ℂˣ) (θ' : L' →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include h hLag hL'N in
/-- If `θ` and `θ'` agree on `Z(N) = N ∩ Z_G(N)`, a representation of `H` that is locally-`θ` on
`L ∩ H` is locally-`θ'` on `L' ∩ H`: an element of `L' ∩ H` lies in `H ∩ N`, which is contained
in `Z_G(N)` and in `L`. -/
theorem IsSpecialPair.locallyCharacterCompatible_of_isLagrangian
    (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), x ∈ centralizer (N : Set G) →
      θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩)
    {τ : Representation ℂ H V} (hτ : LocallyCharacterCompatible L H θ τ) :
    LocallyCharacterCompatible L' H θ' τ := by
  intro v
  obtain ⟨m, hm⟩ := hτ v
  refine ⟨m, fun z hz => ?_⟩
  have hzL : (z : G) ∈ L := h.inf_le_of_isLagrangian hLag ⟨hz, hL'N z.2⟩
  have e : θ' z = θ ⟨z, hzL⟩ := hθθ' z hzL z.2 (h.inf_le_centralizer_right ⟨hz, hL'N z.2⟩)
  rw [e]
  exact hm ⟨z, hzL⟩ hz

include hL'N hLag' in
/-- The restriction of a character `θ` of `L` to `L ∩ L'` extends to a character of `L'`, which
is commutative. -/
theorem exists_extend_character_of_isLagrangian :
    ∃ θ'' : L' →* ℂˣ, ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), θ'' ⟨x, hx'⟩ = θ ⟨x, hx⟩ := by
  let c : L.subgroupOf L' →* ℂˣ := θ.comp
    { toFun := fun x => ⟨x.1.1, mem_subgroupOf.mp x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨ψ, hψ, -⟩ := Langlands.CommutatorTwistModel.exists_extend_character (E := ℂ) ⊥
    (L.subgroupOf L')
    (fun g k => by
      rw [Subgroup.mem_bot, (commute_of_le_centralizer_self L'
        (le_centralizer_self_of_isLagrangian hL'N hLag') g k).eq, mul_inv_cancel_right,
        mul_inv_cancel])
    c (fun n hn => by
      rw [Subgroup.mem_bot] at hn
      have hn1 : n = 1 := Subtype.ext hn
      rw [hn1, map_one])
  exact ⟨ψ, fun x hx hx' => hψ ⟨⟨x, hx'⟩, mem_subgroupOf.mpr hx⟩⟩

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): the Lagrangian induction does not depend on
the Lagrangian subgroup. Let `(H, N)` be a special pair with kernel `A` central, finite and
cyclic, let `L`, `L'` be Lagrangian subgroups of `N`, and let `θ`, `θ'` be characters of `L`,
`L'` that agree on `Z(N) = N ∩ Z_G(N)`, with `θ` injective on `A`. Then
`Ind_{LH}^G τ[θ] ≅ Ind_{L'H}^G τ[θ']` for every representation `τ` of `H` that is locally-`θ` on
`L ∩ H`. -/
def lagrangianInductionEquivOfIsLagrangian (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
    (hθθ' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), x ∈ centralizer (N : Set G) →
      θ' ⟨x, hx'⟩ = θ ⟨x, hx⟩)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (lagrangianInduction h hLN hLag θ τ hτ).Equiv
      (lagrangianInduction h hL'N hLag' θ' τ
        (h.locallyCharacterCompatible_of_isLagrangian hLag hL'N θ θ' hθθ' hτ)) :=
  have hex := exists_extend_character_of_isLagrangian hL'N hLag' θ
  have hθ'' : ∀ (x : G) (hx : x ∈ L) (hx' : x ∈ L'), hex.choose ⟨x, hx'⟩ = θ ⟨x, hx⟩ :=
    hex.choose_spec
  have hτ'' : LocallyCharacterCompatible L' H hex.choose τ :=
    h.locallyCharacterCompatible_of_isLagrangian hLag hL'N θ hex.choose
      (fun x hx hx' _ => hθ'' x hx hx') hτ
  have hAL' : A ≤ L' := h.le_of_isLagrangian hLag' hAc
  have hθ''A : Function.Injective (hex.choose.comp (Subgroup.inclusion hAL')) := by
    have he : hex.choose.comp (Subgroup.inclusion hAL') = θ.comp (Subgroup.inclusion hAL) :=
      MonoidHom.ext fun a => hθ'' a (hAL a.2) (hAL' a.2)
    rw [he]
    exact hθ
  have hθ''θ' : ∀ z : L', (z : G) ∈ centralizer (N : Set G) → θ' z = hex.choose z :=
    fun z hz => by
      have hzL : (z : G) ∈ L :=
        mem_of_mem_center_of_isLagrangian hLag (hL'N z.2) fun n hn => hz n hn
      exact (hθθ' z hzL z.2 hz).trans (hθ'' z hzL z.2).symm
  (lagrangianInductionTransferEquiv h hLN hLag hL'N hLag' θ hex.choose τ hτ hτ'' hθ'' hAc hAL
      hθ).trans
    (lagrangianInductionEquivOfEqOn h hL'N hLag' hex.choose θ' hAL' hθ''A hAc hθ''θ' τ hτ'')

end Center

end Langlands.KazhdanPatterson

import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Finite.CharacterTheoryProof

/-! # Conjugation on endomorphisms of a restriction to a normal subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

section Periodic

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A periodic linear map moving some vector in a stable subspace has a nonzero eigenvector
there with eigenvalue different from one. -/
theorem exists_moved_eigenvector {d : ℕ} (hd : 0 < d) (A : Module.End ℂ W) (hA : A ^ d = 1)
    (E : Submodule ℂ W) (hE : ∀ x ∈ E, A x ∈ E) {x : W} (hx : x ∈ E) (hm : A x ≠ x) :
    ∃ (z : ℂ) (y : W), z ≠ 0 ∧ z ≠ 1 ∧ y ∈ E ∧ y ≠ 0 ∧ A y = z • y := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hpow (k : ℕ) : (A ^ k) x ∈ E := by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hE _ ih
  have hproj (k : ℕ) : eigenProjector A d (ζ ^ k) x ∈ E := by
    unfold eigenProjector
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    apply E.smul_mem
    exact E.sum_mem fun j _ => by rw [LinearMap.smul_apply]; exact E.smul_mem _ (hpow j)
  by_contra h
  apply hm
  have hs : ∑ k ∈ Finset.range d, eigenProjector A d (ζ ^ k) x = x := by
    rw [← LinearMap.sum_apply, sum_eigenProjector hζ hd, Module.End.one_apply]
  rw [← hs, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hz : (ζ ^ k) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have he := DFunLike.congr_fun (mul_eigenProjector hd hA hz) x
  rw [Module.End.mul_apply, LinearMap.smul_apply] at he
  by_cases h1 : ζ ^ k = 1
  · exact he.trans ((congrArg (fun c : ℂ => c • eigenProjector A d (ζ ^ k) x) h1).trans (one_smul _ _))
  by_cases h0 : eigenProjector A d (ζ ^ k) x = 0
  · rw [h0, map_zero]
  exact (h ⟨_, _, pow_ne_zero k (hζ.ne_zero hd.ne'), h1, hproj k, h0, he⟩).elim

end Periodic

namespace CyclicCommutant

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (N : Subgroup G) (t : G)

/-- The nonnegative powers of `t` represent every coset of `N`. -/
def GeneratesModulo : Prop := ∀ g : G, ∃ n ∈ N, ∃ k : ℕ, n * t ^ k = g

theorem conjugate_eq_smul_iff (g : G) (P : Module.End ℂ V) (z : ℂ) :
    ρ.linHom ρ g P = z • P ↔ ∀ v, ρ g (P v) = z • P (ρ g v) := by
  constructor
  · intro h v
    have he := DFunLike.congr_fun h (ρ g v)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, Representation.inv_self_apply,
      LinearMap.smul_apply] using he
  · intro h
    ext v
    exact (h (ρ g⁻¹ v)).trans (by rw [Representation.self_inv_apply]; rfl)

theorem eigen_all (hgen : GeneratesModulo N t) {P : Module.End ℂ V}
    (hP : P ∈ fixedVectors (ρ.linHom ρ) N) (z : ℂ) (hz : z ≠ 0) (he : ρ.linHom ρ t P = z • P)
    (g : G) : ∃ c : ℂ, c ≠ 0 ∧ ∀ v, ρ g (P v) = c • P (ρ g v) := by
  obtain ⟨n, hn, k, rfl⟩ := hgen g
  refine ⟨z ^ k, pow_ne_zero _ hz, (conjugate_eq_smul_iff ρ _ _ _).mp ?_⟩
  rw [map_mul, map_pow, Module.End.mul_apply, pow_apply_of_eigen he, map_smul]
  exact congrArg (fun v => z ^ k • v) (hP ⟨n, hn⟩)

theorem range_trivial (hirr : ρ.IsIrreducible) {P : Module.End ℂ V}
    (hP : ∀ g : G, ∃ c : ℂ, c ≠ 0 ∧ ∀ v, ρ g (P v) = c • P (ρ g v)) :
    LinearMap.range P = ⊥ ∨ LinearMap.range P = ⊤ := by
  let R : Subrepresentation ρ := {
    toSubmodule := LinearMap.range P
    apply_mem_toSubmodule := by
      rintro g _ ⟨v, rfl⟩
      obtain ⟨c, _, hc⟩ := hP g
      exact ⟨c • ρ g v, by rw [map_smul, hc]⟩ }
  exact (eq_bot_or_eq_top R).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

theorem bijective (hirr : ρ.IsIrreducible) {P : Module.End ℂ V} (hne : P ≠ 0)
    (hP : ∀ g : G, ∃ c : ℂ, c ≠ 0 ∧ ∀ v, ρ g (P v) = c • P (ρ g v)) :
    Function.Bijective P := by
  let K : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker P
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨c, hc, h⟩ := hP g
      have he := h v
      rw [LinearMap.mem_ker.mp hv, map_zero] at he
      exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp he.symm).resolve_left hc) }
  have hk : LinearMap.ker P = ⊥ ∨ LinearMap.ker P = ⊤ :=
    (eq_bot_or_eq_top K).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  exact ⟨LinearMap.ker_eq_bot.mp (hk.resolve_right (mt LinearMap.ker_eq_top.mp hne)),
    LinearMap.range_eq_top.mp ((range_trivial ρ hirr hP).resolve_left (mt LinearMap.range_eq_bot.mp hne))⟩

theorem exists_projection (S : Subrepresentation (ρ.comp N.subtype))
    [N.Normal] [N.FiniteIndex] (hirr : ρ.IsIrreducible) :
    ∃ P ∈ fixedVectors (ρ.linHom ρ) N, LinearMap.range P = S.toSubmodule := by
  let := FiniteIndexRestriction.isSemisimpleRepresentation_comp ρ N hirr
  obtain ⟨Q, hQ⟩ := exists_isCompl S
  have h := FiniteCharacter.isCompl_toSubmodule hQ
  refine ⟨S.toSubmodule.projection Q.toSubmodule h, ?_, Submodule.range_projection h⟩
  intro n
  change ρ.linHom ρ n.val _ = _
  refine Eq.trans ?_ (one_smul ℂ _)
  apply (conjugate_eq_smul_iff ρ _ _ _).mpr
  intro v
  have hv : v ∈ S.toSubmodule ⊔ Q.toSubmodule := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  have hx' : ρ n.val x ∈ S.toSubmodule := S.apply_mem_toSubmodule n hx
  have hy' : ρ n.val y ∈ Q.toSubmodule := Q.apply_mem_toSubmodule n hy
  simp only [map_add, Submodule.projection_apply_of_mem_left h hx,
    Submodule.projection_apply_of_mem_right h hy, Submodule.projection_apply_of_mem_left h hx',
    Submodule.projection_apply_of_mem_right h hy', map_zero, one_smul]

theorem exists_moved [N.Normal] [N.FiniteIndex] (hgen : GeneratesModulo N t)
    (hirr : ρ.IsIrreducible) (hred : ¬ Representation.IsIrreducible (ρ.comp N.subtype)) :
    ∃ P ∈ fixedVectors (ρ.linHom ρ) N, ρ.linHom ρ t P ≠ P := by
  by_contra! h
  apply hred
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ hirr
  have : Nontrivial V := ⟨v, 0, hv⟩
  refine { toNontrivial := ⟨⟨⊥, ⊤, fun he => bot_ne_top (congrArg Subrepresentation.toSubmodule he)⟩⟩
           eq_bot_or_eq_top := ?_ }
  intro S
  obtain ⟨P, hP, hr⟩ := exists_projection ρ N S hirr
  have ht := eigen_all ρ N t hgen hP 1 one_ne_zero ((h P hP).trans (one_smul ℂ P).symm)
  have he := range_trivial ρ hirr ht
  rw [hr] at he
  rcases he with hb | ht
  · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
  · exact Or.inr (Subrepresentation.toSubmodule_injective ht)

/-- A reducible restriction to a normal subgroup with cyclic quotient gives an automorphism
of that restriction conjugating the operator of a periodic lift of a generator up to a
nontrivial scalar. -/
theorem exists_equiv [hN : N.Normal] [N.FiniteIndex] (hgen : GeneratesModulo N t)
    {d : ℕ} (hd : 0 < d) (ht : t ^ d = 1) (hirr : ρ.IsIrreducible)
    (hred : ¬ Representation.IsIrreducible (ρ.comp N.subtype)) :
    ∃ (e : V ≃ₗ[ℂ] V) (z : ℂ), z ≠ 1 ∧ (∀ n ∈ N, ∀ v, e (ρ n v) = ρ n (e v)) ∧
      ∀ v, ρ t (e v) = z • e (ρ t v) := by
  obtain ⟨P, hP, hm⟩ := exists_moved ρ N t hgen hirr hred
  have hstable : ∀ A ∈ fixedVectors (ρ.linHom ρ) N, ρ.linHom ρ t A ∈ fixedVectors (ρ.linHom ρ) N := by
    intro A hA n
    change ρ.linHom ρ n.val (ρ.linHom ρ t A) = _
    have he : ρ.linHom ρ (t⁻¹ * n.val * t) A = A :=
      hA ⟨t⁻¹ * n.val * t, by simpa only [inv_inv] using hN.conj_mem n.val n.property t⁻¹⟩
    rw [← Module.End.mul_apply, ← map_mul, show n.val * t = t * (t⁻¹ * n.val * t) by group,
      map_mul, Module.End.mul_apply, he]
  have hp : (ρ.linHom ρ t) ^ d = 1 := by rw [← map_pow, ht, map_one]
  obtain ⟨z, A, hz, hz1, hA, hne, he⟩ := exists_moved_eigenvector hd _ hp _ hstable hP hm
  refine ⟨LinearEquiv.ofBijective A (bijective ρ hirr hne (eigen_all ρ N t hgen hA z hz he)),
    z, hz1, ?_, (conjugate_eq_smul_iff ρ t A z).mp he⟩
  intro n hn v
  have h : ρ.linHom ρ n A = A := hA ⟨n, hn⟩
  exact ((one_smul ℂ _).symm.trans
    ((conjugate_eq_smul_iff ρ n A 1).mp (h.trans (one_smul ℂ A).symm) v).symm)

end CyclicCommutant
end Langlands.BaseChange

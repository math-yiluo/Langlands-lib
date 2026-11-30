import Langlands.BushnellKutzko.BlockCoordinates
import Langlands.BushnellKutzko.HeckeFactorizationAssembly

/-! # Factorization of intertwining double cosets from block coordinates

Let `X` be block coordinates of a lattice chain `𝓛` over a field `E`, with `e ≠ 0` blocks and
monomial elements `m(u)`, `u` an affine permutation of period `e`. Let `D` be a subgroup of
`Aut_F(V)` containing the `m(u)` and, for each `c ∈ D`, every unit whose underlying
endomorphism is the block-diagonal part of `c`, let `U = D ∩ U(𝔄)`, and `J` a subgroup with
`U ≤ J ⊆ U · U¹(𝔄)` normalized by the `m` of the translations. For a set `I` such that every
element of `I` is `j c j'` with `j, j' ∈ J`, `c ∈ D ∩ I`, every element of `D ∩ I` lies in some
`U m(u) U`, and, for `w ∈ D`, every element of `D` in `U¹(𝔄) w U¹(𝔄)` lies in `U w U`, every
element of `D ∩ I` factors along an ascending word in the adjacent exchanges.
-/

noncomputable section

open scoped Pointwise

namespace Langlands.BushnellKutzko

open AffinePerm

universe uO uF uE uV

section Cosets

variable {G : Type*} [Group G]

theorem mem_mul_singleton_mul_iff {A B : Set G} {w g : G} :
    g ∈ A * {w} * B ↔ ∃ a ∈ A, ∃ b ∈ B, g = a * w * b := by
  constructor
  · rintro ⟨x, ⟨a, ha, w', hw', rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hw'
    subst hw'
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * w, ⟨a, ha, w, rfl, rfl⟩, b, hb, rfl⟩

theorem mul_mem_doubleCoset {J : Subgroup G} {w x j j' : G} (hj : j ∈ J) (hj' : j' ∈ J)
    (hx : x ∈ (J : Set G) * {w} * J) : j * x * j' ∈ (J : Set G) * {w} * J := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_singleton_mul_iff.1 hx
  exact mem_mul_singleton_mul_iff.2 ⟨j * a, mul_mem hj ha, b * j', mul_mem hb hj', by group⟩

theorem mul_mem_tripleCoset {J : Subgroup G} {w s x j j' : G} (hj : j ∈ J) (hj' : j' ∈ J)
    (hx : x ∈ (J : Set G) * {w} * J * {s} * J) :
    j * x * j' ∈ (J : Set G) * {w} * J * {s} * J := by
  obtain ⟨p, hp, b, hb, rfl⟩ := mem_mul_singleton_mul_iff.1 hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_mul_singleton_mul_iff.1 hp
  exact mem_mul_singleton_mul_iff.2 ⟨j * a * w * c,
    mem_mul_singleton_mul_iff.2 ⟨j * a, mul_mem hj ha, c, hc, rfl⟩, b * j', mul_mem hb hj',
    by group⟩

theorem mem_tripleCoset_of_mul {J : Subgroup G} {w s c j j' : G} (hj : j ∈ J) (hj' : j' ∈ J)
    (hx : j * c * j' ∈ (J : Set G) * {w} * J * {s} * J) :
    c ∈ (J : Set G) * {w} * J * {s} * J := by
  have := mul_mem_tripleCoset (inv_mem hj) (inv_mem hj') hx
  rwa [show j⁻¹ * (j * c * j') * j'⁻¹ = c by group] at this

end Cosets

namespace LatticeChain

variable {O : Type uO} {K : Type uF} {V : Type uV} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- The units of `Aut_K(V)` mapping the lattice `L_t` onto itself. -/
def latticeStabilizer (𝓛 : LatticeChain O K V) (t : ℤ) : Subgroup (Module.End K V)ˣ where
  carrier := {g | ∀ v ∈ 𝓛.lattice t, (g : Module.End K V) v ∈ 𝓛.lattice t ∧
    (↑g⁻¹ : Module.End K V) v ∈ 𝓛.lattice t}
  one_mem' := fun v hv => ⟨by simpa using hv, by simpa using hv⟩
  mul_mem' := by
    intro a b ha hb v hv
    refine ⟨?_, ?_⟩
    · simp only [Units.val_mul, Module.End.mul_apply]
      exact (ha _ (hb v hv).1).1
    · simp only [mul_inv_rev, Units.val_mul, Module.End.mul_apply]
      exact (hb _ (ha v hv).2).2
  inv_mem' := by
    intro a ha v hv
    rw [inv_inv]
    exact ⟨(ha v hv).2, (ha v hv).1⟩

theorem unitFiltration_le_latticeStabilizer (𝓛 : LatticeChain O K V) (n : ℕ) (t : ℤ) :
    𝓛.unitFiltration n ≤ 𝓛.latticeStabilizer t :=
  fun _ hg v hv => ⟨𝓛.mem_order.1 hg.1 t v hv, 𝓛.mem_order.1 hg.2.1 t v hv⟩

end LatticeChain

namespace AffinePerm

/-- The adjacent exchange at `i` maps the ray `[t, ∞)` into itself unless `t ≡ i + 1`. -/
theorem le_adjSwap_of_le {e : ℕ} {i t s : ℤ} (ht : ¬ (e : ℤ) ∣ t - (i + 1)) (hts : t ≤ s) :
    t ≤ adjSwap e i s := by
  rw [adjSwap_apply]
  by_cases he : 2 ≤ e
  · by_cases h1 : (e : ℤ) ∣ s - i
    · rw [swapFun_of_dvd he h1]
      omega
    · by_cases h2 : (e : ℤ) ∣ s - (i + 1)
      · rw [swapFun_of_dvd_succ he h2]
        have hne : s ≠ t := by
          rintro rfl
          exact ht h2
        omega
      · rw [swapFun_of_not h1 h2]
        exact hts
  · unfold swapFun
    rw [ite_eq_right he]
    exact hts

end AffinePerm

variable {O : Type uO} {F : Type uF} {E : Type uE} {V : Type uV} [CommRing O] [Field F]
  [Algebra O F] [Field E] [Algebra F E] [AddCommGroup V] [Module F V] [Module O V]
  [IsScalarTower O F V] [Module E V] [IsScalarTower F E V]

local notation "G" => (Module.End F V)ˣ

namespace BlockCoordinates

variable {𝓛 : LatticeChain O F V} {e f : ℕ} [NeZero e] (X : BlockCoordinates 𝓛 E e f)

/-- The monomial element of an adjacent exchange is an involution. -/
theorem monF_swap_inv (i : ℤ) : (X.monF (swap e i))⁻¹ = X.monF (swap e i) :=
  inv_eq_of_mul_eq_one_right (by rw [← map_mul, swap_mul_self, map_one])

/-- The monomial element of the adjacent exchange at `i` maps `L_t` onto itself for
`t ≢ i + 1 (mod e)`. -/
theorem monF_swap_mem_latticeStabilizer {i t : ℤ} (ht : ¬ (e : ℤ) ∣ t - (i + 1)) :
    X.monF (swap e i) ∈ 𝓛.latticeStabilizer t := by
  have he : 0 < e := Nat.pos_of_neZero e
  have hmem : ∀ v ∈ 𝓛.lattice t,
      ((X.monF (swap e i) : G) : Module.End F V) v ∈ 𝓛.lattice t := fun v hv =>
    BlockGrading.IsMonomial.apply_mem he (X.isMonomial (swap e i))
      (fun s hs => le_adjSwap_of_le ht hs) hv
  intro v hv
  refine ⟨hmem v hv, ?_⟩
  rw [X.monF_swap_inv]
  exact hmem v hv

/-- **Factorization from block coordinates.** Let `X` be block coordinates of `𝓛` with `e ≠ 0`
blocks, with monomial elements `m(u) = X.monF u` for `u ∈ affinePerm e` and block grading
`(ε_t)`. Let `D` be a subgroup of `Aut_F(V)` containing every `m(u)` and, for every `c ∈ D`,
every unit whose underlying endomorphism is the block-diagonal part `∑_{t < e} ε_t c ε_t`; let
`U = D ∩ U(𝔄)`, and `J` a subgroup with `U ≤ J` whose elements are products `u x`, `u ∈ U`,
`x ∈ U¹(𝔄)`, and which is normalized by the monomial elements of the translations. Let `I` be a
set containing every `m(u)`, such that every element of `I` is `j c j'` with `j, j' ∈ J` and
`c ∈ D ∩ I`, every element of `D ∩ I` lies in a double coset `U m(u) U`, and for `w ∈ D` every
element of `D` in `U¹(𝔄) w U¹(𝔄)` lies in `U w U`. Then every `y ∈ D ∩ I` has a factorization
`y ∈ J p s₁ ⋯ s_k J` with `p ∈ D ∩ I` normalizing `J`, involutions `sᵢ ∈ D ∩ I` satisfying
`J sᵢ J sᵢ J ∩ I ⊆ J ∪ J sᵢ J`, and `J (p s₁ ⋯ s_j) J s_{j+1} J ∩ I ⊆ J (p s₁ ⋯ s_{j+1}) J`
for `j < k`. -/
theorem exists_factorization (D U J : Subgroup G) (I : Set G)
    (hU : U = D ⊓ 𝓛.unitFiltration 0)
    (hmD : ∀ u, X.monF u ∈ D)
    (hdiag : ∀ u μ : G, u ∈ D →
      (μ : Module.End F V) = ∑ t ∈ Finset.range e, X.grading.ε t * u * X.grading.ε t → μ ∈ D)
    (hcoset : ∀ w ∈ D, ∀ c ∈ D,
      c ∈ (𝓛.unitFiltration 1 : Set G) * {w} * 𝓛.unitFiltration 1 → c ∈ (U : Set G) * {w} * U)
    (hmI : ∀ u, X.monF u ∈ I)
    (hNF : ∀ c ∈ D, c ∈ I → ∃ u, c ∈ (U : Set G) * {X.monF u} * U)
    (hI : ∀ g ∈ I, ∃ j ∈ J, ∃ c ∈ D, ∃ j' ∈ J, c ∈ I ∧ g = j * c * j')
    (hJ : ∀ j ∈ J, ∃ u ∈ U, ∃ x ∈ 𝓛.unitFiltration 1, j = u * x)
    (hUJ : U ≤ J)
    (hnorm : ∀ a : ℤ, X.monF (shift e a) ∈ Subgroup.normalizer (J : Set G))
    (y : G) (hyD : y ∈ D) (hyI : y ∈ I) :
    ∃ (p : G) (l : List G), p ∈ D ∧ J.map (MulAut.conj p).toMonoidHom = J ∧ p ∈ I ∧
      (∀ s ∈ l, s ∈ D ∧ s * s = 1 ∧ s ∈ I ∧
        ∀ g ∈ (J : Set G) * {s} * J * {s} * J, g ∈ I → g ∈ J ∨ g ∈ (J : Set G) * {s} * J) ∧
      y ∈ (J : Set G) * {p * l.prod} * J ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ∀ g ∈ (J : Set G) * {p * (l.take j).prod} * J * {l[j]} * J, g ∈ I →
          g ∈ (J : Set G) * {p * (l.take (j + 1)).prod} * J := by
  have he : 0 < e := Nat.pos_of_neZero e
  have hU0 : ∀ u ∈ U, u ∈ D ∧ u ∈ 𝓛.unitFiltration 0 := fun u hu => by
    rw [hU] at hu
    exact Subgroup.mem_inf.1 hu
  have hDU : ∀ μ ∈ D, μ ∈ 𝓛.unitFiltration 0 → μ ∈ U := fun μ hμ hμ0 => by
    rw [hU]
    exact Subgroup.mem_inf.2 ⟨hμ, hμ0⟩
  -- `J` lies in `H = (D ∩ U(𝔄)) U¹(𝔄)` and in `U(𝔄)`.
  have hJH : ∀ j ∈ J, j ∈ 𝓛.unitProduct D := by
    intro j hj
    obtain ⟨u, hu, x, hx, rfl⟩ := hJ j hj
    exact ⟨u, (hU0 u hu).1, (hU0 u hu).2, by rwa [inv_mul_cancel_left]⟩
  have hJ0 : ∀ j ∈ J, j ∈ 𝓛.unitFiltration 0 := by
    intro j hj
    obtain ⟨u, hu, x, hx, rfl⟩ := hJ j hj
    exact mul_mem (hU0 u hu).2 (𝓛.unitFiltration_antitone (by norm_num) hx)
  -- Elements of `D` in `H w H` lie in `J w J`.
  have hDH : ∀ w ∈ D, ∀ c ∈ D, c ∈ (𝓛.unitProduct D : Set G) * {w} * 𝓛.unitProduct D →
      c ∈ (J : Set G) * {w} * J := by
    intro w hw c hc hcH
    obtain ⟨h₁, ⟨μ₁, hμ₁D, hμ₁0, hk₁⟩, h₂, ⟨μ₂, hμ₂D, hμ₂0, hk₂⟩, hch⟩ :=
      mem_mul_singleton_mul_iff.1 hcH
    have hk₂' : h₂ * μ₂⁻¹ ∈ 𝓛.unitFiltration 1 := by
      have := 𝓛.conj_mem_unitFiltration_of_mem hμ₂0 hk₂
      rwa [mul_inv_cancel_left] at this
    have hc' : μ₁⁻¹ * c * μ₂⁻¹ ∈ D := mul_mem (mul_mem (inv_mem hμ₁D) hc) (inv_mem hμ₂D)
    have hmem : μ₁⁻¹ * c * μ₂⁻¹ ∈
        (𝓛.unitFiltration 1 : Set G) * {w} * 𝓛.unitFiltration 1 :=
      mem_mul_singleton_mul_iff.2 ⟨μ₁⁻¹ * h₁, hk₁, h₂ * μ₂⁻¹, hk₂', by rw [hch]; group⟩
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul_singleton_mul_iff.1 (hcoset w hw _ hc' hmem)
    refine mem_mul_singleton_mul_iff.2 ⟨μ₁ * a, hUJ (mul_mem (hDU μ₁ hμ₁D hμ₁0) ha),
      b * μ₂, hUJ (mul_mem hb (hDU μ₂ hμ₂D hμ₂0)), ?_⟩
    calc c = μ₁ * (μ₁⁻¹ * c * μ₂⁻¹) * μ₂ := by group
      _ = μ₁ * a * w * (b * μ₂) := by rw [hab]; group
  have hUJ' : ∀ c w : G, c ∈ (U : Set G) * {w} * U → c ∈ (J : Set G) * {w} * J := by
    intro c w hc
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul_singleton_mul_iff.1 hc
    exact mem_mul_singleton_mul_iff.2 ⟨a, hUJ ha, b, hUJ hb, hab⟩
  -- The translations.
  have hshift : ∀ a : ℤ, X.monF (shift e a) ∈ (D : Set G) ∧
      J.map (MulAut.conj (X.monF (shift e a))).toMonoidHom = J ∧ X.monF (shift e a) ∈ I :=
    fun a => ⟨hmD _, Subgroup.mem_normalizer_iff_map_conj_eq.1 (hnorm a), hmI _⟩
  -- The squares of the adjacent exchanges.
  have hswap : 2 ≤ e → ∀ i : Fin e, X.monF (swap e ((i : ℕ) : ℤ)) ∈ (D : Set G) ∧
      X.monF (swap e ((i : ℕ) : ℤ)) ∈ I ∧
      ∀ g ∈ (J : Set G) * {X.monF (swap e ((i : ℕ) : ℤ))} * J *
          {X.monF (swap e ((i : ℕ) : ℤ))} * J,
        g ∈ I → g ∈ J ∨ g ∈ (J : Set G) * {X.monF (swap e ((i : ℕ) : ℤ))} * J := by
    intro he2 i
    refine ⟨hmD _, hmI _, ?_⟩
    intro g hg hgI
    obtain ⟨j, hj, c, hcD, j', hj', hcI, rfl⟩ := hI g hgI
    have hc := mem_tripleCoset_of_mul hj hj' hg
    obtain ⟨u, hu⟩ := hNF c hcD hcI
    have hstab : ∀ t : ℤ, ¬ (e : ℤ) ∣ t - (((i : ℕ) : ℤ) + 1) →
        X.monF u ∈ 𝓛.latticeStabilizer t := by
      intro t ht
      have hJt : ∀ j ∈ J, j ∈ 𝓛.latticeStabilizer t :=
        fun j hj => 𝓛.unitFiltration_le_latticeStabilizer 0 t (hJ0 j hj)
      have hst := X.monF_swap_mem_latticeStabilizer ht
      have hct : c ∈ 𝓛.latticeStabilizer t := by
        obtain ⟨p, hp, b, hb, hpb⟩ := mem_mul_singleton_mul_iff.1 hc
        obtain ⟨a, ha, d, hd, had⟩ := mem_mul_singleton_mul_iff.1 hp
        rw [hpb, had]
        exact mul_mem (mul_mem (mul_mem (mul_mem (hJt a ha) hst) (hJt d hd)) hst) (hJt b hb)
      obtain ⟨a, ha, b, hb, hab⟩ := mem_mul_singleton_mul_iff.1 hu
      have hw : X.monF u = a⁻¹ * c * b⁻¹ := by
        rw [hab]
        group
      rw [hw]
      exact mul_mem (mul_mem (inv_mem (hJt a (hUJ ha))) hct) (inv_mem (hJt b (hUJ hb)))
    have hray : ∀ t s : ℤ, ¬ (e : ℤ) ∣ t - (((i : ℕ) : ℤ) + 1) →
        (t ≤ (u : Equiv.Perm ℤ) s ↔ t ≤ s) := by
      intro t s ht
      exact BlockGrading.IsMonomial.le_apply_iff (X.nondegenerate X.pos_f) (X.isMonomial u)
        (X.isMonomial_inv u) (fun v hv => (hstab t ht v hv).1) (fun v hv => (hstab t ht v hv).2) s
    rcases eq_one_or_eq_adjSwap_of_rays he2 u.2 _ hray with h1 | h1
    · left
      have hu1 : u = 1 := Subtype.ext h1
      rw [hu1, map_one] at hu
      obtain ⟨a, ha, b, hb, hab⟩ := mem_mul_singleton_mul_iff.1 hu
      rw [hab, mul_one]
      exact mul_mem (mul_mem hj (mul_mem (hUJ ha) (hUJ hb))) hj'
    · right
      have hu1 : u = swap e ((i : ℕ) : ℤ) := Subtype.ext h1
      rw [hu1] at hu
      exact mul_mem_doubleCoset hj hj' (hUJ' _ _ hu)
  -- The steps along ascents.
  have hstep : 2 ≤ e → ∀ (v : affinePerm e) (i : Fin e),
      (v : Equiv.Perm ℤ) ((i : ℕ) : ℤ) < (v : Equiv.Perm ℤ) (((i : ℕ) : ℤ) + 1) →
      ∀ g ∈ (J : Set G) * {X.monF v} * J * {X.monF (swap e ((i : ℕ) : ℤ))} * J, g ∈ I →
        g ∈ (J : Set G) * {X.monF (v * swap e ((i : ℕ) : ℤ))} * J := by
    intro he2 v i hasc g hg hgI
    obtain ⟨j, hj, c, hcD, j', hj', hcI, rfl⟩ := hI g hgI
    have hc := mem_tripleCoset_of_mul hj hj' hg
    have hcH : c ∈ (𝓛.unitProduct D : Set G) * {X.monF v * X.monF (swap e ((i : ℕ) : ℤ))} *
        𝓛.unitProduct D := by
      apply BlockGrading.mul_swap_subset (g := X.grading) he2 D hdiag v.2
        (X.isMonomial (swap e ((i : ℕ) : ℤ))) (X.isMonomial_inv (swap e ((i : ℕ) : ℤ)))
        (hmD _) (X.isMonomial v) (X.isMonomial_inv v) hasc
      obtain ⟨p, hp, b, hb, hpb⟩ := mem_mul_singleton_mul_iff.1 hc
      obtain ⟨a, ha, d, hd, had⟩ := mem_mul_singleton_mul_iff.1 hp
      exact mem_mul_singleton_mul_iff.2 ⟨p, mem_mul_singleton_mul_iff.2
        ⟨a, hJH a ha, d, hJH d hd, had⟩, b, hJH b hb, hpb⟩
    rw [← map_mul] at hcH
    exact mul_mem_doubleCoset hj hj' (hDH _ (hmD _) c hcD hcH)
  obtain ⟨u, hu⟩ := hNF y hyD hyI
  exact AffinePerm.exists_factorization J I (D : Set G) he X.monF hshift hswap hstep u y
    (hUJ' _ _ hu)

end BlockCoordinates

end Langlands.BushnellKutzko

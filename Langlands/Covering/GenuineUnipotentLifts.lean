import Langlands.Covering.GenuineConstantTerms
import Langlands.Covering.KazhdanPatterson.UnipotentLifts
import Langlands.Covering.KazhdanPatterson.SplittingGerms

/-!
# Existence and continuity of unipotent lifts on covers of the adelic general linear group

Let `p : E →* GL_r(𝔸_K)` be a surjective homomorphism of topological groups whose kernel is
central and killed by a positive integer `n`, and which is a local homeomorphism. The unipotent
radical of every standard maximal block parabolic subgroup lifts to `E`: the radical is a
commutative group in which every element has a unique `n`-th root, so the canonical power
splitting applies. A homomorphic lift is continuous because `p` has continuous local inverses
and small elements of the radical have small `n`-th roots. With a lift of the rational points
this gives a `UnipotentLiftFamily`.
-/

noncomputable section

universe u v

open Filter Topology Langlands.Global Langlands.GeneralLinear Langlands.KazhdanPatterson

namespace Langlands.Covering.GenuineAutomorphic

section Continuity

variable {E G H : Type*} [Group E] [Group G] [Group H] [TopologicalSpace E] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup E] [IsTopologicalGroup H]

/-- A homomorphic lift `s` of a continuous homomorphism `j` through a local homeomorphism `π`
with central kernel killed by `e` is continuous, provided `e`-th powers of small elements of the
source fill a neighbourhood of the identity. Near the identity `s` agrees with the composite of
`j` and a local inverse of `π`. -/
theorem continuous_lift_of_isLocalHomeomorph {π : E →* G} (hπ : IsLocalHomeomorph π) {e : ℕ}
    (he : PowerMapOpenAtOne H e) (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) (j : H →* G) (hj : Continuous j) (s : H →* E)
    (hs : ∀ u, π (s u) = j u) : Continuous s := by
  obtain ⟨c, h1, hcπ⟩ := hπ 1
  have h1t : (1 : G) ∈ c.target := by
    have := c.map_source h1
    rwa [← hcπ, map_one] at this
  let t : H → E := fun u => c.symm (j u)
  have ht1 : t 1 = 1 := by
    change c.symm (j 1) = 1
    rw [map_one]
    have := c.left_inv h1
    rwa [← hcπ, map_one] at this
  have htc : ContinuousAt t 1 := by
    have hσ : ContinuousAt c.symm (j 1) := by
      rw [map_one]
      exact c.continuousAt_symm h1t
    exact hσ.comp hj.continuousAt
  have hjt : ∀ᶠ u in 𝓝 (1 : H), j u ∈ c.target := by
    have hmem : c.target ∈ 𝓝 (j 1) := by
      rw [map_one]
      exact c.open_target.mem_nhds h1t
    exact hj.continuousAt.preimage_mem_nhds hmem
  have hts : ∀ᶠ u in 𝓝 (1 : H), t u ^ e ∈ c.source := by
    have hpow : ContinuousAt (fun u => t u ^ e) 1 := htc.pow e
    have hmem : c.source ∈ 𝓝 ((fun u => t u ^ e) 1) := by
      change c.source ∈ 𝓝 (t 1 ^ e)
      rw [ht1, one_pow]
      exact c.open_source.mem_nhds h1
    exact hpow.preimage_mem_nhds hmem
  have heq : s =ᶠ[𝓝 (1 : H)] t := by
    change {u | s u = t u} ∈ 𝓝 (1 : H)
    rw [← he]
    change ∀ᶠ u in 𝓝 (1 : H), s (u ^ e) = t (u ^ e)
    filter_upwards [hjt, hts] with u hu hu'
    have hπt : π (t u) = j u := by
      rw [hcπ]
      exact c.right_inv hu
    have hpow : s u ^ e = t u ^ e :=
      pow_eq_of_map_eq_of_central_kernel e π hc hk ((hs u).trans hπt.symm)
    rw [map_pow, hpow]
    change t u ^ e = c.symm (j (u ^ e))
    rw [map_pow, ← hπt, ← map_pow, hcπ, c.left_inv hu']
  apply continuous_of_continuousAt_one s
  have hs1 : ContinuousAt t 1 := htc
  exact hs1.congr_of_eventuallyEq heq

end Continuity

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {a b : ℕ}

section Radical

variable (K)

/-- Every element of the adelic block unipotent group has a unique `n`-th root for `n ≠ 0`, and
`n`-th roots of small elements are small: the `n`-th power map is a homeomorphism. -/
def adelicBlockUnipotentPowerHomeomorph (a b : ℕ) {n : ℕ} (hn : 0 < n) :
    AdelicBlockUnipotent K a b ≃ₜ AdelicBlockUnipotent K a b where
  toFun x := x ^ n
  invFun x := Multiplicative.ofAdd ((algebraMap K (Adeles K) ((n : K)⁻¹)) • Multiplicative.toAdd x)
  left_inv x := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd]
    rw [← Nat.cast_smul_eq_nsmul (Adeles K), smul_smul, ← map_natCast (algebraMap K (Adeles K)),
      ← map_mul, inv_mul_cancel₀ hnK, map_one, one_smul]
  right_inv x := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd]
    rw [← Nat.cast_smul_eq_nsmul (Adeles K), smul_smul, ← map_natCast (algebraMap K (Adeles K)),
      ← map_mul, mul_inv_cancel₀ hnK, map_one, one_smul]
  continuous_toFun := continuous_pow n
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_const_smul _).comp continuous_toAdd)

theorem powerMapOpenAtOne_adelicBlockUnipotent (a b : ℕ) {n : ℕ} (hn : 0 < n) :
    PowerMapOpenAtOne (AdelicBlockUnipotent K a b) n := by
  have h := (adelicBlockUnipotentPowerHomeomorph K a b hn).map_nhds_eq 1
  change Filter.map (fun x : AdelicBlockUnipotent K a b => x ^ n) (𝓝 1) = 𝓝 ((1 : _) ^ n) at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

variable (r)

theorem adelicBlockUnipotentHom_injective (h : a + b = r) :
    Function.Injective (adelicBlockUnipotentHom K r h) := by
  intro X Y hXY
  apply Multiplicative.toAdd.injective
  ext i j
  have := congrArg (fun g : AdelicGL K r =>
    g.val (finSumFinEquiv.trans (finCongr h) (Sum.inl i))
      (finSumFinEquiv.trans (finCongr h) (Sum.inr j))) hXY
  simpa [adelicBlockUnipotentHom, blockUnipotent_val, Matrix.reindex_apply] using this

/-- The adelic block unipotent group is isomorphic to the unipotent radical, the range of the
block unipotent homomorphism. -/
def adelicBlockUnipotentRangeEquiv (h : a + b = r) :
    AdelicBlockUnipotent K a b ≃* (adelicBlockUnipotentHom K r h).range :=
  MonoidHom.ofInjective (adelicBlockUnipotentHom_injective K r h)

instance adelicBlockUnipotentRange_isNilpotent (h : a + b = r) :
    Group.IsNilpotent (adelicBlockUnipotentHom K r h).range :=
  (Group.isNilpotent_congr (adelicBlockUnipotentRangeEquiv K r h)).mp inferInstance

theorem adelicBlockUnipotentRange_pow_bijective (h : a + b = r) {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun x : (adelicBlockUnipotentHom K r h).range => x ^ n) := by
  let f := adelicBlockUnipotentRangeEquiv K r h
  have hcomp : (fun x : (adelicBlockUnipotentHom K r h).range => x ^ n) =
      f ∘ (fun x => x ^ n) ∘ f.symm := by
    funext x
    simp only [Function.comp_apply, map_pow, MulEquiv.apply_symm_apply]
  rw [hcomp]
  exact f.bijective.comp ((adelicBlockUnipotentPowerHomeomorph K a b hn).bijective.comp
    f.symm.bijective)

end Radical

section Lifts

variable {E : Type v} [Group E] (p : E →* AdelicGL K r) (hsurj : Function.Surjective p)
  (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
  (hker : ∀ x, p x = 1 → x ^ n = 1)

include hcent in
theorem ker_le_center_of_central : p.ker ≤ Subgroup.center E := fun x hx =>
  Subgroup.mem_center_iff.mpr fun y => (hcent x hx y).symm

/-- The lift of the adelic unipotent radical of block shape `(a, b)` to `E`: the canonical power
splitting over the radical. -/
def unipotentLift (h : a + b = r) : AdelicBlockUnipotent K a b →* E :=
  (subgroupPowerSplitting (adelicBlockUnipotentHom K r h).range n p hsurj
    (adelicBlockUnipotentRange_pow_bijective K r h hn) (ker_le_center_of_central p hcent)
    hker).default.val.comp (adelicBlockUnipotentRangeEquiv K r h).toMonoidHom

theorem isUnipotentLift_unipotentLift (h : a + b = r) :
    IsUnipotentLift p h (unipotentLift p hsurj hcent hn hker h) := fun _ =>
  (subgroupPowerSplitting (adelicBlockUnipotentHom K r h).range n p hsurj
    (adelicBlockUnipotentRange_pow_bijective K r h hn) (ker_le_center_of_central p hcent)
    hker).default.property _

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem continuous_unipotentLift (hp : IsLocalHomeomorph p) (h : a + b = r) :
    Continuous (unipotentLift p hsurj hcent hn hker h) :=
  continuous_lift_of_isLocalHomeomorph hp (powerMapOpenAtOne_adelicBlockUnipotent K a b hn)
    (ker_le_center_of_central p hcent) hker (adelicBlockUnipotentHom K r h)
    ((continuous_blockUnipotent h).comp continuous_toAdd) _
    (isUnipotentLift_unipotentLift p hsurj hcent hn hker h)

variable {p} in
/-- For a surjective local homeomorphism `p` with central kernel killed by `n` and a lift `s` of
the rational points, the canonical lifts of the unipotent radicals form a lift family. -/
def UnipotentLiftFamily.ofLocalHomeomorph (s : RationalGL K r →* E)
    (hs : ∀ γ, p (s γ) = AdelicGL.rational K r γ) (hp : IsLocalHomeomorph p) :
    UnipotentLiftFamily p s :=
  UnipotentLiftFamily.ofCentralKernel hs hcent hn hker
    (fun h => unipotentLift p hsurj hcent hn hker h)
    (fun h => isUnipotentLift_unipotentLift p hsurj hcent hn hker h)
    (fun h => continuous_unipotentLift p hsurj hcent hn hker hp h)

end Lifts

end Langlands.Covering.GenuineAutomorphic

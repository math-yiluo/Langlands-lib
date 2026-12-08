import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.IwasawaProduct

/-!
# The decomposition `G = K Z_G(A) N_q` of a parabolic pair

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, all in
the unit group `𝔸ˣ`: let `q = exp H₀ = P.regularUnit`, `Z_G(A) = P.leviUnits` the image of the
centralizer of the split component, `N_q = P.contractUnits` the elements `g` of the image of `G`
with `q⁻ⁿ g qⁿ → 1`, and `Z_G(A) N_q = P.parabolicUnits`, a closed subgroup (module
`ParabolicContraction`). This module proves that every element of the image of `G` is `k s`
(and `s k`) with `k` in the image of the maximal compact subgroup `K` and `s ∈ Z_G(A) N_q`
(`exists_compact_mul_parabolicUnits`, `exists_parabolicUnits_mul_compact`), and that `k s = k' s'`
forces `k'⁻¹ k ∈ Z_G(A)` (`inv_mul_mem_leviUnits_of_mul_eq_mul`).

The infinitesimal statement is `𝔤 = V ⊕ 𝔨` with `V = compactComplement`, the sum of the
contracting vectors `contractLie` of `𝔤` and the `†`-fixed part `leviPLie` of `𝔩 = Z_𝔤(𝔞)`;
`V` lies in the Lie algebra of `Z_G(A) N_q` (`compactComplement_le_lieSubmodule`).
`V + 𝔨 = 𝔤` (`coe_mem_compactComplement_sup`) comes from the eigenspace decomposition of `ad H₀`
(`iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top`), and `V ∩ 𝔨 = 0`
(`disjoint_compactComplement`) from the positive trace form `B = involutionTraceForm R.dagger`,
for which contracting vectors are orthogonal to the centralizer of `q` and to the `†`-images of
contracting vectors. The local product decomposition `IsExpLieAlgebra.exists_exp_mul_exp` then
shows that the set of products `s k` is open in the image of `G`; it is closed because `Z_G(A) N_q`
is closed and `K` compact, so it contains each `exp (t X)`, and the Cartan decomposition
`G = K exp 𝔭` gives all of `G`. This is the argument of `exists_iwasawaAN_mul_compact` in the
module `IwasawaProduct`, with `V` in place of `𝔞 ⊕ 𝔫`.

The decomposition `G = K M A N` of a parabolic subgroup `MAN`, which gives the compact picture
of induced representations (Knapp, *Representation Theory of Semisimple Groups*, 1986, Ch. VII,
§1), follows from the Iwasawa decomposition; this module proves the decomposition with the group
`Z_G(A) N_q` directly, by the argument above.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Topology

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A skew element of `𝔤` lies in the Lie algebra `𝔨` of the maximal compact subgroup. -/
theorem mem_compactLieAlgebra_of_dagger_eq_neg {x : 𝔸} (hx : x ∈ R.lieAlgebra)
    (h : R.dagger x = -x) : x ∈ R.compactLieAlgebra := by
  rw [R.compactLieAlgebra_eq_map_realKAlgebra]
  exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Every element of `𝔨` is skew for `†`. -/
theorem dagger_eq_neg_of_mem_compactLieAlgebra {x : 𝔸} (hx : x ∈ R.compactLieAlgebra) :
    R.dagger x = -x := by
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hx
  obtain ⟨X, hX, rfl⟩ := hx
  exact hX

/-- `𝔨 ⊆ 𝔤` in the ambient algebra. -/
theorem compactLieAlgebra_le_lieAlgebra : R.compactLieAlgebra ≤ R.lieAlgebra.toSubmodule := by
  rw [R.compactLieAlgebra_eq_map_realKAlgebra]
  exact fun _ ⟨X, _, hX⟩ => hX ▸ X.property

end RealReductiveGroup

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## A complement of `𝔨` inside the Lie algebra of `Z_G(A) N_q` -/

/-- The `†`-fixed part `𝔩 ∩ 𝔭` of `𝔩 = Z_𝔤(𝔞)`. -/
def leviPLie : Submodule ℝ 𝔸 where
  carrier := {X | X ∈ P.leviLie ∧ R.dagger X = X}
  add_mem' {X Y} hX hY :=
    ⟨P.leviLie.add_mem hX.1 hY.1, by rw [R.dagger.linear.map_add, hX.2, hY.2]⟩
  zero_mem' := ⟨P.leviLie.zero_mem, R.dagger.linear.map_zero⟩
  smul_mem' c X hX := ⟨P.leviLie.smul_mem c hX.1, by rw [R.dagger.linear.map_smul, hX.2]⟩

/-- The vectors of `𝔤` contracted by conjugation by the inverse powers of `q = exp H₀`. -/
def contractLie : Submodule ℝ 𝔸 :=
  R.lieAlgebra.toSubmodule ⊓ contractionSpace P.regularUnit

/-- `V = (𝔤 ∩ contracting vectors) + (𝔩 ∩ 𝔭)`, a complement of `𝔨` in `𝔤` inside the Lie
algebra of `Z_G(A) N_q`. -/
def compactComplement : Submodule ℝ 𝔸 :=
  P.contractLie ⊔ P.leviPLie

/-- `q = exp H₀` commutes with `𝔩 = Z_𝔤(𝔞)`, since `H₀ ∈ 𝔞`. -/
theorem commute_regularUnit_of_mem_leviLie {X : 𝔸} (hX : X ∈ P.leviLie) :
    Commute (P.regularUnit : 𝔸) X := by
  rw [coe_regularUnit]
  exact (hX.2 _ P.regular_mem).symm.exp_left

/-- `V ⊆ 𝔤`. -/
theorem compactComplement_le_lieAlgebra : P.compactComplement ≤ R.lieAlgebra.toSubmodule :=
  sup_le inf_le_left fun _ hX => hX.1.1

/-- **`𝔤 = V + 𝔨`**: decompose `X ∈ 𝔤` along the eigenspaces of `ad H₀` as `A + Z + Y†` with `A`
and `Y` in the positive eigenspaces and `[H₀, Z] = 0`; then
`X = (A + Y + ½(Z + Z†)) + (½(Z - Z†) + (Y† - Y))`. -/
theorem coe_mem_compactComplement_sup (X : R.lieAlgebra) :
    (X : 𝔸) ∈ P.compactComplement ⊔ R.compactLieAlgebra := by
  let H := P.regularLie
  have hH : H ∈ R.pSpace := R.mem_pSpace.mpr P.dagger_regular
  let n := R.iwasawaNilpotentSpace H
  let c := (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace 0
  have hspan : n ⊔ c ⊔ n.map R.daggerLie = ⊤ :=
    R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top hH
  have hmem : X ∈ n ⊔ c ⊔ n.map R.daggerLie := by rw [hspan]; trivial
  obtain ⟨U, hU, V, ⟨Y, hY, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨A, hA, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hU
  have hn : ∀ W ∈ n, (W : 𝔸) ∈ P.contractLie := fun W hW =>
    ⟨W.2, (R.contractionSpace_comap_lieAlgebra hH).ge hW⟩
  have hcZ : P.regular * Z = Z * P.regular := by
    have he := congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) (Module.End.mem_eigenspace_iff.mp hZ)
    change P.regular * Z - Z * P.regular = (0 : ℝ) • (Z : 𝔸) at he
    exact sub_eq_zero.mp (by simpa only [zero_smul] using he)
  have hZl : (Z : 𝔸) ∈ P.leviLie :=
    ⟨Z.2, fun H' hH' => (P.regular_spec Z Z.2 hcZ H' hH').symm⟩
  have hsplit : ((A + Z + R.daggerLie Y : R.lieAlgebra) : 𝔸) =
      ((A : 𝔸) + Y + (1 / 2 : ℝ) • ((Z : 𝔸) + R.dagger Z)) +
        ((1 / 2 : ℝ) • ((Z : 𝔸) - R.dagger Z) + (R.dagger Y - Y)) := by
    change (A : 𝔸) + Z + R.dagger (Y : 𝔸) = _
    module
  rw [hsplit]
  refine Submodule.add_mem_sup ?_ ?_
  · refine P.compactComplement.add_mem (P.compactComplement.add_mem ?_ ?_) ?_
    · exact Submodule.mem_sup_left (hn A hA)
    · exact Submodule.mem_sup_left (hn Y hY)
    · refine Submodule.mem_sup_right ⟨P.leviLie.smul_mem _
        (P.leviLie.add_mem hZl (P.dagger_mem_leviLie hZl)), ?_⟩
      rw [R.dagger.linear.map_smul, R.dagger.linear.map_add, R.dagger.apply_apply, add_comm]
  · refine R.compactLieAlgebra.add_mem ?_ ?_
    · refine R.mem_compactLieAlgebra_of_dagger_eq_neg (R.lieAlgebra.smul_mem _
        (R.lieAlgebra.sub_mem Z.2 (R.dagger_mem_lieAlgebra Z.2))) ?_
      rw [R.dagger.linear.map_smul, R.dagger.linear.map_sub, R.dagger.apply_apply, ← smul_neg,
        neg_sub]
    · refine R.mem_compactLieAlgebra_of_dagger_eq_neg
        (R.lieAlgebra.sub_mem (R.dagger_mem_lieAlgebra Y.2) Y.2) ?_
      rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

/-- **`V ∩ 𝔨 = 0`**: for `v = w + e` with `w` contracting and `e ∈ 𝔩 ∩ 𝔭`, `v† = -v` forces
`B(v, e) = 0`, hence `B(e, e) = 0`, and then `B(w, w) = -B(w, w†) = 0`. -/
theorem disjoint_compactComplement : Disjoint P.compactComplement R.compactLieAlgebra := by
  rw [Submodule.disjoint_def]
  intro v hv hk
  have hk' := R.dagger_eq_neg_of_mem_compactLieAlgebra hk
  obtain ⟨w, hw, e, he, rfl⟩ := Submodule.mem_sup.mp hv
  let B := involutionTraceForm R.dagger
  have hq := P.dagger_units_regularUnit
  have hwc : w ∈ contractionSpace P.regularUnit := hw.2
  have hec : Commute (P.regularUnit : 𝔸) e := P.commute_regularUnit_of_mem_leviLie he.1
  have h1 : B (w + e) e = 0 := by
    have h := involutionTraceForm_dagger R (w + e) e
    rw [hk', he.2, map_neg, LinearMap.neg_apply] at h
    change -B (w + e) e = B (w + e) e at h
    linarith
  have he0 : e = 0 := by
    apply eq_zero_of_involutionTraceForm_self R
    have h2 : B w e = 0 := involutionTraceForm_eq_zero_of_commute R.dagger hq hwc hec
    rw [map_add, LinearMap.add_apply, h2, zero_add] at h1
    exact h1
  subst he0
  rw [add_zero] at hk' ⊢
  apply eq_zero_of_involutionTraceForm_self R
  have h3 : B w (R.dagger w) = 0 := involutionTraceForm_eq_zero_of_contraction R.dagger hq hwc hwc
  rw [hk', map_neg, neg_eq_zero] at h3
  exact h3

/-- `V` lies in the Lie algebra of the closed group `Z_G(A) N_q`. -/
theorem compactComplement_le_lieSubmodule :
    P.compactComplement ≤ lieSubmodule P.parabolicUnits P.isClosed_parabolicUnits := by
  refine sup_le (fun X hX => ?_) (fun X hX => ?_)
  · refine (mem_lieSubmodule P.isClosed_parabolicUnits).mpr fun t => ?_
    exact P.contractUnits_le_parabolicUnits (P.expUnit_mem_contractUnits
      (R.lieAlgebra.smul_mem t hX.1) ((contractionSpace _).smul_mem t hX.2))
  · refine (mem_lieSubmodule P.isClosed_parabolicUnits).mpr fun t => ?_
    exact P.leviUnits_le_parabolicUnits (P.expUnit_mem_leviUnits
      (R.lieAlgebra.smul_mem t hX.1.1) fun H hH => (hX.1.2 H hH).smul_left t)

/-! ## The global decomposition -/

private theorem exists_parabolicUnits_mul_compact_nhd :
    ∃ O : Set 𝔸, IsOpen O ∧ (1 : 𝔸) ∈ O ∧
      ∀ g ∈ R.toUnits.range, (g : 𝔸) ∈ O →
        g ∈ (P.parabolicUnits : Set 𝔸ˣ) * (R.compactToUnits.range : Set 𝔸ˣ) := by
  have hsup : R.lieAlgebra.toSubmodule ≤ P.compactComplement ⊔ R.compactLieAlgebra :=
    fun x hx => P.coe_mem_compactComplement_sup ⟨x, hx⟩
  obtain ⟨O, α, β, hO, h1, _, _, hαβ, hprod⟩ :=
    R.isExpLieAlgebra.exists_exp_mul_exp P.compactComplement_le_lieAlgebra
      R.compactLieAlgebra_le_lieAlgebra hsup P.disjoint_compactComplement
  refine ⟨O, hO, h1, fun g hg hgO => ?_⟩
  refine ⟨expUnit 𝔸 (α g), ?_, expUnit 𝔸 (β g), ?_, Units.ext (hprod g hg hgO)⟩
  · exact (isExpLieAlgebra_of_isClosed _ P.isClosed_parabolicUnits).expUnit_mem _
      (P.compactComplement_le_lieSubmodule (hαβ g).1)
  · exact (isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range).expUnit_mem _
      (hαβ g).2

/-- **`G = Z_G(A) N_q K`** in the unit group: every element of the image of `G` is `s k` with
`s ∈ Z_G(A) N_q` and `k` in the image of `K`. The set of such elements is closed (`Z_G(A) N_q`
closed, `K` compact) and open (by the local product decomposition `𝔤 = V ⊕ 𝔨`), and every
`exp X` is connected to `1` inside it; then the Cartan decomposition `G = K exp 𝔭` applies. -/
theorem exists_parabolicUnits_mul_compact {g : 𝔸ˣ} (hg : g ∈ R.toUnits.range) :
    ∃ s ∈ P.parabolicUnits, ∃ k ∈ R.compactToUnits.range, s * k = g := by
  let S := P.parabolicUnits
  let K := R.compactToUnits.range
  let C := (R.toUnits : G → 𝔸ˣ) ⁻¹' ((S : Set 𝔸ˣ) * (K : Set 𝔸ˣ))
  have hK : IsCompact (K : Set 𝔸ˣ) := by
    let : CompactSpace R.maximalCompact :=
      isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
    exact isCompact_range R.isClosedEmbedding_compactToUnits.continuous
  have hClosed : IsClosed C :=
    (P.isClosed_parabolicUnits.mul_right_of_isCompact hK).preimage R.isEmbedding.continuous
  obtain ⟨O, hO, h1, hlocal⟩ := P.exists_parabolicUnits_mul_compact_nhd
  have hOpen : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨s, hs, k, hk, hsk⟩
    let L : G → 𝔸ˣ := fun z => s⁻¹ * R.toUnits z * k⁻¹
    have hL : Continuous L :=
      (continuous_const.mul R.isEmbedding.continuous).mul continuous_const
    have hx : (L x : 𝔸) ∈ O := by
      change ((s⁻¹ * R.toUnits x * k⁻¹ : 𝔸ˣ) : 𝔸) ∈ O
      rw [← hsk, inv_mul_cancel_left, mul_inv_cancel, Units.val_one]
      exact h1
    filter_upwards [(hO.preimage (Units.continuous_val.comp hL)).mem_nhds hx] with z hz
    have hzL : L z ∈ R.toUnits.range :=
      R.toUnits.range.mul_mem
        (R.toUnits.range.mul_mem (R.toUnits.range.inv_mem (P.parabolicUnits_le_range hs))
          ⟨z, rfl⟩) (R.toUnits.range.inv_mem (R.compactToUnits_range_le hk))
    obtain ⟨p, hp, q, hq, hpq⟩ := hlocal (L z) hzL hz
    refine ⟨s * p, S.mul_mem hs hp, q * k, K.mul_mem hq hk, ?_⟩
    change p * q = L z at hpq
    change (s * p) * (q * k) = R.toUnits z
    rw [mul_assoc, ← mul_assoc p, hpq]
    simp [L, mul_assoc]
  have hexp (X : R.lieAlgebra) : R.exp X ∈ C := by
    let f : ℝ → G := fun t => R.exp (t • X)
    have hf : Continuous f := R.continuous_exp.comp (continuous_id.smul continuous_const)
    have h0 : 0 ∈ f ⁻¹' C := by
      change R.toUnits (R.exp ((0 : ℝ) • X)) ∈ (S : Set 𝔸ˣ) * (K : Set 𝔸ˣ)
      rw [zero_smul, R.exp_zero, map_one]
      exact ⟨1, S.one_mem, 1, K.one_mem, one_mul 1⟩
    have hall : f ⁻¹' C = Set.univ :=
      IsClopen.eq_univ ⟨hClosed.preimage hf, hOpen.preimage hf⟩ ⟨0, h0⟩
    have hmem : (1 : ℝ) ∈ f ⁻¹' C := hall ▸ Set.mem_univ _
    change R.exp ((1 : ℝ) • X) ∈ C at hmem
    rwa [one_smul] at hmem
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := cartanDecomposition 𝔸 G R
  obtain ⟨⟨k, X⟩, h⟩ := Φ.surjective x⁻¹
  rw [hΦ] at h
  change (k : G) * R.exp (X : R.lieAlgebra) = x⁻¹ at h
  have hx : x = R.exp (-(X : R.lieAlgebra)) * ((k⁻¹ : R.maximalCompact) : G) := by
    rw [R.exp_neg, Subgroup.coe_inv, ← mul_inv_rev, h, inv_inv]
  obtain ⟨s, hs, k', hk', hsk⟩ := hexp (-(X : R.lieAlgebra))
  refine ⟨s, hs, k' * R.compactToUnits k⁻¹, K.mul_mem hk' ⟨k⁻¹, rfl⟩, ?_⟩
  change s * k' = R.toUnits (R.exp (-(X : R.lieAlgebra))) at hsk
  change s * (k' * R.compactToUnits k⁻¹) = R.toUnits x
  rw [← mul_assoc, hsk, hx, map_mul, R.compactToUnits_apply]

/-- **`G = K Z_G(A) N_q`** in the unit group. -/
theorem exists_compact_mul_parabolicUnits {g : 𝔸ˣ} (hg : g ∈ R.toUnits.range) :
    ∃ k ∈ R.compactToUnits.range, ∃ s ∈ P.parabolicUnits, k * s = g := by
  obtain ⟨s, hs, k, hk, h⟩ := P.exists_parabolicUnits_mul_compact (R.toUnits.range.inv_mem hg)
  exact ⟨k⁻¹, R.compactToUnits.range.inv_mem hk, s⁻¹, P.parabolicUnits.inv_mem hs, by
    rw [← mul_inv_rev, h, inv_inv]⟩

/-- **Uniqueness up to `K ∩ Z_G(A)`**: if `k s = k' s'` with `k, k'` in the image of `K` and
`s, s' ∈ Z_G(A) N_q`, then `k'⁻¹ k = s' s⁻¹` lies in `Z_G(A)`. -/
theorem inv_mul_mem_leviUnits_of_mul_eq_mul {k k' s s' : 𝔸ˣ} (hk : k ∈ R.compactToUnits.range)
    (hk' : k' ∈ R.compactToUnits.range) (hs : s ∈ P.parabolicUnits)
    (hs' : s' ∈ P.parabolicUnits) (h : k * s = k' * s') : k'⁻¹ * k ∈ P.leviUnits := by
  have e : k'⁻¹ * k = s' * s⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  apply P.mem_leviUnits_of_mem_compact
  · rw [e]
    exact P.parabolicUnits.mul_mem hs' (P.parabolicUnits.inv_mem hs)
  · exact R.compactToUnits.range.mul_mem (R.compactToUnits.range.inv_mem hk') hk

end ParabolicPair

end Langlands.RealReductive

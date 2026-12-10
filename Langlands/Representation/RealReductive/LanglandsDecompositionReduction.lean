import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.LanglandsDecompositionReductionStatement

/-!
# The Langlands decomposition from the connectedness of torus centralizers

For a linear real reductive group `G` of inner type and a parabolic pair `P`, this module proves
the four clauses of `LanglandsDecompositionStatement` from `TorusCentralizerStatement`:

* `P_A = P` (`ParabolicPair.inductionSubgroup_eq_parabolicSubgroup`): write `g ∈ P` as `k z n`
  with `k ∈ K`, `z ∈ Z_G(A)`, `n ∈ N`; then `k ∈ K ∩ P` centralizes `𝔞`
  (`ParabolicPair.mem_leviSubgroup_of_mem_maximalCompact`);
* `Z_G(A) = P ∩ θ(P)` (`ParabolicPair.leviSubgroup_eq_inf_map_cartan`): `Z_G(A)` is `θ`-stable;
  conversely `g ∈ P ∩ θ(P)` is `z n`, `Ad(n)` preserves `𝔭 ∩ 𝔭† = 𝔩`, and an element `n` of
  `N` with `Ad(n) H ∈ 𝔩` fixes `H`, since `H - Ad(n) H` is both contracted by `Ad(q⁻ᵐ)` and fixed
  by it;
* the inner type and the connected real points of `Z_G(A)` (`ParabolicPair.leviGroup_isInnerType`,
  `ParabolicPair.leviGroup_isConnectedRealPoints`).

`langlandsDecomposition_of_torusCentralizer` combines them into a proof of
`LanglandsDecompositionReductionStatement`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- `Ad(θ g) (x†) = (Ad(g) x)†`. -/
theorem ad_cartan_dagger (g : G) (x : 𝔸) :
    R.ad (R.cartan g) (R.dagger x) = R.dagger (R.ad g x) := by
  rw [R.ad_apply, R.ad_apply, R.toUnits_cartan, ← map_inv R.cartanUnits (R.toUnits g),
    R.cartanUnits_val, R.cartanUnits_val, inv_inv, R.dagger.apply_mul, R.dagger.apply_mul,
    mul_assoc]

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem leviSubgroup_le_parabolicSubgroup : P.leviSubgroup ≤ P.parabolicSubgroup :=
  le_trans le_sup_left (centralizerRealReductive 𝔸 G R P).2.2.2.2.2.1

theorem nilradicalSubgroup_le_parabolicSubgroup :
    P.nilradicalSubgroup ≤ P.parabolicSubgroup :=
  le_trans le_sup_right (centralizerRealReductive 𝔸 G R P).2.2.2.2.2.1

/-- `Z_G(A)` is stable under the Cartan involution. -/
theorem cartan_mem_leviSubgroup {z : G} (hz : z ∈ P.leviSubgroup) :
    R.cartan z ∈ P.leviSubgroup := by
  refine P.mem_leviSubgroup.mpr fun H hH => ?_
  conv_lhs => rw [← P.dagger_eq H hH]
  rw [R.ad_cartan_dagger, P.mem_leviSubgroup.mp hz H hH, P.dagger_eq H hH]

theorem leviSubgroup_le_map_cartan :
    P.leviSubgroup ≤ P.parabolicSubgroup.map R.cartan.toMonoidHom :=
  fun z hz => ⟨R.cartan z,
    P.leviSubgroup_le_parabolicSubgroup (P.cartan_mem_leviSubgroup hz), R.cartan_cartan z⟩

section Contraction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- An element `n ∈ N` with `Ad(n) H ∈ 𝔩` for some `H ∈ 𝔩` fixes `H`: with `u = n` in `𝔸`, the
element `H - Ad(n) H = Ad(n) H (u - 1) - (u - 1) H` commutes with `q = exp H₀` and lies in the
space contracted by `Ad(q⁻ᵐ)`, so it is orthogonal to itself. -/
theorem ad_eq_self_of_mem_nilradicalSubgroup {n : G} (hn : n ∈ P.nilradicalSubgroup) {H : 𝔸}
    (hH : H ∈ P.leviLie) (hnH : R.ad n H ∈ P.leviLie) : R.ad n H = H := by
  have hw : ((R.toUnits n : 𝔸ˣ) : 𝔸) - 1 ∈ contractionSpace P.regularUnit :=
    (mem_contractionSubgroup_iff_sub_one.mp
      (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
  have hHu : R.ad n H * ((R.toUnits n : 𝔸ˣ) : 𝔸) = ((R.toUnits n : 𝔸ˣ) : 𝔸) * H := by
    rw [R.ad_apply, mul_assoc _ _ ((R.toUnits n : 𝔸ˣ) : 𝔸), Units.inv_mul, mul_one]
  have hx : H - R.ad n H = R.ad n H * (((R.toUnits n : 𝔸ˣ) : 𝔸) - 1) -
      (((R.toUnits n : 𝔸ˣ) : 𝔸) - 1) * H := by
    rw [mul_sub, sub_mul, hHu, mul_one, one_mul]
    abel
  have hxW : H - R.ad n H ∈ contractionSpace P.regularUnit := by
    rw [hx]
    exact Submodule.sub_mem _
      (mul_mem_contractionSpace_of_commute hw (P.commute_regularUnit_of_mem_leviLie hnH))
      (mem_contractionSpace_mul_of_commute hw (P.commute_regularUnit_of_mem_leviLie hH))
  have hxq : Commute (P.regularUnit : 𝔸) (H - R.ad n H) :=
    (P.commute_regularUnit_of_mem_leviLie hH).sub_right
      (P.commute_regularUnit_of_mem_leviLie hnH)
  have h0 := involutionTraceForm_eq_zero_of_commute R.dagger P.dagger_units_regularUnit hxW hxq
  exact (sub_eq_zero.mp (R.eq_zero_of_involutionTraceForm_self_le h0.le)).symm

end Contraction

/-- **`P_A = P`** for `G` of inner type. -/
theorem inductionSubgroup_eq_parabolicSubgroup (hA : AdjointTorusCentralizerStatement.{u})
    (hR : R.IsInnerType) : P.inductionSubgroup = P.parabolicSubgroup := by
  refine le_antisymm (centralizerRealReductive 𝔸 G R P).2.2.2.2.2.1 fun g hg => ?_
  obtain ⟨k, hk, z, hz, n, hn, rfl⟩ := P.exists_eq_mul_mul_leviSubgroup g
  have hkp : k ∈ P.parabolicSubgroup := by
    have hzn : z * n ∈ P.parabolicSubgroup := P.parabolicSubgroup.mul_mem
      (P.leviSubgroup_le_parabolicSubgroup hz) (P.nilradicalSubgroup_le_parabolicSubgroup hn)
    have h := P.parabolicSubgroup.mul_mem hg (P.parabolicSubgroup.inv_mem hzn)
    rwa [show k * z * n * (z * n)⁻¹ = k by group] at h
  have hkl := P.mem_leviSubgroup_of_mem_maximalCompact hA hR hk hkp
  exact P.inductionSubgroup.mul_mem
    (P.inductionSubgroup.mul_mem (P.leviSubgroup_le_inductionSubgroup hkl)
      (P.leviSubgroup_le_inductionSubgroup hz))
    (P.nilradicalSubgroup_le_inductionSubgroup hn)

/-- **`Z_G(A) = P ∩ θ(P)`** for `G` of inner type. -/
theorem leviSubgroup_eq_inf_map_cartan (hA : AdjointTorusCentralizerStatement.{u})
    (hR : R.IsInnerType) :
    P.leviSubgroup = P.parabolicSubgroup ⊓ P.parabolicSubgroup.map R.cartan.toMonoidHom := by
  refine le_antisymm (le_inf P.leviSubgroup_le_parabolicSubgroup P.leviSubgroup_le_map_cartan) ?_
  rintro g ⟨hg, hgθ⟩
  have hgi : g ∈ P.inductionSubgroup := (P.inductionSubgroup_eq_parabolicSubgroup hA hR).ge hg
  have hgs : g ∈ ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G) := hgi
  rw [(centralizerRealReductive 𝔸 G R P).2.2.2.1] at hgs
  obtain ⟨z, hz, n, hn, rfl⟩ := Set.mem_mul.mp hgs
  have hnθ : n ∈ P.parabolicSubgroup.map R.cartan.toMonoidHom := by
    have h := (P.parabolicSubgroup.map R.cartan.toMonoidHom).mul_mem
      ((P.parabolicSubgroup.map R.cartan.toMonoidHom).inv_mem (P.leviSubgroup_le_map_cartan hz))
      hgθ
    rwa [inv_mul_cancel_left] at h
  obtain ⟨p, hp, hpn⟩ := Subgroup.mem_map.mp hnθ
  have hθn : R.cartan n ∈ P.parabolicSubgroup := by
    rw [← hpn]
    simpa using hp
  have hnp := P.nilradicalSubgroup_le_parabolicSubgroup hn
  have hnz : n ∈ P.leviSubgroup := by
    refine P.mem_leviSubgroup.mpr fun H hH => ?_
    have hHl := P.splitPart_le_leviLie hH
    refine P.ad_eq_self_of_mem_nilradicalSubgroup hn hHl
      (P.mem_leviLie_of_mem_parabolicSubalgebra
        (P.ad_mem_parabolicSubalgebra hnp (P.leviLie_le_parabolicSubalgebra hHl)) ?_)
    rw [← R.ad_cartan_dagger]
    exact P.ad_mem_parabolicSubalgebra hθn
      (P.leviLie_le_parabolicSubalgebra (P.dagger_mem_leviLie hHl))
  exact P.leviSubgroup.mul_mem hz hnz

end ParabolicPair

/-- **The Langlands decomposition for groups of inner type**, from the connectedness of torus
centralizers: `TorusCentralizerStatement` implies `LanglandsDecompositionStatement`
(`LanglandsDecompositionReductionStatement`). -/
theorem langlandsDecomposition_of_torusCentralizer :
    LanglandsDecompositionReductionStatement.{u, v} := by
  intro h 𝔸 _ _ _ _ _ G _ _ _ R P hR
  exact ⟨P.inductionSubgroup_eq_parabolicSubgroup h.1 hR,
    P.leviSubgroup_eq_inf_map_cartan h.1 hR, P.leviGroup_isInnerType h.1 hR,
    P.leviGroup_isConnectedRealPoints h.2⟩

end Langlands.RealReductive

import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Global.PositiveRealTorusLog

/-! # Power splittings of finite central coverings

The canonical splitting on a nilpotent group with unique roots and locally open powers
lifts homomorphisms to a finite central covering. The positive real torus has the
required powers in logarithmic coordinates. -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.KazhdanPatterson (PowerMapOpenAtOne)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}

omit [IsAffine G.X.left] in
/-- A continuous homomorphism from a nilpotent group with bijective positive powers
that preserve the identity neighborhood filter lifts uniquely through a finite central
covering. -/
theorem IsFiniteCentralCovering.existsUnique_lift_of_powers (hπ : IsFiniteCentralCovering π)
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group.IsNilpotent H]
    (j : H →* AdelicGroupPoints F G) (hj : Continuous j)
    (hbij : ∀ n : ℕ, 0 < n → Function.Bijective (fun x : H => x ^ n))
    (hopen : ∀ n : ℕ, 0 < n → PowerMapOpenAtOne H n) :
    ∃! s : H →* E, Continuous s ∧ ∀ x, π (s x) = j x := by
  let n := Nat.card π.ker
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hn : 0 < n := Nat.card_pos
  have hker (z : E) (hz : z ∈ π.ker) : z ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (π.ker.orderOf_dvd_natCard hz)
  let first := MonoidHom.fst H E
  let second := MonoidHom.snd H E
  let pullback := (j.comp first).eqLocus (π.comp second)
  let q := first.comp pullback.subtype
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z, hz⟩ := hπ.surjective (j x)
    exact ⟨⟨(x, z), hz.symm⟩, rfl⟩
  have hsnd (z : pullback) (hz : z ∈ q.ker) : z.val.2 ∈ π.ker := by
    have hfirst : z.val.1 = 1 := MonoidHom.mem_ker.mp hz
    have hzpair : j z.val.1 = π z.val.2 := z.property
    rw [MonoidHom.mem_ker, ← hzpair, hfirst, map_one]
  have hcentral : q.ker ≤ Subgroup.center pullback := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    have hfirst : z.val.1 = 1 := MonoidHom.mem_ker.mp hz
    refine Prod.ext (by change y.val.1 * z.val.1 = z.val.1 * y.val.1; simp [hfirst]) ?_
    exact Subgroup.mem_center_iff.mp (hπ.ker_le_center (hsnd z hz)) y.val.2
  have hpower (z : pullback) (hz : z ∈ q.ker) : z ^ n = 1 := by
    have hfirst : z.val.1 = 1 := MonoidHom.mem_ker.mp hz
    apply Subtype.ext
    refine Prod.ext (by change z.val.1 ^ n = 1; simp [hfirst]) (hker _ (hsnd z hz))
  let sectionHom := nilpotentPowerSection n q hq (hbij n hn) hcentral hpower
  let lift := (second.comp pullback.subtype).comp sectionHom
  have hproj (x : H) : π (lift x) = j x := by
    have hpair : j (q (sectionHom x)) = π (lift x) := (sectionHom x).property
    rw [← hpair, nilpotentPowerSection_projects]
  refine ⟨lift, ⟨GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph
    hπ.isCoveringMap.isLocalHomeomorph (hopen n hn) hπ.ker_le_center hker j hj lift hproj,
    hproj⟩, ?_⟩
  intro t ht
  ext x
  obtain ⟨y, rfl⟩ := (hbij n hn).surjective x
  rw [map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n π hπ.ker_le_center hker ((ht.2 y).trans (hproj y).symm)

open Langlands.Global.PositiveRealTorus

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Positive powers on the intrinsic positive real torus are homeomorphisms. -/
private def positivePowerHomeomorph [IsTopologicalGroup (intrinsicSubgroup F T)]
    {I : Type u} [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) {n : ℕ} (hn : 0 < n) :
    intrinsicSubgroup F T ≃ₜ intrinsicSubgroup F T := by
  let log := positiveLogEquiv F T I e
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog (x : intrinsicSubgroup F T) : (log (x ^ n)).toAdd = (n : ℝ) • (log x).toAdd := by
    rw [map_pow, toAdd_pow, Nat.cast_smul_eq_nsmul]
  have hcontinuous : Continuous (fun x : intrinsicSubgroup F T =>
      (n : ℝ)⁻¹ • (log x).toAdd) :=
    (continuous_const : Continuous (fun _ : intrinsicSubgroup F T => (n : ℝ)⁻¹)).smul
      (show Continuous (fun x => (log x).toAdd) from log.continuous)
  refine {
    toFun := fun x => x ^ n
    invFun := fun x => log.symm (Multiplicative.ofAdd ((n : ℝ)⁻¹ • (log x).toAdd))
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_id.pow n
    continuous_invFun := log.symm.continuous.comp hcontinuous
  }
  · intro x
    apply log.injective
    apply Multiplicative.toAdd.injective
    change (log (log.symm (Multiplicative.ofAdd ((n : ℝ)⁻¹ • (log (x ^ n)).toAdd)))).toAdd =
      (log x).toAdd
    rw [log.apply_symm_apply, toAdd_ofAdd, hlog, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · intro x
    apply log.injective
    apply Multiplicative.toAdd.injective
    change (log (log.symm (Multiplicative.ofAdd ((n : ℝ)⁻¹ • (log x).toAdd)) ^ n)).toAdd =
      (log x).toAdd
    rw [hlog, log.apply_symm_apply, toAdd_ofAdd, smul_smul, mul_inv_cancel₀ hn', one_smul]

/-- The intrinsic positive real subgroup of a split torus has a unique continuous
homomorphic lift of its given map to `G(𝔸)` through any finite central covering. -/
def PositiveRealTorusLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ G),
    IsSplitTorus T.toGrp →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G), IsFiniteCentralCovering π →
      ∃! s : intrinsicSubgroup F T →* E,
        Continuous s ∧ ∀ x, π (s x) = map F T.toGrp G iT x

/-- Use logarithmic coordinates for the power hypotheses in the lifting theorem. -/
theorem positiveRealTorusLift : PositiveRealTorusLiftStatement.{u, v} := by
  classical
  intro F _ _ G _ T iT hT E _ _ _ π hπ
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite I
  let log := positiveLogEquiv F T I e
  let : IsTopologicalGroup (intrinsicSubgroup F T) :=
    log.toHomeomorph.isInducing.isTopologicalGroup log
  let j := (map F T.toGrp G iT).toMonoidHom.comp (intrinsicSubgroup F T).subtype
  refine hπ.existsUnique_lift_of_powers j ((map F T.toGrp G iT).continuous.comp
    continuous_subtype_val) (fun n hn => (positivePowerHomeomorph e hn).bijective) ?_
  intro n hn
  have hp := (positivePowerHomeomorph e hn).map_nhds_eq 1
  change Filter.map (fun x : intrinsicSubgroup F T => x ^ n) (𝓝 1) =
    𝓝 ((1 : intrinsicSubgroup F T) ^ n) at hp
  simpa only [PowerMapOpenAtOne, one_pow] using hp

end Langlands.Covering.CentralCover

import Langlands.Representation.RealReductive.CentralizerHullProof
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction

/-! # The real reductive centralizer and the parabolic product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Filter
open scoped Pointwise Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem mem_zeroRootSpace_iff {X : 𝔸} :
    X ∈ P.rootSpace 0 ↔ X ∈ R.lieAlgebra ∧ ∀ H : P.splitPart, Commute (H : 𝔸) X := by
  simp only [rootSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.zero_apply,
    zero_smul, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    sub_zero, sub_eq_zero, Commute, SemiconjBy]
  rfl

private theorem ad_eq_unitConjugation (g : G) (X : 𝔸) :
    R.ad g X = unitConjugation (R.toUnits g) X :=
  R.ad_apply g X

private theorem ad_mem_lieAlgebra (g : G) {X : 𝔸} (hX : X ∈ R.lieAlgebra) :
    R.ad g X ∈ R.lieAlgebra := by
  rw [R.ad_apply, ← R.coe_adjoint_apply g ⟨X, hX⟩]
  exact (R.adjoint g ⟨X, hX⟩).property

private theorem regularConjugation_eq_self {X : 𝔸} (hX : X ∈ P.rootSpace 0) (m : ℕ) :
    unitConjugation (P.regularUnit ^ m)⁻¹ X = X := by
  have h : Commute (P.regularUnit : 𝔸) X := by
    rw [P.coe_regularUnit]
    exact ((P.mem_zeroRootSpace_iff.mp hX).2 P.regularElement).exp_left
  have hm : Commute (↑(P.regularUnit ^ m) : 𝔸) X := by
    simpa only [Units.val_pow_eq_pow_val] using h.pow_left m
  exact unitConjugation_eq_self hm.units_inv_left

private theorem mem_parabolicSubalgebra_iff_limit {X : 𝔸} :
    X ∈ P.parabolicSubalgebra ↔ X ∈ R.lieAlgebra ∧
      ∃ Y ∈ P.rootSpace 0,
        Tendsto (fun m : ℕ => unitConjugation (P.regularUnit ^ m)⁻¹ X) atTop (𝓝 Y) := by
  constructor
  · intro h
    obtain ⟨Y, hY, W, hW, rfl⟩ := Submodule.mem_sup.mp h
    have hW' := P.nilradical_eq_lieAlgebra_inf_contractionSpace ▸ hW
    refine ⟨R.lieAlgebra.add_mem (P.mem_zeroRootSpace_iff.mp hY).1 hW'.1, Y, hY, ?_⟩
    have hlim := mem_contractionSpace.mp hW'.2
    simpa only [map_add, P.regularConjugation_eq_self hY, add_zero] using hlim.const_add Y
  · rintro ⟨hX, Y, hY, hlim⟩
    have hW : X - Y ∈ contractionSpace P.regularUnit :=
      mem_contractionSpace.mpr (by
        simpa only [map_sub, P.regularConjugation_eq_self hY, sub_self] using hlim.sub_const Y)
    have hN : X - Y ∈ P.nilradical := P.nilradical_eq_lieAlgebra_inf_contractionSpace ▸
      Submodule.mem_inf.mpr ⟨R.lieAlgebra.sub_mem hX (P.mem_zeroRootSpace_iff.mp hY).1, hW⟩
    exact Submodule.mem_sup.mpr ⟨Y, hY, X - Y, hN, add_sub_cancel Y X⟩

private theorem ad_levi_preserves_parabolic {z : G} (hz : z ∈ P.leviSubgroup)
    {X : 𝔸} (hX : X ∈ P.parabolicSubalgebra) : R.ad z X ∈ P.parabolicSubalgebra := by
  obtain ⟨hLie, Y, hY, hlim⟩ := P.mem_parabolicSubalgebra_iff_limit.mp hX
  have hY' := P.mem_zeroRootSpace_iff.mp hY
  have hFix (H : P.splitPart) : unitConjugation (R.toUnits z) (H : 𝔸) = H := by
    rw [← ad_eq_unitConjugation]
    exact P.mem_leviSubgroup.mp hz H H.property
  have hZero : R.ad z Y ∈ P.rootSpace 0 := by
    refine P.mem_zeroRootSpace_iff.mpr ⟨ad_mem_lieAlgebra z hY'.1, fun H => ?_⟩
    change (H : 𝔸) * R.ad z Y = R.ad z Y * H
    simpa only [ad_eq_unitConjugation, unitConjugation_mul, hFix] using
      congrArg (unitConjugation (R.toUnits z)) (hY'.2 H).eq
  have hz' := P.toUnits_mem_leviUnits_iff.mpr hz
  have hconj (m : ℕ) : unitConjugation (P.regularUnit ^ m)⁻¹ (R.ad z X) =
      R.ad z (unitConjugation (P.regularUnit ^ m)⁻¹ X) := by
    simp only [ad_eq_unitConjugation, unitConjugation_comp,
      ((P.commute_regularUnit hz').pow_left m).inv_left.eq]
  refine P.mem_parabolicSubalgebra_iff_limit.mpr ⟨ad_mem_lieAlgebra z hLie, _, hZero, ?_⟩
  simpa only [Function.comp_def, ← hconj] using
    ((R.ad z).continuous_of_finiteDimensional.tendsto Y).comp hlim

private theorem ad_nilradical_preserves_parabolic {n : G} (hn : n ∈ P.nilradicalSubgroup)
    {X : 𝔸} (hX : X ∈ P.parabolicSubalgebra) : R.ad n X ∈ P.parabolicSubalgebra := by
  obtain ⟨hLie, Y, hY, hlim⟩ := P.mem_parabolicSubalgebra_iff_limit.mp hX
  have hlimn := (mem_contractionSubgroup.mp (P.toUnits_mem_contractUnits_iff.mpr hn)).2
  let c (m : ℕ) := MulAut.conj (P.regularUnit ^ m)⁻¹ (R.toUnits n)
  have hval : Tendsto (fun m => (c m : 𝔸)) atTop (𝓝 1) := by
    simpa only [Units.val_one, Function.comp_def] using
      (Units.continuous_val.tendsto (1 : 𝔸ˣ)).comp hlimn
  have hinv : Tendsto (fun m => ((c m)⁻¹ : 𝔸ˣ).val) atTop (𝓝 1) := by
    simpa only [inv_one, Units.val_one, Function.comp_def] using
      (Units.continuous_val.tendsto (1 : 𝔸ˣ)).comp hlimn.inv
  have hconj (m : ℕ) : unitConjugation (P.regularUnit ^ m)⁻¹ (R.ad n X) =
      unitConjugation (c m) (unitConjugation (P.regularUnit ^ m)⁻¹ X) := by
    simp only [ad_eq_unitConjugation, unitConjugation_comp, c, MulAut.conj_apply, mul_assoc, inv_inv,
      mul_inv_cancel, mul_one]
  refine P.mem_parabolicSubalgebra_iff_limit.mpr ⟨ad_mem_lieAlgebra n hLie, Y, hY, ?_⟩
  simp only [hconj, unitConjugation_apply]
  simpa only [one_mul, mul_one, unitConjugation_apply] using (hval.mul hlim).mul hinv

private theorem mem_parabolicSubgroup_of_preserves {g : G}
    (h : ∀ X ∈ P.parabolicSubalgebra, R.ad g X ∈ P.parabolicSubalgebra)
    (hi : ∀ X ∈ P.parabolicSubalgebra, R.ad g⁻¹ X ∈ P.parabolicSubalgebra) :
    g ∈ P.parabolicSubgroup := by
  refine P.mem_parabolicSubgroup.mpr (le_antisymm (Submodule.map_le_iff_le_comap.mpr h) ?_)
  intro X hX
  exact ⟨R.ad g⁻¹ X, hi X hX, by rw [← R.ad_mul, mul_inv_cancel, R.ad_one]⟩

private theorem sup_le_parabolicSubgroup :
    P.leviSubgroup ⊔ P.nilradicalSubgroup ≤ P.parabolicSubgroup :=
  sup_le
    (fun _ hz => P.mem_parabolicSubgroup_of_preserves (fun _ => P.ad_levi_preserves_parabolic hz)
      (fun _ => P.ad_levi_preserves_parabolic (P.leviSubgroup.inv_mem hz)))
    (fun _ hn => P.mem_parabolicSubgroup_of_preserves (fun _ => P.ad_nilradical_preserves_parabolic hn)
      (fun _ => P.ad_nilradical_preserves_parabolic (P.nilradicalSubgroup.inv_mem hn)))

private theorem leviSubgroup_le_normalizer :
    P.leviSubgroup ≤ Subgroup.normalizer (P.nilradicalSubgroup : Set G) := by
  intro z hz
  have hz' := P.leviUnits_le_normalizer (P.toUnits_mem_leviUnits_iff.mpr hz)
  refine Subgroup.mem_normalizer_iff.mpr fun n => ?_
  rw [← P.toUnits_mem_contractUnits_iff, ← P.toUnits_mem_contractUnits_iff,
    map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp hz' (R.toUnits n)

private theorem coe_leviSupNilradical :
    ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G) =
      (P.leviSubgroup : Set G) * (P.nilradicalSubgroup : Set G) :=
  Subgroup.coe_mul_of_left_le_normalizer_right _ _ P.leviSubgroup_le_normalizer

private theorem toUnits_mem_parabolicUnits_iff {g : G} :
    R.toUnits g ∈ P.parabolicUnits ↔ g ∈ P.leviSubgroup ⊔ P.nilradicalSubgroup := by
  change _ ↔ g ∈ ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G)
  rw [P.coe_leviSupNilradical, P.mem_parabolicUnits_iff, Set.mem_mul]
  constructor
  · rintro ⟨z, hz, n, hn, he⟩
    obtain ⟨z', rfl⟩ := P.leviUnits_le_range hz
    obtain ⟨n', rfl⟩ := P.contractUnits_le_range hn
    exact ⟨z', P.toUnits_mem_leviUnits_iff.mp hz, n', P.toUnits_mem_contractUnits_iff.mp hn,
      R.toUnits_injective ((R.toUnits.map_mul z' n').trans he)⟩
  · rintro ⟨z, hz, n, hn, rfl⟩
    exact ⟨R.toUnits z, P.toUnits_mem_leviUnits_iff.mpr hz, R.toUnits n,
      P.toUnits_mem_contractUnits_iff.mpr hn, (R.toUnits.map_mul z n).symm⟩

private theorem isClosed_leviMulNilradical :
    IsClosed ((P.leviSubgroup : Set G) * (P.nilradicalSubgroup : Set G)) := by
  rw [← P.coe_leviSupNilradical]
  have he : ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G) =
      R.toUnits ⁻¹' (P.parabolicUnits : Set 𝔸ˣ) :=
    Set.ext fun _ => P.toUnits_mem_parabolicUnits_iff.symm
  rw [he]
  exact P.isClosed_parabolicUnits.preimage R.isEmbedding.continuous

private theorem exists_leviNilradicalHomeomorph :
    ∃ e : (P.leviSubgroup × P.nilradicalSubgroup) ≃ₜ
        (P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G),
      ∀ x : P.leviSubgroup × P.nilradicalSubgroup, (e x : G) = (x.1 : G) * (x.2 : G) := by
  let S := P.leviSubgroup ⊔ P.nilradicalSubgroup
  let mulS (x : P.leviSubgroup × P.nilradicalSubgroup) : S :=
    ⟨(x.1 : G) * (x.2 : G), S.mul_mem ((le_sup_left : P.leviSubgroup ≤ S) x.1.property)
      ((le_sup_right : P.nilradicalSubgroup ≤ S) x.2.property)⟩
  have hz (z : P.leviSubgroup) : R.toUnits z ∈ P.leviUnits :=
    P.toUnits_mem_leviUnits_iff.mpr z.property
  have hn (n : P.nilradicalSubgroup) : R.toUnits n ∈ P.contractUnits :=
    P.toUnits_mem_contractUnits_iff.mpr n.property
  have hbij : Function.Bijective mulS := by
    constructor
    · intro x y he
      have hu := congrArg (fun g : S => R.toUnits (g : G)) he
      change R.toUnits ((x.1 : G) * x.2) = R.toUnits ((y.1 : G) * y.2) at hu
      simp only [map_mul] at hu
      obtain ⟨hz', hn'⟩ := P.eq_of_mul_eq_mul (hz x.1) (hz y.1) (hn x.2) (hn y.2) hu
      exact Prod.ext (Subtype.ext (R.toUnits_injective hz')) (Subtype.ext (R.toUnits_injective hn'))
    · intro g
      have hg := g.property
      change (g : G) ∈ ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G) at hg
      rw [P.coe_leviSupNilradical, Set.mem_mul] at hg
      obtain ⟨z, hz', n, hn', he⟩ := hg
      exact ⟨(⟨z, hz'⟩, ⟨n, hn'⟩), Subtype.ext he⟩
  let e := Equiv.ofBijective mulS hbij
  let u (g : S) : P.parabolicUnits :=
    ⟨R.toUnits g, P.toUnits_mem_parabolicUnits_iff.mpr g.property⟩
  have hu : Continuous u := (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  let z (g : S) : G := (e.symm g).1
  let n (g : S) : G := (e.symm g).2
  have he (g : S) : z g * n g = g := congrArg Subtype.val (e.apply_symm_apply g)
  have hproj (g : S) : R.toUnits (z g) = P.leviPartUnit (u g) :=
    (P.leviPartUnit_eq (hz (e.symm g).1) (hn (e.symm g).2)
      ((R.toUnits.map_mul (z g) (n g)).symm.trans (congrArg R.toUnits (he g)))).symm
  have hzCont : Continuous z := by
    rw [R.isEmbedding.continuous_iff, show R.toUnits ∘ z = P.leviPartUnit ∘ u from funext hproj]
    exact P.continuous_leviPartUnit.comp hu
  have hnCont : Continuous n := by
    have h : n = fun g => (z g)⁻¹ * (g : G) := funext fun g => by
      rw [← he g, inv_mul_cancel_left]
    rw [h]
    exact hzCont.inv.mul continuous_subtype_val
  refine ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ => rfl⟩
  · exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · exact (hzCont.subtype_mk _).prodMk (hnCont.subtype_mk _)

private theorem exists_parabolicProductHomeomorph :
    ∃ e : (P.zeroLeviSubgroup × P.splitSubgroup × P.nilradicalSubgroup) ≃ₜ
        (P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G),
      ∀ x : P.zeroLeviSubgroup × P.splitSubgroup × P.nilradicalSubgroup,
        (e x : G) = (x.1 : G) * (x.2.1 : G) * (x.2.2 : G) := by
  obtain ⟨eMA, hMA⟩ := P.exists_leviProductHomeomorph
  obtain ⟨eZN, hZN⟩ := P.exists_leviNilradicalHomeomorph
  let e := (Homeomorph.prodAssoc P.zeroLeviSubgroup P.splitSubgroup P.nilradicalSubgroup).symm.trans
    ((eMA.prodCongr (Homeomorph.refl _)).trans eZN)
  refine ⟨e, fun x => ?_⟩
  change (eZN (eMA (x.1, x.2.1), x.2.2) : G) = _
  rw [hZN, hMA]

end ParabolicPair

/-- The polynomial realizations of `Z_G(A)` and `M` and the multiplication homeomorphism
`M × A × N ≃ₜ P_A`. -/
theorem centralizerRealReductive : CentralizerRealReductiveStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P
  exact ⟨P.leviHull_spec, ⟨P.exists_integralSplitBasis, fun _ => P.zeroLeviHull_spec⟩,
    fun _ hz n hn => (Subgroup.mem_normalizer_iff.mp (P.leviSubgroup_le_normalizer hz) n).mp hn,
    P.coe_leviSupNilradical, P.isClosed_leviMulNilradical,
    P.sup_le_parabolicSubgroup, P.exists_parabolicProductHomeomorph⟩

end Langlands.RealReductive

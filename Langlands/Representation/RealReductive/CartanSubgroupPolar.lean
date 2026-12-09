import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.CartanSubgroupStatement
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.SplitComponentZeroGroup

/-! # The polar decomposition of a θ-stable Cartan subgroup -/

noncomputable section

open NormedSpace Langlands.LinearLieGroup
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private Langlands.RealReductive.maximalCompact_le_zeroGroup from Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- The subspace of Lie algebra vectors whose entire one-parameter subgroup lies in `⁰G`. -/
def lieZeroGroup : Submodule ℝ R.lieAlgebra where
  carrier := {X | ∀ t : ℝ, R.exp (t • X) ∈ R.zeroGroup}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    intro t
    rw [R.mem_zeroGroup_iff_abs]
    intro χ hχ
    obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
    apply (characterLog_eq_zero_iff χ _).mp
    have hx := (characterLog_eq_zero_iff χ _).mpr ((R.mem_zeroGroup_iff_abs.mp (hX t)) χ hχ)
    have hy := (characterLog_eq_zero_iff χ _).mpr ((R.mem_zeroGroup_iff_abs.mp (hY t)) χ hχ)
    rw [hZ] at hx hy ⊢
    rw [smul_add, AddMemClass.coe_add, map_add, hx, hy, add_zero]
  smul_mem' r X hX t := by simpa only [smul_smul] using hX (t * r)

/-- Membership in the Lie algebra of `⁰G` is tested at time one. -/
theorem mem_lieZeroGroup_iff_exp (X : R.lieAlgebra) :
    X ∈ R.lieZeroGroup ↔ R.exp X ∈ R.zeroGroup := by
  constructor
  · intro h
    simpa only [one_smul] using h (1 : ℝ)
  · intro h t
    rw [R.mem_zeroGroup_iff_abs]
    intro χ hχ
    obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
    apply (characterLog_eq_zero_iff χ _).mp
    have hx := (characterLog_eq_zero_iff χ _).mpr ((R.mem_zeroGroup_iff_abs.mp h) χ hχ)
    rw [hZ] at hx ⊢
    rw [SetLike.val_smul, map_smul, hx, smul_zero]

/-- The maximal compact subgroup lies in `⁰G`. -/
theorem maximalCompact_le_zeroGroup : R.maximalCompact ≤ R.zeroGroup :=
  Langlands.RealReductive.maximalCompact_le_zeroGroup R

/-- The adjoint action fixes `X` precisely when the two ambient elements commute. -/
theorem adjoint_eq_self_iff_commute (g : G) (X : R.lieAlgebra) :
    R.adjoint g X = X ↔ Commute (R.toUnits g : A) (X : A) := by
  rw [Subtype.ext_iff, R.coe_adjoint_apply]
  let u := R.toUnits g
  change (u : A) * (X : A) * (↑u⁻¹ : A) = X ↔ (u : A) * (X : A) = X * (u : A)
  constructor
  · intro h
    simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] using
      congrArg (fun z : A => z * (u : A)) h
  · intro h
    rw [h, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- A Cartan subgroup is closed, as the intersection of the ambient commutation loci. -/
theorem isClosed_cartanSubgroup (h : LieSubalgebra ℝ R.lieAlgebra) :
    IsClosed (R.cartanSubgroup h : Set R.zeroGroup) := by
  let := moduleNormedRing A
  let : T2Space A := inferInstance
  have hc : Continuous fun g : R.zeroGroup => (R.toUnits (g : G) : A) :=
    Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)
  have he : (R.cartanSubgroup h : Set R.zeroGroup) =
      ⋂ X : h, {g : R.zeroGroup | (R.toUnits (g : G) : A) * ((X : R.lieAlgebra) : A) =
        ((X : R.lieAlgebra) : A) * (R.toUnits (g : G) : A)} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, SetLike.mem_coe,
      R.mem_cartanSubgroup, R.adjoint_eq_self_iff_commute, Commute, SemiconjBy]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)

/-- The compact part of a Cartan subgroup is compact. -/
theorem isCompact_cartanCompactPart (h : LieSubalgebra ℝ R.lieAlgebra) :
    IsCompact (R.cartanCompactPart h : Set R.zeroGroup) := by
  have hK : IsCompact ((R.maximalCompact.subgroupOf R.zeroGroup : Subgroup R.zeroGroup) :
      Set R.zeroGroup) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' ((R.maximalCompact.subgroupOf R.zeroGroup :
        Subgroup R.zeroGroup) : Set R.zeroGroup) = (R.maximalCompact : Set G) := by
      ext g
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hg
        exact ⟨⟨g, R.maximalCompact_le_zeroGroup hg⟩, hg, rfl⟩
    rw [he]
    exact R.isCompact_maximalCompact
  exact hK.inter_left (R.isClosed_cartanSubgroup h)

private theorem daggerLie_mem_of_thetaStable {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) {X : R.lieAlgebra} (hX : X ∈ h) : R.daggerLie X ∈ h := by
  have he : R.lieCartan X ∈ h.toSubmodule.map R.lieCartan := ⟨X, hX, rfl⟩
  rw [hh.2] at he
  change -(R.daggerLie X) ∈ h.toSubmodule at he
  change R.daggerLie X ∈ h.toSubmodule
  simpa only [neg_neg] using h.toSubmodule.neg_mem he

private theorem traceForm_bracket_adjoint (x y z : R.lieAlgebra) :
    involutionTraceForm R.dagger ((⁅x, y⁆ : R.lieAlgebra) : A) z =
      involutionTraceForm R.dagger (y : A) ((⁅R.daggerLie x, z⁆ : R.lieAlgebra) : A) := by
  change involutionTraceForm R.dagger ((x : A) * y - (y : A) * x) z =
    involutionTraceForm R.dagger (y : A) (R.dagger (x : A) * z - (z : A) * R.dagger x)
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left R.dagger (x : A) (y : A) (z : A),
    involutionTraceForm_mul_right R.dagger (x : A) (y : A) (z : A)]

private theorem bracket_eq_zero_of_dagger_eigen {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) (x y : h) (s : ℝ)
    (hx : R.daggerLie (x : R.lieAlgebra) = s • (x : R.lieAlgebra)) : ⁅x, y⁆ = 0 := by
  let : LieRing.IsNilpotent h := hh.nilpotent
  let f := LieAlgebra.ad ℝ h x
  have hs (a b : h) :
      involutionTraceForm R.dagger (((f a : h) : R.lieAlgebra) : A) (b : R.lieAlgebra) =
        s * involutionTraceForm R.dagger ((a : R.lieAlgebra) : A) ((f b : h) : R.lieAlgebra) := by
    change involutionTraceForm R.dagger ((⁅(x : R.lieAlgebra), (a : R.lieAlgebra)⁆ :
      R.lieAlgebra) : A) (b : R.lieAlgebra) =
      s * involutionTraceForm R.dagger ((a : R.lieAlgebra) : A)
        ((⁅(x : R.lieAlgebra), (b : R.lieAlgebra)⁆ : R.lieAlgebra) : A)
    rw [R.traceForm_bracket_adjoint, hx, smul_lie, SetLike.val_smul, map_smul, smul_eq_mul]
  have hsq (a : h) (ha : f (f a) = 0) : f a = 0 := by
    have hform := hs a (f a)
    rw [ha] at hform
    have hz : involutionTraceForm R.dagger (((f a : h) : R.lieAlgebra) : A)
        ((f a : h) : R.lieAlgebra) = 0 := by simpa using hform
    apply Subtype.ext
    apply Subtype.ext
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' hz
  obtain ⟨n, hn⟩ : IsNilpotent f := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ h h x
  have kill (n : ℕ) (e : (f ^ n) y = 0) : f y = 0 := by
    induction n with
    | zero =>
      have hy : y = 0 := e
      exact hy.symm ▸ map_zero f
    | succ n ih =>
      cases n with
      | zero => simpa only [zero_add, pow_one] using e
      | succ m =>
        apply ih
        rw [pow_succ' f m, Module.End.mul_apply]
        apply hsq
        simpa only [pow_succ' f (m + 1), pow_succ' f m, Module.End.mul_apply] using e
  exact kill n (by rw [hn, LinearMap.zero_apply])

/-- A θ-stable Cartan Lie algebra is abelian. -/
theorem commute_of_mem_thetaStableCartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) {x y : R.lieAlgebra} (hx : x ∈ h) (hy : y ∈ h) :
    Commute (x : A) (y : A) := by
  let a := (2 : ℝ)⁻¹ • (x + R.daggerLie x)
  let b := (2 : ℝ)⁻¹ • (x - R.daggerLie x)
  have hdx := R.daggerLie_mem_of_thetaStable hh hx
  have ha : a ∈ h := h.smul_mem _ (h.add_mem hx hdx)
  have hb : b ∈ h := h.smul_mem _ (h.sub_mem hx hdx)
  have hdd : R.daggerLie (R.daggerLie x) = x := Subtype.ext (R.dagger.apply_apply (x : A))
  have hae : R.daggerLie a = (1 : ℝ) • a := by
    simp only [a, map_smul, map_add, hdd, add_comm, one_smul]
  have hbe : R.daggerLie b = (-1 : ℝ) • b := by
    dsimp only [b]
    rw [map_smul, map_sub, hdd, neg_one_smul, ← smul_neg, neg_sub]
  have hd : a + b = x := by
    have e : a + b = (2 : ℝ)⁻¹ • (x + x) := by
      dsimp only [a, b]
      rw [← smul_add]
      congr 1
      abel
    rw [e, ← two_smul ℝ x, smul_smul]
    norm_num
  have hza := congrArg (fun z : h => (z : R.lieAlgebra))
    (R.bracket_eq_zero_of_dagger_eigen hh.1 ⟨a, ha⟩ ⟨y, hy⟩ 1 hae)
  have hzb := congrArg (fun z : h => (z : R.lieAlgebra))
    (R.bracket_eq_zero_of_dagger_eigen hh.1 ⟨b, hb⟩ ⟨y, hy⟩ (-1) hbe)
  have hz : ⁅x, y⁆ = 0 := by
    rw [← hd, add_lie, show ⁅a, y⁆ = 0 from hza, show ⁅b, y⁆ = 0 from hzb, add_zero]
  exact sub_eq_zero.mp (congrArg (fun z : R.lieAlgebra => (z : A)) hz)

/-- The Lie algebra of the split factor of a θ-stable Cartan subgroup of `⁰G`. -/
def cartanSplitSubspace (h : LieSubalgebra ℝ R.lieAlgebra) : Submodule ℝ R.lieAlgebra :=
  h.toSubmodule ⊓ (R.pSpace ⊓ R.lieZeroGroup)

theorem mem_cartanSplitSubspace {h : LieSubalgebra ℝ R.lieAlgebra} {X : R.lieAlgebra} :
    X ∈ R.cartanSplitSubspace h ↔
      X ∈ h ∧ X ∈ R.pSpace ∧ ∀ t : ℝ, R.exp (t • X) ∈ R.zeroGroup :=
  Iff.rfl

private theorem logGram_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) (g : R.cartanSubgroup h) :
    (⟨R.logGram ((g : R.zeroGroup) : G), R.logGram_mem_lieAlgebra _⟩ : R.lieAlgebra) ∈ h := by
  let z : G := (g : R.zeroGroup)
  let Z : R.lieAlgebra := ⟨R.logGram z, R.logGram_mem_lieAlgebra z⟩
  change Z ∈ h
  rw [← hh.1.self_normalizing]
  apply (h.mem_normalizer_iff Z).mpr
  intro Y hY
  have hc (X : R.lieAlgebra) (hX : X ∈ h) : Commute (R.toUnits z : A) (X : A) :=
    (R.adjoint_eq_self_iff_commute z X).mp (R.mem_cartanSubgroup.mp g.property X hX)
  have hd : Commute (Y : A) (R.dagger (R.toUnits z : A)) := by
    change (Y : A) * R.dagger (R.toUnits z : A) = R.dagger (R.toUnits z : A) * (Y : A)
    have e := congrArg R.dagger (hc (R.daggerLie Y) (R.daggerLie_mem_of_thetaStable hh hY)).eq
    change R.dagger ((R.toUnits z : A) * R.dagger (Y : A)) =
      R.dagger (R.dagger (Y : A) * (R.toUnits z : A)) at e
    simpa only [R.dagger.apply_mul, R.dagger.apply_apply] using e
  have hcomm := (ParabolicPair.commute_logGram (g := z) (hd.mul_right (hc Y hY).symm)).symm
  have hz : ⁅Z, Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hcomm.eq)
  rw [hz]
  exact h.zero_mem

private theorem polarVector_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) (g : R.cartanSubgroup h)
    (k : R.maximalCompact) (X : R.pSpace) (hg : R.cartanMap (k, X) = ((g : R.zeroGroup) : G)) :
    (X : R.lieAlgebra) ∈ h := by
  let x := ((X : R.lieAlgebra) : A)
  have hσ : R.dagger x = x := R.mem_pSpace.mp X.property
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  have hsq :
      R.dagger (R.toUnits ((g : R.zeroGroup) : G) : A) * (R.toUnits ((g : R.zeroGroup) : G) : A) =
        NormedSpace.exp ((2 : ℝ) • x) := by
    rw [← hg, R.cartanMap_apply, map_mul, Units.val_mul, R.coe_toUnits_exp]
    change R.dagger ((R.toUnits (k : G) : A) * NormedSpace.exp x) *
      ((R.toUnits (k : G) : A) * NormedSpace.exp x) = _
    rw [R.dagger.apply_mul, involution_apply_exp, hσ, two_smul ℝ,
      exp_add_of_commute' (Commute.refl x)]
    calc
      _ = NormedSpace.exp x *
          (R.dagger (R.toUnits (k : G) : A) * (R.toUnits (k : G) : A)) *
          NormedSpace.exp x := by simp only [mul_assoc]
      _ = _ := by rw [hk, mul_one]
  have hlog := R.logGram_eq_of_exp ((g : R.zeroGroup) : G) (x := (2 : ℝ) • x)
    (by rw [R.dagger.apply_smul, hσ]) hsq.symm
  have he : (2 : ℝ) • (X : R.lieAlgebra) =
      ⟨R.logGram ((g : R.zeroGroup) : G), R.logGram_mem_lieAlgebra _⟩ :=
    Subtype.ext hlog.symm
  have hm := h.smul_mem (2 : ℝ)⁻¹ (he.symm ▸ R.logGram_mem_cartan hh g)
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hm

private def cartanExp {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan h)
    (X : R.cartanSplitSubspace h) : R.cartanSubgroup h := by
  obtain ⟨hx, _, hz⟩ := R.mem_cartanSplitSubspace.mp X.property
  refine ⟨⟨R.exp (X : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hz⟩,
    R.mem_cartanSubgroup.mpr ?_⟩
  intro Y hy
  apply (R.adjoint_eq_self_iff_commute _ Y).mpr
  rw [R.coe_toUnits_exp]
  exact (R.commute_of_mem_thetaStableCartan hh hx hy).exp_left

/-- The Cartan homeomorphism restricts to the compact and split factors of a θ-stable Cartan. -/
theorem exists_cartanSubgroupPolar {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) :
    ∃ e : R.cartanCompactPart h × R.cartanSplitSubspace h ≃ₜ R.cartanSubgroup h,
      ∀ (t : R.cartanCompactPart h) (X : R.cartanSplitSubspace h),
        ((e (t, X) : R.zeroGroup) : G) = ((t : R.zeroGroup) : G) * R.exp X := by
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition A G R).1
  let T := R.cartanCompactPart h
  let V := R.cartanSplitSubspace h
  let H := R.cartanSubgroup h
  let iK : T → R.maximalCompact := fun t => ⟨(t : R.zeroGroup), t.property.2⟩
  let iP : V → R.pSpace := fun X => ⟨X, X.property.2.1⟩
  let iH : H → G := fun g => (g : R.zeroGroup)
  let f : T × V → H := fun (t, X) => ⟨(t : R.zeroGroup), t.property.1⟩ * R.cartanExp hh X
  have hK : Topology.IsEmbedding iK := by
    apply (Topology.IsEmbedding.subtypeVal.of_comp_iff (g := Subtype.val)).mp
    change Topology.IsEmbedding (fun t : T => ((t : R.zeroGroup) : G))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hP : Topology.IsEmbedding iP :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  have hH : Topology.IsEmbedding iH :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have heq : iH ∘ f = Φ ∘ Prod.map iK iP := by
    rw [hΦ]
    rfl
  have hf : Topology.IsEmbedding f :=
    hH.of_comp_iff.mp (heq.symm ▸ Φ.isEmbedding.comp (hK.prodMap hP))
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨⟨k, X⟩, hg⟩ := Φ.surjective (iH g)
    rw [hΦ] at hg
    let t : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
    have hexp : R.exp (X : R.lieAlgebra) = (k : G)⁻¹ * iH g := by
      rw [← hg, R.cartanMap_apply, inv_mul_cancel_left]
    have hX0 : R.exp (X : R.lieAlgebra) ∈ R.zeroGroup :=
      hexp.symm ▸ R.zeroGroup.mul_mem (R.zeroGroup.inv_mem t.property) g.val.property
    let x : V := ⟨X, R.polarVector_mem_cartan hh g k X hg, X.property,
      (R.mem_lieZeroGroup_iff_exp _).mpr hX0⟩
    have ht : t * (R.cartanExp hh x : R.zeroGroup) = (g : R.zeroGroup) := Subtype.ext hg
    have htH : t ∈ H := by
      have e : t = (g : R.zeroGroup) * (R.cartanExp hh x : R.zeroGroup)⁻¹ := by
        rw [← ht, mul_inv_cancel_right]
      rw [e]
      exact H.mul_mem g.property (H.inv_mem (R.cartanExp hh x).property)
    exact ⟨(⟨t, htH, k.property⟩, x), Subtype.ext ht⟩
  exact ⟨hf.toHomeomorphOfSurjective hsurj, fun _ _ => rfl⟩

end Langlands.RealReductive.RealReductiveGroup

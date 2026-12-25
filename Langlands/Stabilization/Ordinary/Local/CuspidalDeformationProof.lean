import Langlands.Stabilization.Ordinary.Local.CuspidalDeformation
import Langlands.Endoscopy.Weighted.LogGermRigidityProof
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Vanishing by deformation on a cuspidal test -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

set_option autoImplicit false

universe u v w l

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

open ValuativeRel in
private theorem infinite_units_neighborhood {V : Set Fˣ} (hV : V ∈ 𝓝 1) : V.Infinite := by
  have h := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap.image_mem_nhds hV
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  exact fun hfin => infinite_of_mem_nhds _ h (hfin.image Units.val)

private theorem dense_off_wall {α : I → ℤ} (hα : α ≠ 0) :
    Dense {a : Torus F I | eval α a ≠ 1} := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
  change α i ≠ 0 at hi
  have : NeZero (α i).natAbs := ⟨Int.natAbs_ne_zero.mpr hi⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  by_cases e : eval α a = 1
  · let shift : Fˣ → Torus F I := fun t j => a j * (if j = i then t else 1)
    have hc : Continuous shift := by
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · simp only [shift, ite_eq_left hj]
        exact continuous_const.mul continuous_id
      · simp only [shift, ite_eq_right hj, mul_one]
        exact continuous_const
    have h1 : shift 1 = a := by ext j; simp [shift]
    have hV : shift ⁻¹' U ∈ 𝓝 1 :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (h1.symm ▸ ha))
    have hfin : (↑(rootsOfUnity (α i).natAbs F) : Set Fˣ).Finite :=
      Set.finite_coe_iff.mp (inferInstanceAs (Finite (rootsOfUnity (α i).natAbs F)))
    obtain ⟨t, ht, hne⟩ := Set.not_subset.mp
      (fun hsub => infinite_units_neighborhood hV (hfin.subset hsub))
    refine ⟨shift t, ht, ?_⟩
    have he : eval α (shift t) = eval α a * t ^ α i := by
      simp only [eval, shift, mul_zpow, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    change eval α (shift t) ≠ 1
    rw [he, e, one_mul]
    exact fun ht1 => hne ((mem_rootsOfUnity _ _).mpr (pow_natAbs_eq_one.mpr ht1))
  · exact ⟨a, ha, e⟩

private theorem dense_generic (S : Finset (I → ℤ)) (hS : 0 ∉ S) :
    Dense {a : Torus F I | ∀ α ∈ S, eval α a ≠ 1} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert α S _ ih =>
    have hα : α ≠ 0 := fun h => hS (h ▸ Finset.mem_insert_self α S)
    have hc : Continuous (eval (F := F) α) :=
      continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
    have ho : IsOpen {a : Torus F I | eval α a ≠ 1} := isOpen_ne_fun hc continuous_const
    simp only [Finset.forall_mem_insert, Set.ofPred_and]
    exact (dense_off_wall hα).inter_of_isOpen_left
      (ih (fun h => hS (Finset.mem_insert_of_mem h))) ho

theorem genericConstant : Germs.GenericConstant.{u} := by
  intro F _ _ _ _ _ I _ S hS d hd hbound c heq
  have hlog : IsLogGerm S (fun _ : Torus F I => c) := by
    have hone : (1 : Torus F I → ℂ) ∈ logSpan F S :=
      Submodule.subset_span (Set.mem_insert _ _)
    refine ⟨c • (1 : Torus F I → ℂ), (logSpan F S).smul_mem _ hone, ?_⟩
    exact Eventually.of_forall fun _ _ => by simp
  have hg := (radialUniqueness F I).2 S d hd hbound _ hlog heq
  obtain ⟨a, ha, hz⟩ := (dense_generic (F := F) S hS).inter_nhds_nonempty hg
  exact hz ha

theorem cuspidalDeformation : CuspidalDeformationStatement.{u,v,w,l} := by
  refine ⟨genericConstant, ?_⟩
  intro F _ _ _ _ _ I _ S hS d hd hbound A L B C f hf M H V γ D ρ hshift hexp
  have hkill : (⨆ p, LinearMap.range (C p).dualMap) ≤
      LinearMap.ker (Module.Dual.eval ℂ A.Q f) := by
    apply iSup_le
    rintro p _ ⟨δ, rfl⟩
    change δ (C p f) = 0
    rw [TestRestrictions.mem_cuspidal.mp hf p id, map_zero]
  apply genericConstant F I S hS d hd hbound
  obtain ⟨r, hr, hsave⟩ := hexp
  refine ⟨r, hr, ?_⟩
  intro t ht
  obtain ⟨K, hK, hk⟩ := hsave t ht
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hshift] with a ha hs
  intro hdom
  have hgen : ∀ α ∈ S, eval α a ≠ 1 := by
    intro α hα hw
    have h := hdom α hα
    rw [hw, Units.val_one, sub_self, map_zero] at h
    exact (mul_nonneg ht.le (hd.1 a)).not_gt h
  obtain ⟨hdet, hγ, ⟨φ, hφ, hreg⟩, hρ⟩ := hs hgen
  have hz : D a = 0 := hφ.trans ((Submodule.mem_dualAnnihilator _).mp hγ φ (hdet φ hreg))
  have hp : ρ a f = 0 := LinearMap.mem_ker.mp (hkill hρ)
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, hz, hp, add_zero, zero_sub, norm_neg]
    using ha hdom

end Langlands.Stabilization.Ordinary.Local

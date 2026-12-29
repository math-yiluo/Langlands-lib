import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetDensityStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOpenCellSectionsProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWhittakerProof

/-! # Testing the density of a Whittaker integral on the open cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory Filter Set Module
open scoped _root_.Topology ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B P : ParabolicPair R} [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U}
  {χ : U →* ℂˣ} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}

private theorem density_test [BorelSpace G] (h : c.opp = P.coverNbar (MonoidHom.id G))
    (T : c.domain ≃ₜ c.domain) {A D : c.domain → ℂ} (ha : Continuous A) (hd : Continuous D)
    (he : ∀ φ : 𝔸 → ℂ, ContDiff ℝ ∞ φ →
      HasCompactSupport (fun n : P.coverNbar (MonoidHom.id G) => φ (R.toUnits (n : G))) →
      (∫ n, φ (R.toUnits (cellChart c h (T n) : G)) * A n ∂c.μ) =
        ∫ n, φ (R.toUnits (cellChart c h (T n) : G)) * D n ∂c.μ) : A 1 = D 1 := by
  have _ := R.t2Space
  have _ := R.locallyCompactSpace
  have _ := R.secondCountableTopology
  have _ := c.haar
  by_contra hne
  let H := fun n => (A 1 - D 1)⁻¹ * (A n - D n)
  have hH : Continuous H := continuous_const.mul (ha.sub hd)
  have h1 : H 1 = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  let N := P.coverNbar (MonoidHom.id G)
  let e : c.domain ≃ₜ N := T.trans (cellChart c h)
  let ι (g : G) : 𝔸 := R.toUnits g
  let j (n : c.domain) := ι (e n)
  have hj : Topology.IsEmbedding j :=
    ((Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).comp
      Topology.IsEmbedding.subtypeVal).comp e.isEmbedding
  have hopen : IsOpen {n | 0 < (H n).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hH)
  obtain ⟨V,hV,hpre⟩ := hj.isInducing.isOpen_iff.mp hopen
  have hV1 : V ∩ range (Units.val : 𝔸ˣ → 𝔸) ∈ 𝓝 (j 1) := by
    refine (hV.inter Units.isOpenEmbedding_val.isOpen_range).mem_nhds
      ⟨?_, R.toUnits (e 1), rfl⟩
    change (1 : c.domain) ∈ j ⁻¹' V
    rw [hpre]
    simp [h1]
  obtain ⟨β, hβV, hβc, hβd, hβr, hβ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hV1
  have hN : IsClosed (N : Set G) := by
    dsimp [N]
    rw [P.coverNbar_id]
    exact P.oppositePair.isClosed_nilradicalSubgroup
  have hK := R.isCompact_preimage_coe_toUnits hβc (hβV.trans inter_subset_right)
  have hb : HasCompactSupport (fun n : N => (β (ι n) : ℂ)) := by
    refine HasCompactSupport.intro (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hK) ?_
    intro n hn
    have h : β (ι n) = 0 := by_contra fun h => hn (subset_tsupport _ h)
    rw [h, Complex.ofReal_zero]
  let b (n : c.domain) : ℂ := β (j n)
  have hbc : Continuous b := Complex.continuous_ofReal.comp (hβd.continuous.comp hj.continuous)
  have hbs : HasCompactSupport b := hb.comp_homeomorph e
  have hEq : (∫ n, b n * A n ∂c.μ) = ∫ n, b n * D n ∂c.μ :=
    he (fun a => (β a : ℂ)) (Complex.ofRealCLM.contDiff.comp hβd) hb
  let F (n : c.domain) := b n * H n
  have hfc : Continuous F := hbc.mul hH
  have hfs : HasCompactSupport F := hbs.mul_right
  have hz : (∫ n, F n ∂c.μ) = 0 := by
    have eq (n) : F n = (A 1 - D 1)⁻¹ * (b n * A n - b n * D n) := by
      unfold F H
      ring
    simp_rw [eq]
    rw [integral_const_mul, integral_sub (f := fun n => b n * A n) (g := fun n => b n * D n)
      ((hbc.mul ha).integrable_of_hasCompactSupport hbs.mul_right)
      ((hbc.mul hd).integrable_of_hasCompactSupport hbs.mul_right), hEq, sub_self, mul_zero]
  have hnn (n) : 0 ≤ (F n).re := by
    change 0 ≤ ((β (j n) : ℂ) * H n).re
    rw [Complex.re_ofReal_mul]
    by_cases h : β (j n) = 0
    · rw [h,zero_mul]
    have hn : n ∈ j ⁻¹' V := (hβV (subset_tsupport _ h)).1
    rw [hpre] at hn
    exact mul_nonneg (hβr ⟨_,rfl⟩).1 (le_of_lt hn)
  have hpos : 0 < (∫ n, (F n).re ∂c.μ) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp hfc) (hfs.comp_left Complex.zero_re) hnn
    simp [F,b,h1,hβ1]
  have hr : (∫ n, F n ∂c.μ).re = ∫ n, (F n).re ∂c.μ :=
    (Complex.reCLM.integral_comp_comm (hfc.integrable_of_hasCompactSupport hfs)).symm
  rw [← hr, hz, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

private theorem density_change [BorelSpace G] (Q : ParabolicPair R)
    (h : c.opp = Q.nilradicalSubgroup) (m : Q.zeroLeviSubgroup) (y : c.domain) :
    ∃ T : c.domain ≃ₜ c.domain, T 1 = y ∧
      (∀ n, (T n : G) = (c.long * (m : G) * c.long⁻¹)⁻¹ * n.val *
        (c.long * (m : G) * c.long⁻¹) * y.val) ∧
      ∀ f : c.domain → ℂ, (∫ n, f (T n) ∂c.μ) = ∫ n, f n ∂c.μ := by
  have := R.secondCountableTopology
  have := c.haar
  have hin (d : Q.nilradicalSubgroup) : c.long * d.val * c.long⁻¹ ∈ c.domain := by
    rw [c.mem_domain, h, show c.long⁻¹ * (c.long * d.val * c.long⁻¹) * c.long = d.val by group]
    exact d.property
  have hout (n : c.domain) : c.long⁻¹ * n.val * c.long ∈ Q.nilradicalSubgroup := by
    rw [← h]
    exact (c.mem_domain _).mp n.property
  let e : c.domain ≃ₜ* Q.nilradicalSubgroup := {
    toFun := fun n => ⟨_, hout n⟩
    invFun := fun d => ⟨_, hin d⟩
    left_inv := fun n => Subtype.ext (by simp [mul_assoc])
    right_inv := fun n => Subtype.ext (by simp [mul_assoc])
    map_mul' := fun n n' => Subtype.ext (by simp [mul_assoc])
    continuous_toFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk hout
    continuous_invFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk hin }
  let C := Q.nilradicalConj ⟨m.val⁻¹, (m⁻¹).property.1⟩
  let T := e.toHomeomorph.trans (C.toHomeomorph.trans
    ((Homeomorph.mulRight (e y)).trans e.symm.toHomeomorph))
  have ht (n) : T n = e.symm (C (e n) * e y) := rfl
  refine ⟨T, by rw [ht, map_one, map_one, one_mul, e.symm_apply_apply], ?_, ?_⟩
  · intro n
    change c.long * (m.val⁻¹ * (c.long⁻¹ * n.val * c.long) * (m.val⁻¹)⁻¹ *
      (c.long⁻¹ * y.val * c.long)) * c.long⁻¹ = _
    group
  · intro f
    let ν := c.μ.map e
    have : ν.IsHaarMeasure := e.isHaarMeasure_map c.μ
    have := Q.isMulRightInvariant_nilradical ν
    have hmap (g : c.domain → ℂ) : (∫ n, g n ∂c.μ) = ∫ n, g (e.symm n) ∂ν := by
      have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
      unfold ν
      rw [he.integral_map]
      simp
    rw [hmap (fun n => f (T n)), hmap f]
    simp only [ht, e.apply_symm_apply]
    exact (Q.integral_nilradicalConj_of_mem_zeroLeviSubgroup ν _ (m⁻¹).property
      (fun n => f (e.symm (n * e y)))).trans (integral_mul_right_eq_self (fun n => f (e.symm n)) _)

omit [MeasurableSpace G] in
private theorem density_section (F : P.normalizedInductionSmooth σ x) (g : G)
    (m : P.zeroLeviSubgroup) : F.val (g * (m : G)⁻¹) = σ.action m (F.val g) := by
  let m' : P.coverM (MonoidHom.id G) := ⟨m, m.property⟩
  have h := F.property.2 g m'⁻¹ 0 1
  rw [P.coverA_id_zero, Subgroup.coe_one, mul_one, mul_one, inv_inv, map_zero,
    map_zero, Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at h
  exact h

/-- Right translation of the cell and zero Levi conjugation determine a
Whittaker density pointwise on smooth vectors. -/
theorem jacquetDensityRigidity : JacquetDensityRigidity.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ x K hc hK k _hint hJ
  let ψ (n : c.domain) := (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹
  have hψ : Continuous ψ :=
    (hc.continuous.comp (continuous_subtype_val.subtype_mk _)).inv₀ (fun _ => Units.ne_zero _)
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have pair (m : P.zeroLeviSubgroup) (a : U) (ha : (a : G) = c.long * (m : G) * c.long⁻¹)
      (y : c.domain) (v : σ.Space) (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) :
      K 1 (σ.action m v) = (χ a : ℂ) * K y v := by
    obtain ⟨T, ht1, ht, hmap⟩ := density_change P.oppositePair (hc.opposite.trans P.coverNbar_id) m y
    let u := a * Subgroup.inclusion c.le y
    let A := fun n => K n (σ.action m v) * ψ n
    let D := fun n => (χ u : ℂ) * (K (T n) v * ψ (T n))
    have hA : Continuous A := (hK _ (action_mem_smoothVectorsFrechet m hv)).mul hψ
    have hD : Continuous D := continuous_const.mul (((hK _ hv).mul hψ).comp T.continuous)
    have hAD : A 1 = D 1 := by
      apply density_test hc.opposite T hA hD
      intro φ hφ hφc
      obtain ⟨F,hF⟩ := P.exists_section_on_opposite σ x c.long hφ hφc hv
      let b := fun n => φ (R.toUnits (cellChart c hc.opposite (T n) : G))
      have hf (n) : F.val ((T n).val⁻¹ * c.long) = b n • v := by
        have he : c.long * (cellChart c hc.opposite (T n)).val = (T n).val⁻¹ * c.long := by
          change c.long * (c.long⁻¹ * (T n).val⁻¹ * c.long) = _
          group
        rw [← he]
        exact hF _
      have hl (n : c.domain) : k (Ind P σ x u F) n = b n * A n := by
        have he : u.val⁻¹ * (n.val⁻¹ * c.long) = ((T n).val⁻¹ * c.long) * (m : G)⁻¹ := by
          change (a.val * y.val)⁻¹ * _ = _
          rw [ht, ha]
          group
        change K n (F.val (u.val⁻¹ * (n.val⁻¹ * c.long))) * ψ n = _
        rw [he, density_section, hf, map_smul, map_smul, smul_eq_mul, mul_assoc]
      have hr (n : c.domain) : (χ u : ℂ) * k F (T n) = b n * D n := by
        change (χ u : ℂ) * (K (T n) (F.val ((T n).val⁻¹ * c.long)) * ψ (T n)) = _
        rw [hf, map_smul, smul_eq_mul]
        unfold D
        ring
      have h := hJ u F
      rw [← hmap (k F), ← integral_const_mul] at h
      simp_rw [hl,hr] at h
      exact h
    change K 1 (σ.action m v) * ψ 1 = (χ u : ℂ) * (K (T 1) v * ψ (T 1)) at hAD
    rw [hψ1, mul_one, ht1, show χ u = χ a * χ (Subgroup.inclusion c.le y) from map_mul χ _ _,
      Units.val_mul] at hAD
    rw [hAD]
    unfold ψ
    field_simp
  constructor
  · intro y v hv
    have hp := (pair 1 1 (by simp) y v hv).symm
    simp at hp
    exact hp
  · exact fun m a ha => pair m a ha 1

end Langlands.Endoscopy.GenericIntertwining.SmoothModel

import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellAwayTraceStatement
import Langlands.Shimura.ProductLevelHecke
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Hecke.LevelHeckeTransport
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Product levels and simultaneous trace transport -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open _root_.CategoryTheory Langlands.Global KottwitzUnramified LevelHecke CompactOpenLevel

section Product

variable {H G W : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (H × G) W) (R : CompactOpenLevel H)

omit [IsTopologicalGroup H] [IsTopologicalGroup G] in
private theorem admissible_away (hρ : IsAdmissible ρ) :
    IsAdmissible (awayRep ρ R.subgroup) := by
  refine ⟨isSmooth_awayRep hρ.1 _, fun K => ?_⟩
  let P := R.openSubgroup.prod K
  have : Module.Finite ℂ (fixedVectors ρ P.toSubgroup) := hρ.2 P
  let ι : fixedVectors (awayRep ρ R.subgroup) K.toSubgroup →ₗ[ℂ]
      fixedVectors ρ P.toSubgroup :=
    { toFun := fun v => ⟨v.val.val, fun k => by
        have hk := Subgroup.mem_prod.mp k.property
        have h₁ : ρ (k.val.1, 1) v.val.val = v.val.val :=
          v.val.property ⟨(k.val.1, 1), Subgroup.mem_prod.mpr ⟨hk.1, Subgroup.mem_bot.mpr rfl⟩⟩
        have h₂ : ρ (1, k.val.2) v.val.val = v.val.val :=
          congrArg Subtype.val (v.property ⟨_, hk.2⟩)
        have e : k.val = (k.val.1, 1) * (1, k.val.2) := by simp
        change ρ k.val v.val.val = v.val.val
        rw [e, map_mul, Module.End.mul_apply, h₂, h₁]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective ι
  intro v w h
  have hh := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext hh)

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem mem_left_iff (v : W) :
    v ∈ fixedVectors (ρ.comp (MonoidHom.inl H G)) R.subgroup ↔
      v ∈ fixedVectors ρ (R.subgroup.prod ⊥) := by
  constructor
  · intro hv k
    have hk := Subgroup.mem_prod.mp k.property
    have e : k.val = (k.val.1, 1) := Prod.ext rfl (Subgroup.mem_bot.mp hk.2)
    change ρ k.val v = v
    rw [e]
    exact hv ⟨_, hk.1⟩
  · intro hv k
    exact hv ⟨(k.val, 1), Subgroup.mem_prod.mpr ⟨k.property, Subgroup.mem_bot.mpr rfl⟩⟩

omit [IsTopologicalGroup G] in
/-- Compress an ambient operator commuting with the second factor. On vectors
whose images are already fixed by the first level the projection does nothing. -/
private theorem compress_away (hρ : IsSmooth ρ) (T : Module.End ℂ W)
    (hT : ∀ a : G, ∀ v, T (ρ (1, a) v) = ρ (1, a) (T v)) :
    ∃ u : (awayRep ρ R.subgroup).IntertwiningMap (awayRep ρ R.subgroup),
      ∀ v w : fixedVectors ρ (R.subgroup.prod ⊥), T v = w → u v = w := by
  let σ : Representation ℂ H W := ρ.comp (MonoidHom.inl H G)
  have hσ : IsSmooth σ := isSmooth_comp _ (continuous_id.prodMk continuous_const) hρ
  let P := Compact.averageMap σ hσ R.openSubgroup R.isCompact
  have hP (a : G) (v : W) : P (ρ (1, a) v) = ρ (1, a) (P v) := by
    let L : σ.IntertwiningMap σ := LinearMap.intertwiningMap_of_isIntertwiningMap σ σ
      (ρ (1, a)) fun b x => by
        change ρ (1, a) (ρ (b, 1) x) = ρ (b, 1) (ρ (1, a) x)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        simp
    exact (LinearMap.congr_fun (Compact.averageMap_commute σ σ hσ hσ R.openSubgroup
      R.isCompact L) v).symm
  let L := (P ∘ₗ T).restrict (p := fixedVectors ρ (R.subgroup.prod ⊥)) fun v _ =>
    (mem_left_iff ρ R _).mp
      (Compact.averageMap_mem_fixedVectors σ hσ R.openSubgroup R.isCompact (T v))
  refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L ?_, ?_⟩
  · intro a v
    apply Subtype.ext
    change P (T (ρ (1, a) v)) = ρ (1, a) (P (T v))
    rw [hT, hP]
  · intro v w hw
    apply Subtype.ext
    change P (T v) = w.val
    rw [hw]
    exact Compact.averageMap_id σ hσ R.openSubgroup R.isCompact w.val
      ((mem_left_iff ρ R _).mpr w.property)

/-- Realize the operator on the away factor using the same endomorphism
at all compact open subgroups of the second factor. -/
private theorem realize_away (hρ : IsSmooth ρ) (y : H) (F : Module.End ℂ W)
    (hF : ∀ a : G, ∀ v, F (ρ (1, a) v) = ρ (1, a) (F v)) :
    ∃ u : (awayRep ρ R.subgroup).IntertwiningMap (awayRep ρ R.subgroup),
    ∀ (J : CompactOpenLevel G) (a : G)
      (v : fixedVectors (awayRep ρ R.subgroup) J.subgroup)
      (w : fixedVectors ρ (prod R J).subgroup), F v.val.val = w.val →
      awayFixedEquiv ρ R J (heckeOperator (awayRep ρ R.subgroup) J J a
        (fixedVectorsMap u J.subgroup v)) = heckeOperator ρ (prod R J) (prod R J) (y, a) w := by
  let T : Module.End ℂ W := ∑ q : HeckeCosets R R y, ρ ((q.out : H) * y, 1) ∘ₗ F
  have hT (a : G) (v : W) : T (ρ (1, a) v) = ρ (1, a) (T v) := by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, hF, map_sum]
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [← Module.End.mul_apply, ← map_mul]
    conv_rhs => rw [← Module.End.mul_apply, ← map_mul]
    simp
  obtain ⟨u, hu⟩ := compress_away ρ R hρ T hT
  refine ⟨u, fun J a v w hw => ?_⟩
  rw [awayFixedEquiv_heckeOperator, heckeOperator_prod_eq_right_comp_left ρ R R y J J a w]
  apply congrArg (heckeOperator ρ (prod R J) (prod R J) (1, a))
  let z := heckeOperator ρ (prod R J) (prod R J) (y, 1) w
  have hz : T v.val.val = z.val := by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, hw, z, heckeOperator_prod_apply]
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [Fintype.sum_subsingleton _ ((1 : J.subgroup) : HeckeCosets J J 1)]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [cosetTerm_prod_symm_mk, OneMemClass.coe_one, one_mul]
  have h := congrArg Subtype.val (hu v.val ((awayFixedEquiv ρ R J).symm z).val hz)
  exact Subtype.ext h

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (π : Representation ℂ D W)

/-- Use the product in the order `H × G`, so the varying level is on the right. -/
private theorem product_trace (hπ : IsAdmissible π) (b : D ≃ₜ* H × G)
    (y : H) (F : Module.End ℂ W)
    (hF : ∀ a : G, ∀ v, F (π (b.symm (1, a)) v) = π (b.symm (1, a)) (F v)) :
    ∃ V : SmoothRep.{0,0,0} ℂ G, V.IsAdmissible ∧
    ∃ u : V.representation.IntertwiningMap V.representation,
    ∀ (J : CompactOpenLevel G) (U : CompactOpenLevel D),
      (prod R J).subgroup.map b.symm.toMonoidHom = U.subgroup →
      ∀ (g : D), (b g).1 = y →
      ∀ B : Module.End ℂ (fixedVectors π U.subgroup), (∀ v, F v.val = (B v).val) →
        LinearMap.trace ℂ _ (heckeOperator π U U g ∘ₗ B) =
          LinearMap.trace ℂ _ (heckeOperator V.representation J J (b g).2 ∘ₗ
            fixedVectorsMap u J.subgroup) := by
  let σ : Representation ℂ (H × G) W := π.comp b.symm.toMonoidHom
  have hσ : IsAdmissible σ := isAdmissible_comp_continuousMulEquiv π b.symm hπ
  obtain ⟨u, hu⟩ := realize_away σ R hσ.1 y F hF
  refine ⟨SmoothRep.of (awayRep σ R.subgroup) (isSmooth_awayRep hσ.1 _),
    admissible_away σ R hσ, u, fun J U hU g hg B hB => ?_⟩
  let P := prod R J
  let E : fixedVectors σ P.subgroup ≃ₗ[ℂ] fixedVectors π U.subgroup :=
    { toFun := fixedVectorsOfEquiv b.symm.toMulEquiv hU π
      invFun := fun w => ⟨w.val, fun k => w.property ⟨b.symm k.val, by
        rw [← hU]
        exact Subgroup.mem_map_of_mem b.symm.toMonoidHom k.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE (w : fixedVectors σ P.subgroup) : E (heckeOperator σ P P (y, (b g).2) w) =
      heckeOperator π U U g (E w) := by
    have h := levelHeckeCongr_smul b.symm.toMulEquiv hU π (doubleCoset P (b g)) w
    rw [levelHeckeCongr_doubleCoset b.symm.toMulEquiv P U hU,
      doubleCoset_smul, doubleCoset_smul] at h
    have hb : b.symm.toMulEquiv (b g) = g := b.symm_apply_apply g
    rw [hb] at h
    rw [← hg, Prod.mk.eta]
    exact Subtype.ext h.symm
  let e := (awayFixedEquiv σ R J).trans E
  refine Eq.trans ?_ (LinearMap.trace_conj' _ e)
  apply congrArg (LinearMap.trace ℂ _)
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := e.surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  have h := hu J (b g).2 v (E.symm (B (e v))) (hB (e v))
  exact ((congrArg E h).trans (hE _)).symm

end Product

/-- At the original level a label in the auxiliary subgroup leaves the
trace unchanged. There is no factor from the volume of the subgroup. -/
theorem regularCell_trace_of_mem {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : SmoothRep.{0,0,0} ℂ G)
    (u : V.representation.IntertwiningMap V.representation) (J : CompactOpenLevel G)
    {x : G} (hx : x ∈ J.subgroup) :
    LinearMap.trace ℂ _ (heckeOperator V.representation J J x ∘ₗ fixedVectorsMap u J.subgroup) =
      LinearMap.trace ℂ _ (fixedVectorsMap u J.subgroup) := by
  have h := heckeOperator_mul_right (K := J) V.representation 1 hx
  rw [one_mul, heckeOperator_self] at h
  rw [h, LinearMap.id_comp]

/-- The difference of the two traces is a single Hecke trace on the
auxiliary factor, simultaneously at all compatible compact opens. -/
theorem exists_regularCellAwayTrace : RegularCellAwayTraceStatement := by
  intro A _ _ _ G H Γ _ _ _ _ _ _ _ τ X hX γ n e R y p _ Lp f he
  let b : τ.FiniteAdelicPoints ≃ₜ* H × G :=
    { e.toMulEquiv.trans MulEquiv.prodComm with
      continuous_toFun := continuous_swap.comp e.continuous
      continuous_invFun := e.symm.continuous.comp continuous_swap }
  let π := X.V.representation
  let M : Module.End ℂ X.V := (X.ρ γ).asHom.hom.hom.toLinearMap
  let c := (KottwitzLocal.rationalHeckeCoefficients (L := ℂ) f).val
  let L : Module.End ℂ X.V := c.sum fun q r => r • π (localInclusion p τ q.out)
  let F := (n : ℂ) • M - L
  have hF (a : G) (v : X.V) : F (π (b.symm (1, a)) v) = π (b.symm (1, a)) (F v) := by
    have hM : M (π (b.symm (1, a)) v) = π (b.symm (1, a)) (M v) :=
      Representation.IntertwiningMap.isIntertwining _ _ (X.ρ γ).asHom.hom.hom _ _
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, hM, map_sub, map_smul]
    apply congrArg ((n : ℂ) • π (b.symm (1, a)) (M v) - ·)
    simp only [L, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun q _ => congrArg (c q • ·) ?_
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    apply congrArg (fun z => π z v)
    apply b.injective
    rw [map_mul, map_mul, b.apply_symm_apply]
    have hb : (b (localInclusion p τ q.out)).2 = 1 := he _
    exact Prod.ext (by simp) (by simp [hb])
  obtain ⟨V, hV, u, hu⟩ := product_trace R π hX b y F hF
  refine ⟨V, hV, u, fun J U hU Kaway hsplit g hg => ?_⟩
  have hP : (prod R J).subgroup.map b.symm.toMonoidHom = U.subgroup := by
    rw [Subgroup.map_equiv_eq_comap_symm' b.symm.toMulEquiv]
    ext z
    change ((e z).2 ∈ R.subgroup ∧ (e z).1 ∈ J.subgroup) ↔ z ∈ U.subgroup
    rw [and_comm]
    change e.toMonoidHom z ∈ J.subgroup.prod R.subgroup ↔ _
    rw [← hU]
    exact Subgroup.mem_map_iff_mem e.injective
  let B := (n : ℂ) • fixedGroupOperator X U.subgroup γ -
    splitLocalHeckeAction X.V.representation hsplit f
  have hB (v : fixedVectors π U.subgroup) : F v.val = (B v).val := by
    have hL : L v.val = (splitLocalHeckeAction π hsplit f v).val := by
      rw [splitLocalHeckeAction_coe, KottwitzLocal.sphericalHeckeAction, heckeAct_apply]
      simp only [L, c, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
      rfl
    rw [show F v.val = (n : ℂ) • M v.val - L v.val from rfl, hL]
    rfl
  have h := hu J U hP g hg B hB
  unfold B at h
  rw [LinearMap.comp_sub, LinearMap.comp_smul, map_sub, map_smul,
    smul_eq_mul] at h
  exact h

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

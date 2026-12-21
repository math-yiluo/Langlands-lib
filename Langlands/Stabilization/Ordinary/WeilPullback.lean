import Langlands.Endoscopy.Data.LocalizationOut

/-! # Pulling global endoscopic data back along a change of Weil group -/

noncomputable section
namespace Langlands.Endoscopy.Data

open Generic Parameter
open scoped Pointwise
universe u v t r s
variable {W : Type u} [Group W] {V : Type v} [Group V]
  [TopologicalSpace W] [TopologicalSpace V]
  {L : TwistedMatrixLGroup W} {a b : W → ComplexGL L.n}
  {p : V →ₜ* W}

namespace EndoscopicDatum

/-- A closed condition on the ambient L-group can be tested over a dense
subgroup. The splitting of the endoscopic subgroup supplies a continuous
family of test points through each of its elements. -/
theorem induction_of_dense (D : EndoscopicDatum L a) (hp : DenseRange p)
    {P : ComplexGL L.n × W → Prop} (hP : IsClosed {x : L.group | P x.val})
    (h : ∀ x ∈ D.group.comap (overWeilMap L.n p.toMonoidHom),
      P (x.1, p x.2)) (y : ComplexGL L.n × W) (hy : y ∈ D.group) : P y := by
  obtain ⟨c, hc, hmem⟩ := D.split
  let k := y * (c y.2)⁻¹
  have hk : k ∈ D.group := D.group.mul_mem hy (D.group.inv_mem (hmem _).1)
  have hk2 : k.2 = 1 := by simp [k, (hmem y.2).2]
  have ht (w : W) : (k.1 * (c w).1, w) ∈ D.group := by
    have he : (k.1 * (c w).1, w) = k * c w := Prod.ext rfl (by simp [hk2, (hmem w).2])
    rw [he]
    exact D.group.mul_mem hk (hmem _).1
  let t : W → L.group := fun w => ⟨(k.1 * (c w).1, w), D.le (ht w)⟩
  have hct : Continuous t :=
    ((continuous_const.mul hc.fst).prodMk continuous_id).subtype_mk _
  have hi : P (t y.2).val :=
    hp.induction_on (p := fun w => P (t w).val) y.2 (hP.preimage hct)
      (fun v => h (k.1 * (c (p v)).1, v) (ht (p v)))
  have he : (t y.2).val = y := Prod.ext (by simp [t, k]) rfl
  rwa [he] at hi

omit [TopologicalSpace W] in
private theorem conj_pair (x : ComplexGL L.n) (y : ComplexGL L.n × W) :
    (x, (1 : W)) * y * (x, (1 : W))⁻¹ = (x * y.1 * x⁻¹, y.2) :=
  Prod.ext rfl (by simp)

omit [TopologicalSpace W] in
private theorem conj_le_iff {A B : Subgroup (ComplexGL L.n × W)} {x : ComplexGL L.n} :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • A ≤ B ↔
      ∀ y ∈ A, (x * y.1 * x⁻¹, y.2) ∈ B := by
  rw [Subgroup.pointwise_smul_subset_iff]
  change (∀ ⦃y⦄, y ∈ A → y ∈ _ ) ↔ _
  simp only [Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul,
    MonoidHom.inl_apply, conj_pair (L := L)]

private theorem conj_le_comap_iff (D : EndoscopicDatum L a) (E : EndoscopicDatum L b)
    (hp : DenseRange p) {x : ComplexGL L.n} (hx : x ∈ L.dual) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) V x) •
      D.group.comap (overWeilMap L.n p.toMonoidHom) ≤
        E.group.comap (overWeilMap L.n p.toMonoidHom) ↔
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group ≤ E.group := by
  rw [conj_le_iff (L := L.weilPullback p.toMonoidHom), conj_le_iff (L := L)]
  refine ⟨fun h => D.induction_of_dense hp ?_ (fun y hy => h y hy),
    fun h y hy => h (y.1, p y.2) hy⟩
  have hm (y : L.group) : (x * y.val.1 * x⁻¹, y.val.2) ∈ L.group := by
    have h1 : (x, (1 : W)) ∈ L.group := hx
    rw [← conj_pair (L := L)]
    exact L.group.mul_mem (L.group.mul_mem h1 y.property) (L.group.inv_mem h1)
  let c : L.group → L.group := fun y => ⟨_, hm y⟩
  have hc : Continuous c :=
    (((continuous_const.mul continuous_subtype_val.fst).mul continuous_const).prodMk
      continuous_subtype_val.snd).subtype_mk _
  exact E.isClosed.preimage hc

theorem conj_group_comap_iff (D : EndoscopicDatum L a) (E : EndoscopicDatum L b)
    (hp : DenseRange p) {x : ComplexGL L.n} (hx : x ∈ L.dual) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) V x) •
      D.group.comap (overWeilMap L.n p.toMonoidHom) =
        E.group.comap (overWeilMap L.n p.toMonoidHom) ↔
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = E.group := by
  rw [le_antisymm_iff, le_antisymm_iff (a := _ • D.group), D.conj_le_comap_iff E hp hx,
    Subgroup.subset_pointwise_smul_iff, Subgroup.subset_pointwise_smul_iff,
    ← map_inv, ← map_inv, ← map_inv, ← map_inv,
    E.conj_le_comap_iff D hp (L.dual.inv_mem hx)]

theorem isElliptic_weilPullback_iff (D : EndoscopicDatum L a) (hp : DenseRange p) :
    (D.weilPullback p).IsElliptic ↔ D.IsElliptic := by
  have hd : (D.weilPullback p).dual = D.dual := D.dual_pullbackWith p _ _
  have hc : center (L.weilPullback p.toMonoidHom).toMatrixLGroup = center L.toMatrixLGroup :=
    center_weilPullback _ _
  have he (h : ComplexGL L.n) :
      (∀ y ∈ (D.weilPullback p).group, h * y.1 = y.1 * h) ↔
        ∀ y ∈ D.group, h * y.1 = y.1 * h := by
    refine ⟨fun e => D.induction_of_dense hp ?_ (fun y hy => e y hy),
      fun e y hy => e (y.1, p y.2) hy⟩
    exact isClosed_eq (continuous_const.mul continuous_subtype_val.fst)
      (continuous_subtype_val.fst.mul continuous_const)
  unfold IsElliptic
  rw [hd, hc]
  simp only [MonoidHom.inl_apply, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    one_mul, mul_one, and_true, he]

end EndoscopicDatum

namespace GlobalEndoscopicDatum

variable {ι : Type t} {Wv : ι → Type r} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {Vv : ι → Type s} [∀ i, Group (Vv i)] [∀ i, TopologicalSpace (Vv i)]
  {f : ∀ i, Wv i →ₜ* W} (D E : GlobalEndoscopicDatum L a f)
  (π : V →ₜ* W) (g : ∀ i, Vv i →ₜ* V) (q : ∀ i, Vv i →ₜ* Wv i)
  (comm : ∀ i u, π (g i u) = f i (q i u))

/-- Change the global and local Weil groups in a commuting family of
localization squares. The actual cocycle is pulled back along with its class. -/
def weilPullback : GlobalEndoscopicDatum (L.weilPullback π.toMonoidHom) (a ∘ π) g where
  isCocycle := D.isCocycle.weilPullback π
  cocycle := D.cocycle ∘ π
  datum := D.datum.weilPullback π
  cocycle_eq := congrArg (· ∘ π) D.cocycle_eq
  locallyCohomologous i := by
    obtain ⟨z, hz, he⟩ := D.locallyCohomologous i
    refine ⟨z, ?_, fun y hy => ?_⟩
    · rw [center_weilPullback] at hz
      rw [center_weilPullback]
      exact (center_weilPullback L.toMatrixLGroup π.toMonoidHom).symm ▸ hz
    · change (y.1, π (g i y.2)) ∈ L.group at hy
      change D.cocycle (π (g i y.2)) = a (π (g i y.2)) * _
      rw [comm] at hy ⊢
      exact he (y.1, q i y.2) hy

theorem weilPullback_dual : (D.weilPullback π g q comm).datum.dual = D.datum.dual :=
  D.datum.dual_pullbackWith π _ _

theorem isEquivalence_weilPullback_iff (hπ : DenseRange π) (x : ComplexGL L.n) :
    (D.weilPullback π g q comm).IsEquivalence (E.weilPullback π g q comm) x ↔
      D.IsEquivalence E x := by
  unfold IsEquivalence
  have hd : (L.weilPullback π.toMonoidHom).dual = L.dual := dual_weilPullback _ _
  have hc : center (L.weilPullback π.toMonoidHom).toMatrixLGroup = center L.toMatrixLGroup :=
    center_weilPullback _ _
  rw [hd, hc]
  exact and_congr_right fun hx =>
    and_congr (D.datum.conj_group_comap_iff E.datum hπ hx) Iff.rfl

theorem equivalent_weilPullback_iff (hπ : DenseRange π) :
    (D.weilPullback π g q comm).Equivalent (E.weilPullback π g q comm) ↔ D.Equivalent E :=
  exists_congr (D.isEquivalence_weilPullback_iff E π g q comm hπ)

theorem weilPullback_aut (hπ : DenseRange π) :
    (D.weilPullback π g q comm).datum.aut = D.datum.aut := by
  ext x
  exact D.isEquivalence_weilPullback_iff D π g q comm hπ x

theorem weilPullback_outKernel (hπ : DenseRange π) :
    (D.weilPullback π g q comm).datum.outKernel = D.datum.outKernel := by
  ext x
  let E := D.weilPullback π g q comm
  change (x ∈ E.datum.aut ∧ ∃ h ∈ E.datum.dual,
    ∀ y ∈ E.datum.dual, x * y * x⁻¹ = h * y * h⁻¹) ↔
    (x ∈ D.datum.aut ∧ ∃ h ∈ D.datum.dual,
    ∀ y ∈ D.datum.dual, x * y * x⁻¹ = h * y * h⁻¹)
  rw [show E.datum.aut = _ from D.weilPullback_aut π g q comm hπ,
    show E.datum.dual = _ from D.weilPullback_dual π g q comm]

/-- A dense change of Weil group preserves the outer automorphism group,
using the same matrix representatives on both sides. -/
def weilPullbackOut (hπ : DenseRange π) :
    D.datum.Out ≃* (D.weilPullback π g q comm).datum.Out := by
  let e := MulEquiv.subgroupCongr (D.weilPullback_aut π g q comm hπ).symm
  refine QuotientGroup.congr _ _ e ?_
  rw [Subgroup.map_equiv_eq_comap_symm]
  ext x
  change x.val ∈ D.datum.outKernel ↔ x.val ∈ (D.weilPullback π g q comm).datum.outKernel
  rw [D.weilPullback_outKernel π g q comm hπ]

theorem weilPullbackOut_mk (hπ : DenseRange π) (x : D.datum.aut) :
    D.weilPullbackOut π g q comm hπ (QuotientGroup.mk x) =
      QuotientGroup.mk (MulEquiv.subgroupCongr (D.weilPullback_aut π g q comm hπ).symm x) :=
  rfl

end GlobalEndoscopicDatum

end Langlands.Endoscopy.Data

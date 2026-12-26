import Langlands.Endoscopy.CoTempered.LeviProduct
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.LeviProduct
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis MeasureTheory BaseChange
open Classification.PacketTable.Transfers.Operators CoTempered.PairedExtension
open scoped TensorProduct Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {F : R.LeviFactors p}
    {w : p.Weyl} {s : A (B.P p.residual).I} {ε : (B.group p.residual).X}
    {U : R.linear.Twists p}

/-- The sum `d⁻¹ ∑ⱼ aⱼ z(cⱼ) Θⱼ(h)` over the occurrences `j` of the packet at `x`:
the character `Θⱼ` of the label of `j`, weighted by its Arthur sign `aⱼ` and the
scalar `z(cⱼ)` of its support class, divided by the index `d` of the group type. -/
def weighted (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (z : (B.packet x).Support → ℂ) (h : B.S.Test (B.P x).group) :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ j, B.sign x j (B.P x).sArthur *
      (z ((B.packet x).toSupport j) * B.S.theta (B.P x).group ((B.packet x).label j) h)

variable {z : p.Class → ℂ}

private theorem shift (c : p.Class)
    (hz : R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (ε : (B.group p.residual).X) :
    R.shifted p w s ε c = z c • TensorProduct.map (U.signed w).toLinearMap
      (((B.group p.residual).model c.val).representation ε) := by
  unfold shifted
  rw [show (R.extension p w _ c).toLinearMap = _ from hz]
  apply TensorProduct.ext'
  intro v y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, PacketTable.GeneralLinear.inducing,
    PacketTable.GeneralLinear.Twists.levi, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply, LinearEquiv.refl_apply,
    TensorProduct.map_tmul]

/-- If on each inducing space the fixed extension at `s` is `z c` times the signed
GL operator tensored with the identity (`ScalarAt`), then the weighted extension
trace `F.trace w s ε f h` is the signed GL trace `F.glTrace U w f` times
`weighted B p.residual z h`, for every residual shift `ε` and all tests `f`, `h`. -/
theorem factor (F : R.LeviFactors p)
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (ε : (B.group p.residual).X) (f : SchwartzBruhat (R.linear.tuples p))
    (h : B.S.Test (B.P p.residual).group) :
    F.trace w s ε f h = F.glTrace U w f * weighted B p.residual z h := by
  let := F.countGL
  let := F.countRes
  unfold LeviFactors.trace weighted
  rw [mul_left_comm (F.glTrace U w f), Finset.mul_sum _ _ (F.glTrace U w f)]
  refine congrArg (fun t : ℂ => (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ * t)
    (Finset.sum_congr rfl fun j _ => ?_)
  let c := (B.packet p.residual).toSupport j
  dsimp only
  rw [shift c (hz c), twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul,
    twisted_tensor (R.linear.glGroup p) (B.group p.residual) (R.linear.product p)
      ((B.group p.residual).model c.val).representation (R.linear.product_admissible p)
      c.val.property (R.inducing_admissible p c), twisted_translate,
    mul_left_comm (F.glTrace U w f), mul_left_comm (z c)]
  rfl

private theorem supported (M : Matching F w s ε U)
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (he : D.ECR2 p.residual) (h : B.S.Test (B.P p.residual).group)
    (hh : B.S.Support (B.P p.residual) s h) :
    weighted B p.residual z h = B.S.distribution (B.P p.residual) (B.packet p.residual) s h := by
  obtain ⟨n, k, hm, hr, hj⟩ := M.product h hh
  have rel : ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n := by
    by_cases h1 : n = 1
    · rw [ECR.Parabolic.TensorRelation, ite_eq_left h1]
      exact he s
    · exact hr h1
  have eq : F.trace w s ε M.f h = M.stable M.g * ∑ j, (D.E p.residual s).value (k j) :=
    M.normalization _ M.g n k hj
  rw [factor F hz, M.comparison, rel.apply hh hm] at eq
  exact mul_left_cancel₀ M.nonzero eq

private theorem outside (M : Matching F w s ε U)
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (ho : B.C.kind (B.P p.residual).group = .evenO)
    (h : B.S.Test (B.P p.residual).group) (hh : B.S.OnComponent ((B.P p.residual).family.det s + 1) h) :
    weighted B p.residual z h = 0 := by
  have eq : F.trace w s ε M.f h = M.stable M.g *
      ∑ j : Fin 0, (D.E p.residual s).value (Fin.elim0 j) := by
    apply M.normalization (source (R := R) (p := p) ε M.f h) M.g 0 Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact M.complementary ho h hh
  rw [factor F hz, M.comparison] at eq
  simpa using mul_left_cancel₀ M.nonzero eq

private theorem agree (M : Matching F w s ε U)
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (he : D.ECR2 p.residual) (hc : Tempered.ResidualComponent B p.residual s ε)
    (h : B.S.Test (B.P p.residual).group) :
    weighted B p.residual z h = B.S.distribution (B.P p.residual) (B.packet p.residual) s h := by
  rcases hc with ⟨hne, _⟩ | ⟨ho, _, tests, ⟨t, ⟨a⟩⟩, _⟩
  · exact supported M hz he h (fun e => (hne e).elim)
  obtain ⟨h₁, h₂, on₁, on₂, add⟩ := tests.split ((B.P p.residual).family.det s) h
  have left := supported M hz he h₁ (B.S.support_of_component on₁)
  have right := outside M hz ho h₂ on₂
  have hdet : (B.P p.residual).family.det (s + (B.P p.residual).sArthur) =
      (B.P p.residual).family.det s := by rw [map_add, (B.P p.residual).det_sArthur, add_zero]
  have hv := a.vanish t.commutes_single (s + (B.P p.residual).sArthur)
    (f := h₂) (by rw [hdet]; exact on₂)
  rw [ECR.Spectrum.weightedValue_single] at hv
  have aux (z' : (B.packet p.residual).Occ → ℂ) :
      (∑ j, z' j * B.S.theta (B.P p.residual).group ((B.packet p.residual).label j) h) =
        (∑ j, z' j * B.S.theta (B.P p.residual).group ((B.packet p.residual).label j) h₁) +
        ∑ j, z' j * B.S.theta (B.P p.residual).group ((B.packet p.residual).label j) h₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [add, mul_add]
  unfold weighted ECR.Spectrum.distribution at *
  simp only [← mul_assoc] at left right ⊢
  rw [aux, aux (fun j => (B.packet p.residual).pairing j
    ((B.P p.residual).family.centralRelations.mkQ (s + (B.P p.residual).sArthur))),
    hv, add_zero, mul_add, left, right, add_zero]

private theorem twist_equiv (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (reg : (B.group x).haar.Regular) (hi : B.Independent x)
    (tests : B.S.ComponentTests (B.P x).group)
    (χ : (B.group x).X →* ℂˣ) (hχ : ∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1)
    (t : B.S.DetTwist (B.P x).group) (c d : (B.packet x).Support) (hd : d.val = t.twist c.val) :
    ∃ e : (B.group x).model c.val ≃ₗ[ℂ] (B.group x).model d.val,
      ∀ y v, e (((B.group x).model c.val).representation y v) =
        parityCharacter (B.S.component (B.P x).group y) •
          ((B.group x).model d.val).representation y (e v) := by
  obtain ⟨t', ht⟩ := (Tempered.residualSpectrum B x reg).2.2 χ hχ
  have hclass : t'.twist d.val = c.val := by
    rw [hd]
    refine Eq.trans ?_ (t.involutive c.val)
    apply LinearIndependent.injective hi
    funext h
    obtain ⟨h₀, h₁, on₀, on₁, ha⟩ := tests.split 0 h
    rw [ha, ha (t.twist _), t'.trace _ _ _ on₀, t'.trace _ _ _ on₁,
      t.trace (t.twist c.val) _ _ on₀, t.trace (t.twist c.val) _ _ on₁]
  have eq := ht d.val
  rw [hclass] at eq
  obtain ⟨e⟩ := eq
  refine ⟨e.toLinearEquiv, fun y v => ?_⟩
  have sign : (χ y : ℂ) = parityCharacter (B.S.component (B.P x).group y) := by
    rw [hχ]
    change _ = parityCharacter (if y ∈ (B.group x).identity then 0 else 1)
    by_cases h : y ∈ (B.group x).identity <;> simp [h, parityCharacter]
  rw [← sign]
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' y) v

set_option maxHeartbeats 1200000 in
private theorem compatible (M : Matching F w s ε U)
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (he : D.ECR2 p.residual) (hc : Tempered.ResidualComponent B p.residual s ε)
    (hp : ∀ j k, (B.packet p.residual).label j = (B.packet p.residual).label k →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) :
    R.DetCompatible p w s ε := by
  intro ho
  have hall := agree M hz he hc
  rcases hc with ⟨hn, _⟩ | ⟨_, hi, tests, ⟨t, ⟨a⟩⟩, χ, u, hχ, hu, _, hε⟩
  · exact (hn ho).elim
  have det : B.S.component (B.P p.residual).group ε = (B.P p.residual).family.det s := by
    rw [hε]
    split
    · next hs =>
      change (if (1 : (B.group p.residual).X) ∈ (B.group p.residual).identity then 0 else 1) = _
      have h1 : (1 : (B.group p.residual).X) ∈ (B.group p.residual).identity :=
        (B.group p.residual).identity.one_mem
      rw [ite_eq_left h1]
      exact Eq.symm (show (B.P p.residual).family.det s = 0 from hs)
    · next hs =>
      change (if u ∈ (B.group p.residual).identity then 0 else 1) = _
      rw [ite_eq_right hu]
      exact ((show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ hs).symm
  have hval (j) : z ((B.packet p.residual).toSupport j) = B.sign p.residual j s := by
    have hpair (k) (h : (B.packet p.residual).toSupport k = (B.packet p.residual).toSupport j) :=
      hp k j (congrArg Subtype.val h)
    apply recover (B := B) (x := p.residual) s z hall _ (weight_ne (p := p) (k := j) rfl hpair)
    intro k hk
    unfold PacketTable.sign
    rw [hpair k hk]
  refine ⟨tests, det, t, a, fun j => ?_⟩
  let c := (B.packet p.residual).toSupport j
  let d := (B.packet p.residual).toSupport (a.perm j)
  let := F.countRes
  have reg : (B.group p.residual).haar.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨e, heq⟩ := twist_equiv B p.residual reg hi tests χ hχ t c d (a.label j)
  refine ⟨e, heq, fun v => ?_⟩
  have hz' : z d = parityCharacter ((B.P p.residual).family.det s) * z c :=
    (hval (a.perm j)).trans ((a.weight j s).trans (congrArg (_ * ·) (hval j).symm))
  rw [shift c (hz c), shift d (hz d), hz']
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul v u =>
    simp only [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, heq, det, TensorProduct.tmul_smul, smul_smul]
    rw [mul_comm (z c)]

end Langlands.Endoscopy.CoTempered.LeviProduct

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators LeviProduct

/-- A single nonvanishing GL transfer determines the comparison on all GL tests. -/
theorem leviProduct : LeviProductStatement := by
  intro W _ _ K B D R x p F U hl he hp w s ε hc M
  choose z hz using fun c => (leviSigned R p U hl c (R.inducing_admissible p c)
    (R.inducing_simple p c)).2.1 w ((B.P p.residual).family.centralRelations.mkQ s)
  refine ⟨ε, ?_, compatible M hz he hc hp, ?_⟩
  · rcases hc with ⟨_, rfl⟩ | ⟨ho, _, _, _, _, u, _, hu, hu₂, hε⟩
    · exact Or.inl rfl
    rw [hε]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨ho, hu, hu₂⟩
  · intro h hh
    obtain ⟨n, k, hm, hr, hj⟩ := M.product h hh
    refine ⟨n, k, hm, hr, fun f => ?_⟩
    have eq : F.trace w s ε M.f h = M.stable M.g * ∑ j, (D.E p.residual s).value (k j) :=
      M.normalization _ M.g n k hj
    rw [factor F hz, M.comparison] at eq
    rw [factor F hz, mul_left_cancel₀ M.nonzero eq]

end Langlands.Endoscopy.CoTempered

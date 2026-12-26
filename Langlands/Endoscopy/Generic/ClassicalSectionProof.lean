import Langlands.Endoscopy.Generic.ClassicalSection
import Langlands.Endoscopy.Generic.EvenRegularRankProof
import Langlands.Endoscopy.Generic.IsometrySectionProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Algebra.Group.Semiconj.Units

/-! # Long strings in the classical groups -/

noncomputable section
open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.Generic
open Filter MulAction Tempered.TraceCartan QuasiSplitUnitary Module HarmonicAnalysis

private theorem skewSection {F : Type} [Field F] {E : Type} [NontriviallyNormedField E]
    [CompleteSpace E] [CharZero E] [Algebra F E] [FiniteDimensional F E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Matrix ι ι E)ˣ)
    (V : Submodule F (Matrix ι ι E)) [MulAction G V]
    (σ : Matrix ι ι E → Matrix ι ι E) (b : Matrix ι ι E) (n r : ℕ)
    (hb : IsUnit b) (hσ : Continuous σ) (h1 : σ 1 = 1)
    (hm : ∀ u v, σ (u*v) = σ v * σ u) (hsub : ∀ u v, σ (u-v) = σ u - σ v)
    (hi : ∀ u, σ (σ u) = u) (hs : σ b = b ∨ σ b = -b)
    (hv : ∀ z, z ∈ V ↔ σ z * b + b * z = 0)
    (hg : ∀ᶠ u : (Matrix ι ι E)ˣ in 𝓝 1, σ u.val * b * u.val = b → u ∈ G)
    (act : ∀ (g : G) (x : V), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (hd : Fintype.card ι ≤ n+2) (x : V) (hp : x.val ^ (n+1) = 0) (hx : x.val ^ n ≠ 0)
    (hr : finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype)) = r) :
    (∃ D : V →ₗ[F] V, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
      finrank F (LinearMap.range D) = r) ∧
    ∃ s : V → G, s x = 1 ∧ ContinuousAt s x ∧
      ∀ᶠ y in 𝓝 x, y ∈ orbit G x → s y • x = y := by
  classical
  constructor
  · let A := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype
    have hA (z : V) : A z ∈ V := by
      have hx' := eq_neg_of_add_eq_zero_left ((hv _).mp x.property)
      have hz' := eq_neg_of_add_eq_zero_left ((hv _).mp z.property)
      change x.val * z.val - z.val * x.val ∈ V
      rw [hv,hsub,hm,hm,sub_mul,mul_assoc,mul_assoc,hx',hz',mul_neg,mul_neg,
        ← mul_assoc,← mul_assoc,hx',hz',neg_mul,neg_mul,neg_neg,neg_neg,mul_assoc,mul_assoc,mul_sub]
      abel
    let D := A.codRestrict V hA
    refine ⟨D,fun _ => rfl,?_⟩
    have hker : LinearMap.ker D = LinearMap.ker A := by
      ext y
      rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
      rfl
    apply Nat.add_right_cancel (m := finrank F (LinearMap.ker D))
    rw [LinearMap.finrank_range_add_finrank_ker,hker,← hr]
    exact A.finrank_range_add_finrank_ker.symm
  obtain ⟨u,hu,hu'⟩ := isometrySection σ hb.unit n x.val hσ h1 hm hi hs
    ((hv _).mp x.property) hd hp hx
  let s (y : V) : G := if h : u y.val ∈ G then ⟨u y.val,h⟩ else 1
  have ht : Tendsto (fun y : V => u y.val) (𝓝 x) (𝓝 1) := hu.comp (continuous_subtype_val.tendsto x)
  have hlim : Tendsto s (𝓝 x) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    intro U hU
    have hone : (1 : (Matrix ι ι E)ˣ) ∈ U := mem_of_mem_nhds hU
    change {y | (s y).val ∈ U} ∈ 𝓝 x
    filter_upwards [show {y | u y.val ∈ U} ∈ 𝓝 x from ht hU] with y hy
    unfold s
    split
    · exact hy
    · exact hone
  have hsx : s x = 1 := tendsto_nhds_unique (tendsto_pure_nhds s x) (hlim.mono_left (pure_le_nhds x))
  refine ⟨s,hsx,by rwa [ContinuousAt,hsx],?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hu',ht.eventually hg] with y hy hgy
  intro h
  have hy0 : y.val ^ (n+1) = 0 := by
    obtain ⟨g,rfl⟩ := h
    rw [act,Units.conj_pow,hp,mul_zero,zero_mul]
  obtain ⟨huG,huy⟩ := hy hy0 ((hv _).mp y.property)
  apply Subtype.ext
  rw [act,show (s y).val = u y.val by simp [s,hgy huG],← huy,mul_assoc,Units.mul_inv,mul_one]

open EvenOrthogonal UnitaryRegular UnitaryLowerRank in
theorem classicalSection : ClassicalSectionStatement := by
  intro F _ _ _ _ _
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  constructor
  · intro m d G Y x hn hx
    let := evenLinearAdjoint m d
    have hb := EvenLowerRank.gram_unit m d
    obtain ⟨hp,hr⟩ := evenRegularRank F m d x hn
    refine skewSection G Y Matrix.transpose (gram m d) (2*m) _ hb
      continuous_id.matrix_transpose Matrix.transpose_one Matrix.transpose_mul Matrix.transpose_sub
      Matrix.transpose_transpose (.inl (EvenLowerRank.gram_symm m d)) (fun _ => Iff.rfl)
      ?_ (fun _ _ => rfl) (by simp [Index,Half,two_mul]; omega) x hp hx (hr.mpr hx)
    have hdet : Tendsto (fun u : (Matrix (Index m) (Index m) F)ˣ => u.val.det) (𝓝 1) (𝓝 1) := by
      simpa only [Units.val_one,Matrix.det_one] using! (Units.continuous_val.matrix_det.tendsto
        (1 : (Matrix (Index m) (Index m) F)ˣ))
    filter_upwards [hdet.eventually ((isOpen_ne_fun continuous_id continuous_const).eventually_mem
      (show (1 : F) ≠ -1 by norm_num))] with u hu hi
    refine ⟨hi,?_⟩
    have he := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at he
    have hs : u.val.det ^ 2 = 1 := by
      apply ((Matrix.isUnit_iff_isUnit_det _).mp hb).mul_left_inj.mp
      rw [one_mul,sq,mul_assoc,mul_comm _ (gram m d).det,← mul_assoc]
      exact he
    exact (sq_eq_one_iff.mp hs).resolve_right hu
  · intro a _ n G Y x hn hx
    let := LocalField.FiniteExtension.normedField F (Extension a)
    let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
    let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let : IsModuleTopology F (Mat a (n+1)) := isModuleTopology_matrix F _ _
    let := unitaryLinearAdjoint a (n+1)
    have hp : x.val ^ (n+1) = 0 := by simpa only [Fintype.card_fin] using NilpotentString.power hn
    have hr := (unitaryRegularRank F a (n+1) x (Nat.succ_pos _) hn).mpr hx
    exact skewSection G Y (sigma a (n+1)) (J a (n+1)) n _ (gram_unit a _)
      (continuous_of_linearMap' (sigma a _)) Matrix.conjTranspose_one Matrix.conjTranspose_mul
      (map_sub (sigma a _)) Matrix.conjTranspose_conjTranspose (gram_sign a _) (fun _ => Iff.rfl)
      (Eventually.of_forall fun u => (unitary_mem a _ u).mpr) (fun _ _ => rfl)
      (by simp) x hp hx hr

end Langlands.Endoscopy.Generic

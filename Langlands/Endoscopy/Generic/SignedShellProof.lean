import Langlands.Endoscopy.Generic.SignedShell
import Langlands.Endoscopy.Generic.TwistedShellProof
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Generic.InvolutionExponentialProof
import Langlands.Endoscopy.Generic.ExponentialBoundsProof
import Langlands.Endoscopy.Generic.NilpotentFiberProof
import Langlands.Endoscopy.Generic.RadicalUnimodularProof
import Langlands.Analysis.UltrametricMatrixPower

/-! # Applying shell descent in signed matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace ECR
open scoped _root_.Topology NNReal _root_.Matrix.Norms.Elementwise
universe h w
namespace SignedShell

private theorem split {F A T : Type} [Field F] [CharZero F] [AddCommGroup A] [Module F A]
    [AddCommGroup T] [Module F T] (S : Module.End F A) (hS : Function.Involutive S)
    (i : T →ₗ[F] A) (hi : Function.Injective i) (hr : ∀ v, v ∈ Set.range i ↔ S v = -v) :
    let M := LinearMap.ker (S - LinearMap.id)
    ∃ J : (M × T) ≃ₗ[F] A, (∀ z, J z = z.1.val + i z.2) ∧
      ∀ z, S (J z) = -J (-z.1,z.2) := by
  intro M
  have hm (x : M) : S x.val = x.val := sub_eq_zero.mp x.property
  have ht (y : T) : S (i y) = -i y := (hr _).mp ⟨y,rfl⟩
  let l := M.subtype.coprod i
  have hinj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change x.val + i y = 0 at h
    have hh := congrArg S h
    rw [map_add,hm,ht,map_zero] at hh
    have h2 : (2 : F) • i y = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp (add_left_cancel (hh.trans h.symm))
    have hy := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hy,add_zero] at h
    exact Prod.ext (Subtype.ext h) (hi (hy.trans (map_zero i).symm))
  have hsurj : Function.Surjective l := by
    intro a
    let m := (2 : F)⁻¹ • (a + S a)
    let t := (2 : F)⁻¹ • (a - S a)
    have hM : m ∈ M := by
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
      simp only [m,map_smul,map_add,hS a,add_comm (S a) a]
    have hT : t ∈ Set.range i := by
      rw [hr]
      simp only [t,map_smul,map_sub,hS a,← smul_neg,neg_sub]
    obtain ⟨y,hy⟩ := hT
    refine ⟨(⟨m,hM⟩,y),?_⟩
    change m + i y = a
    rw [hy]
    unfold m t
    rw [← smul_add, add_add_sub_cancel, ← two_smul F, inv_smul_smul₀ two_ne_zero]
  refine ⟨LinearEquiv.ofBijective l ⟨hinj,hsurj⟩, fun _ => rfl, ?_⟩
  intro z
  change S (z.1.val + i z.2) = -(-z.1.val + i z.2)
  rw [map_add,hm,ht,neg_add,neg_neg]

private theorem preserves {F T : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [TopologicalSpace T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [DistribMulAction H T] [SMulCommClass H F T]
    [ContinuousConstSMul H T] (β : LinearMap.BilinForm F T) (hn : β.Nondegenerate)
    (d : AdditiveHaarMeasure T) (g : H) (h : ∀ x y, β (g • x) (g • y) = β x y) :
    MeasurePreserving (Homeomorph.smul g) d.measure d.measure := by
  let e := DistribMulAction.toLinearEquiv F T g
  have hd : (LinearEquiv.det e) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one]
    exact RadicalUnimodular.det_sq_one β hn e.toLinearMap h
  have hs : distribHaarChar F (LinearEquiv.det e) = 1 := by
    have hh := congrArg (distribHaarChar F) hd
    rw [map_pow, map_one, sq, ← one_mul (1 : ℝ≥0)] at hh
    apply NNReal.eq
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    exact_mod_cast hh
  refine ⟨(Homeomorph.smul g).continuous.measurable, ?_⟩
  change d.measure.map e = d.measure
  rw [map_linearEquiv_addHaar,hs,inv_one,one_smul]

private theorem trace_conj {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (g : GeneralLinear n E) (x y : Matrix (Fin n) (Fin n) E) :
    signedTraceForm F E n (g.val * x * (g⁻¹).val) (g.val * y * (g⁻¹).val) =
      signedTraceForm F E n x y := by
  apply congrArg (Algebra.trace F E)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (g.val * x), Units.inv_mul, mul_one,
    Matrix.trace_mul_comm _ (g⁻¹).val, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

@[instance_reducible] private def conjugation {F E Y : Type} [Field F] [Field E] [Algebra F E]
    [AddCommGroup Y] [Module F Y] {n : ℕ} (J : Y ≃ₗ[F] Matrix (Fin n) (Fin n) E) :
    DistribMulAction (GeneralLinear n E) Y where
  smul g y := J.symm (g.val * J y * (g⁻¹).val)
  one_smul y := by
    change J.symm (1 * J y * ((1 : (Matrix (Fin n) (Fin n) E)ˣ)⁻¹).val) = y
    simp
  mul_smul g j y := by
    change J.symm (_ * J y * _) = J.symm (g.val * J (J.symm _) * _)
    rw [J.apply_symm_apply,mul_inv_rev,Units.val_mul,Units.val_mul]
    simp only [mul_assoc]
  smul_zero g := by
    change J.symm (g.val * J 0 * (g⁻¹).val) = 0
    simp
  smul_add g x y := by
    change J.symm (g.val * J (x+y) * (g⁻¹).val) = J.symm (g.val * J x * (g⁻¹).val) +
      J.symm (g.val * J y * (g⁻¹).val)
    simp [mul_add,add_mul]

private theorem invariants {F E : Type} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {H : Type h} [Group H] {T : Type} [AddCommGroup T] [Module F T] [TopologicalSpace T]
    [MulAction H T] {n : ℕ} (ι : H →* GeneralLinear n E) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E)
    (hi : Continuous i) (ha : ∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) :
    ∃ (b : ℕ) (χ : T → Fin b → F), Continuous χ ∧ (∀ (g : H) v, χ (g • v) = χ v) ∧
      χ ⁻¹' {χ 0} = {v : T | IsNilpotent (i v)} := by
  let G : Subgroup (Matrix (Fin n) (Fin n) E)ˣ := ⊤
  let V : Submodule F (Matrix (Fin n) (Fin n) E) := ⊤
  let _ : MulAction G V :=
    { smul := fun g v => ⟨g.val.val * v.val * (g.val⁻¹).val,Submodule.mem_top⟩
      one_smul := fun v => Subtype.ext (by
        change (1 : Matrix (Fin n) (Fin n) E) * v.val * 1 = v.val
        rw [one_mul,mul_one])
      mul_smul := fun g h v => Subtype.ext (by
        change g.val.val * h.val.val * v.val * ((g.val * h.val)⁻¹).val =
          g.val.val * (h.val.val * v.val * (h.val⁻¹).val) * (g.val⁻¹).val
        rw [mul_inv_rev,Units.val_mul]
        simp only [mul_assoc]) }
  obtain ⟨b,c,hc,hg,he⟩ := nilpotentFiber F G V (fun _ _ => rfl)
  let j : T → V := fun v => ⟨i v,Submodule.mem_top⟩
  refine ⟨b,c ∘ j,hc.comp (hi.subtype_mk _),?_,?_⟩
  · intro g v
    have eq : j (g • v) = (⟨ι g,Subgroup.mem_top _⟩ : G) • j v := Subtype.ext (ha g v)
    rw [Function.comp_apply,eq,hg]
    rfl
  have hj : j 0 = 0 := Subtype.ext (map_zero i)
  ext v
  change c (j v) = c (j 0) ↔ IsNilpotent (i v)
  rw [hj]
  exact Set.ext_iff.mp he (j v)

private theorem exp_ball {F A : Type} [NontriviallyNormedField F] [CharZero F]
    [IsUltrametricDist F] [NormedRing A] [NormedAlgebra F A] :
    Metric.eball 0 (expSeries F A).radius ∈ 𝓝 (0 : A) :=
  Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self (x := (0 : A)) (exponentialPositiveRadius F A))

private theorem fixed_exp {F A : Type} [NontriviallyNormedField F] [CharZero F]
    [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    (S : A →L[F] A) (h1 : S 1 = 1) (hm : ∀ a b, S (a * b) = S b * S a)
    (x : A) (hx : S x = x) (hb : x ∈ Metric.eball 0 (expSeries F A).radius) :
    S (exp x) = exp x := by
  have hp (n : ℕ) : S (x ^ n) = x ^ n := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ,hm,ih,hx,← pow_succ, pow_succ']
  have hsum := (expSeries_hasSum_exp_of_mem_ball' x hb).map S S.continuous
  simp only [Function.comp_def,map_smul,hp] at hsum
  exact hsum.unique (expSeries_hasSum_exp_of_mem_ball' x hb)

private theorem pullback {F V A : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup A] [Module F A] (J : V ≃ₗ[F] A) {B : LinearMap.BilinForm F A}
    (hs : B.IsSymm) (hn : B.Nondegenerate) :
    let C := B.comp J.toLinearMap J.toLinearMap
    C.IsSymm ∧ C.Nondegenerate := by
  intro C
  have hc : C.IsSymm := ⟨fun v w => hs.eq (J v) (J w)⟩
  have hl : C.SeparatingLeft := by
    intro v h
    apply J.injective
    rw [map_zero]
    apply hn.1
    intro x
    obtain ⟨w,rfl⟩ := J.surjective x
    exact h w
  exact ⟨hc, hl, fun v h => hl v fun w => (hc.eq v w).trans (h w)⟩

end SignedShell

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open SignedShell in
set_option maxHeartbeats 3200000 in
theorem signedShell : SignedShellStatement.{h,w} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ _ _ _ _ _ σ hσ n ψ i p L G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ N ι he hfix hi hr ha hp ho hc contract μ _ _ ν _ _ dT V δ f β hs hn P u hV hV1
    hconj hf hf1 hfe hβ hpush hfib hd hu O _ Γ hcone hreg hlow W _ _ π hπ A hirr
  let R := Matrix (Fin n) (Fin n) E
  let ringR : NormedRing R :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup R),
      (inferInstance : Ring R) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F R :=
    { (inferInstance : Algebra F R) with norm_smul_le := fun c B => (norm_smul c B).le }
  have : @CompleteSpace R ringR.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → E))
  let _ : FiniteDimensional F R := FiniteDimensional.trans F E R
  let ρ : G →* R := Units.coeHom R
  have hρ : Topology.IsOpenEmbedding ρ := Units.isOpenEmbedding_val
  let S := signedAdjoint σ n
  let M := LinearMap.ker (S - LinearMap.id)
  let _ : ProperSpace M := FiniteDimensional.proper F M
  have htM : IsModuleTopology F M := isModuleTopologyOfFiniteDimensional
  have htMT : IsModuleTopology F (M × T) := isModuleTopologyOfFiniteDimensional
  have : LocallyCompactSpace (M × T) := locallyCompactSpace_of_finiteDimensional F (M × T)
  let mMT : MeasurableSpace (M × T) := borel (M × T)
  let bMT : BorelSpace (M × T) := ⟨rfl⟩
  let d : AdditiveHaarMeasure (M × T) := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  obtain ⟨h1,hm,hS,-,htw,hBs,hBn,-,hortho,-⟩ := signedTrace σ hσ n
  obtain ⟨J₀,hJ,href⟩ := SignedShell.split S hS i hi.injective hr
  let J : (M × T) ≃L[F] R := J₀.toContinuousLinearEquiv
  have hJi (y : T) : J (0,y) = i y := by
    change J₀ (0,y) = i y
    rw [hJ]
    simp
  obtain ⟨e,he0,-,hex,heq,-⟩ := involutionExponential θ ι ρ J S.toContinuousLinearMap
    hρ he hfix h1 hm htw href
  have hadd := (exponentialBounds J.toContinuousLinearMap ρ e J.toHomeomorph.isEmbedding
    hρ.injective he0 (fun x hx => (hex x hx).1)).1
  have haxis : ∀ᶠ y in 𝓝 (0 : T), ι (f y) = e (0,y) := by
    have h : Tendsto (fun y : T => ((0 : M),y)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [f.open_source.mem_nhds hf, h (e.open_source.mem_nhds he0)] with y hy hy'
    apply hρ.injective
    exact (hfe y hy).trans ((congrArg exp (hJi y).symm).trans (hex (0,y) hy').1.symm)
  have hmove : ∀ᶠ x in 𝓝 (0 : M), (θ (e (x,0)))⁻¹ = e (x,0) := by
    have h : Tendsto (fun x : M => (x,(0 : T))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hj : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.tendsto 0
    have hb : Metric.eball 0 (expSeries F R).radius ∈ 𝓝 (0 : R) :=
      exp_ball
    filter_upwards [h (e.open_source.mem_nhds he0),h (hj hb)] with x hx hx'
    apply hρ.injective
    change ((glTwist σ n hσ (e (x,0)))⁻¹).val = ρ (e (x,0))
    rw [← htw]
    change S (ρ (e (x,0))) = ρ (e (x,0))
    rw [(hex _ hx).1]
    refine fixed_exp S.toContinuousLinearMap h1 hm _ ?_ hx'
    change S (J₀ (x,0)) = J₀ (x,0)
    rw [hJ]
    simpa using (show S x.val = x.val from sub_eq_zero.mp x.property)
  let acG : DistribMulAction G (M × T) := conjugation J₀
  have act (g : G) (x : M × T) : J (g • x) = g.val * J x * (g⁻¹).val :=
    J.apply_symm_apply _
  have smG : SMulCommClass G F (M × T) := ⟨fun g c x => J.injective (by
    simp only [act,map_smul,mul_smul_comm,smul_mul_assoc])⟩
  have cG : ContinuousConstSMul G (M × T) := ⟨fun g => by
    apply J.toHomeomorph.isEmbedding.continuous_iff.mpr
    change Continuous (fun x => J (g • x))
    simp only [act]
    exact (continuous_const.mul J.continuous).mul continuous_const⟩
  let _ : DistribMulAction H T := { (inferInstance : MulAction H T) with
    smul_zero := fun g => hi.injective (by simp [ha])
    smul_add := fun g x y => hi.injective (by simp [ha,mul_add,add_mul]) }
  have : SMulCommClass H F T := ⟨fun g c x => hi.injective (by
    simp only [ha,map_smul,mul_smul_comm,smul_mul_assoc])⟩
  have hfeq (g : H) (x : T) (hx : x ∈ f.source) (hg : g • x ∈ f.source) :
      f (g • x) = g * f x * g⁻¹ := by
    apply he.injective
    apply Units.ext
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,hfe _ hx,hfe _ hg,ha]
    let C : R ≃ₐ[F] R := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct (ι g))
    have hh := map_exp_sub_one C (i x)
    rw [map_sub,map_one,sub_left_inj] at hh
    exact hh.symm
  have hβg (g : H) (x y : T) : β (g • x) (g • y) = β x y := by
    rw [hβ,hβ,ha,ha]
    exact trace_conj _ _ _
  obtain ⟨b,χ,hχ,hχg,hχN⟩ := invariants (MonoidHom.id G) J₀.toLinearMap J.continuous act
  have heN : {y : T | χ (0,y) = χ 0} = N := by
    ext y
    have h := Set.ext_iff.mp hχN (0,y)
    change χ (0,y) = χ 0 ↔ IsNilpotent (J (0,y)) at h
    rwa [hJi] at h
  let B := (signedTraceForm F E n).comp J₀.toLinearMap J₀.toLinearMap
  obtain ⟨hBs',hBn'⟩ := pullback J₀ hBs hBn
  have hB (z : M × T) (y : T) : B z (0,y) = β z.2 y := by
    change signedTraceForm F E n (J₀ z) (J (0,y)) = _
    rw [hJi,hJ,map_add,LinearMap.add_apply,hβ,hortho _ _ (sub_eq_zero.mp z.1.property)
      ((hr _).mp ⟨y,rfl⟩),zero_add]
  have hBg (g : G) (z w : M × T) : B (g • z) (g • w) = B z w := by
    change signedTraceForm F E n (J (g • z)) (J (g • w)) = _
    rw [act,act]
    exact trace_conj _ _ _
  have hθ := continuous_glTwist σ n hσ σ.toLinearEquiv.toContinuousLinearEquiv.continuous
  refine @twistedShell F _ _ _ _ _ ψ M T _ _ _ _ htM _ _ _ _ _ _ _ mMT bMT β hs hn B hBs' hBn' dT d
    G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ θ ι V δ P u W _ _ π hπ A
    acG smG cG (Fin b → F) _ _ χ e f R _ _ _ i (ρ.comp ι) p L O _ Γ
    hB hχ hχg hBg hadd hf hf1 haxis hmove (fun j z hz hj => heq j z hz _ hj (act j z))
    hfeq hβg (fun g => preserves β hn dT g (hβg g)) hθ he.continuous he.injective
    (fun j => (hfix _).mpr ⟨j,rfl⟩) hV hV1 hconj hpush hfib hd hu hirr hi
    (hρ.continuous.comp he.continuous) hfe (fun g y => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv]
      exact ha g y) hp ho hc ?_ ?_ hreg hlow
  · rwa [heN]
  · rwa [heN]

end Langlands.Endoscopy.Generic

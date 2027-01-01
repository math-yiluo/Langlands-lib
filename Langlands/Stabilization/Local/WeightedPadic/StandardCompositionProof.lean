import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws
import Langlands.Stabilization.Local.WeightedPadic.ChamberDistance
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningGallery
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningFraction

/-! # Distance-additive composition on fixed levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted GMFamily TwistPolynomial
open Plancherel Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviPresentations
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.ActualCommonLeviTensor
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u v r

namespace StandardChart

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem regular_dense {d : ComplexTwist Λ → ℂ} (hd : FiniteExpansion d)
    (hn : ∃ z, d z ≠ 0) : Dense {z | d z ≠ 0} ∧ IsOpen {z | d z ≠ 0} := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨z,hz⟩ := hn
  have hne : p ≠ 0 := by
    intro h
    apply hz
    simp [hp,h,laurent]
  simp_rw [hp]
  exact ⟨dense hne,isOpen_ne_fun (continuous_laurent p) continuous_const⟩

omit [Module ℝ E] in
private theorem continuous_value (A : IntertwinerFraction Λ H K) {z : ComplexTwist Λ}
    (hz : laurent A.den (twistValues z) ≠ 0) :
    ContinuousAt (fun w => A.value (twistValues w)) z :=
  ((continuous_laurent A.den).continuousAt.inv₀ hz).smul (continuous_laurent A.num).continuousAt

omit [Module ℝ E] in
private theorem cancel_auxiliary
    {U V Y : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    (i : H →ₗ[ℂ] U) (j : K →ₗ[ℂ] V) (k : W →ₗ[ℂ] Y) (hk : Function.Injective k)
    (A : IntertwinerFraction Λ H K) (B : IntertwinerFraction Λ K W) (D : IntertwinerFraction Λ H W)
    (p : ComplexTwist Λ → U →ₗ[ℂ] V) (q : ComplexTwist Λ → V →ₗ[ℂ] Y)
    (r : ComplexTwist Λ → U →ₗ[ℂ] Y) (d e f : ComplexTwist Λ → ℂ)
    (hd : Dense {z | d z ≠ 0} ∧ IsOpen {z | d z ≠ 0})
    (he : Dense {z | e z ≠ 0} ∧ IsOpen {z | e z ≠ 0})
    (hf : Dense {z | f z ≠ 0} ∧ IsOpen {z | f z ≠ 0})
    (a b c g : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0)
    (hp : ∀ z, laurent A.den (twistValues z) ≠ 0 → ∀ v, p z (i v) = d z • a • j (A.value (twistValues z) v))
    (hq : ∀ z, laurent B.den (twistValues z) ≠ 0 → ∀ v, q z (j v) = e z • b • k (B.value (twistValues z) v))
    (hr : ∀ z, laurent D.den (twistValues z) ≠ 0 → ∀ v, r z (i v) = f z • c • k (D.value (twistValues z) v))
    (h : ∀ z v, f z • q z (p z v) = d z • e z • g • r z v) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z, laurent A.den (twistValues z) ≠ 0 → laurent B.den (twistValues z) ≠ 0 →
      laurent D.den (twistValues z) ≠ 0 →
      (B.value (twistValues z)).comp (A.value (twistValues z)) = s • D.value (twistValues z) := by
  let s := (g*c)/(a*b)
  refine ⟨s, div_ne_zero (mul_ne_zero hg hc) (mul_ne_zero ha hb), fun z hA hB hD => ?_⟩
  have ht := (hd.1.inter_of_isOpen_right he.1 he.2).inter_of_isOpen_right hf.1 hf.2 z
  rw [mem_closure_iff_frequently] at ht
  by_contra hne
  apply ht
  have hl := (continuous_value B hB).clm_comp (continuous_value A hA)
  have hR := (continuousAt_const (y := s)).smul (continuous_value D hD)
  filter_upwards [(open_den A).mem_nhds hA,(open_den B).mem_nhds hB,(open_den D).mem_nhds hD,
    (hl.sub hR).eventually_ne (sub_ne_zero.mpr hne)] with w hwA hwB hwD hneq hw
  apply hneq
  apply sub_eq_zero.mpr
  apply ContinuousLinearMap.ext
  intro v
  have hh := h w (i v)
  rw [hp w hwA,map_smul,map_smul,hq w hwB,hr w hwD] at hh
  obtain ⟨⟨hd',he'⟩,hf'⟩ := hw
  apply hk
  change k (B.value (twistValues w) (A.value (twistValues w) v)) = k (s • D.value (twistValues w) v)
  rw [map_smul]
  simp only [smul_smul] at hh
  have hmul : f w * (d w * (a * (e w * b))) * s = d w * (e w * (g * (f w * c))) := by
    unfold s
    field_simp
  apply smul_right_injective _ (mul_ne_zero hf' (mul_ne_zero hd' (mul_ne_zero ha (mul_ne_zero he' hb))))
  dsimp only
  rw [← mul_smul,hmul]
  exact hh

end StandardChart

open StandardChart

set_option backward.isDefEq.respectTransparency.types false in
/-- Standard operators compose up to one nonzero constant along a distance-additive
triple of rational twisted chambers. -/
theorem standardComposition : StandardCompositionStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ _ N hN S P Q T h
    H K W _ _ _ _ _ _ _ _ _ i j k A B' D hA hB hD
  obtain ⟨hi,hj,m,J,hJ,hSJ,hAJ⟩ := hA
  obtain ⟨_,hk,n,O,hO,hSO,hBO⟩ := hB
  obtain ⟨_,_,l,Z,hZ,hSZ,hDZ⟩ := hD
  have common (U V : ↥(parabolics R a)) : CommonLevi (C.chart U) (C.chart V) :=
    ⟨(C.inclusions U).trans (C.inclusions V).symm, (C.origins U).trans (C.origins V).symm,
      (C.A.sameCompact U).trans (C.A.sameCompact V).symm⟩
  obtain ⟨S₀,t,ht⟩ := (splitComponentStatement F M.G M.D.reductive).1
  obtain ⟨dP,hP⟩ := C.chamberPresentation ht P
  obtain ⟨dQ,hQ⟩ := C.chamberPresentation ht Q
  obtain ⟨dT,hT⟩ := C.chamberPresentation ht T
  have hd := RationalChambers.chamberDistance ht hP hQ hT h
  let incl := t ≫ L.L.levi ≫ L.L.incl
  let χ := CommGroupScheme.groupHom dP ≫ incl
  let ψ := CommGroupScheme.groupHom dQ ≫ incl
  let θ := CommGroupScheme.groupHom dT ≫ incl
  let LP := C.chart P
  let LQ := C.chart Q
  let LT := C.chart T
  have s : Realizes χ χ LP.L.incl LP.L.levi LP.L.radical := hP
  have u : Realizes ψ ψ LQ.L.incl LQ.L.levi LQ.L.radical := hQ
  have v : Realizes θ θ LT.L.incl LT.L.levi LT.L.radical := hT
  have hψ := common_centralizer (common P Q) s u
  have hθ := common_centralizer (common P T) s v
  have u' : Realizes χ ψ LQ.L.incl LQ.L.levi LQ.L.radical := ⟨u.parabolic,u.levi.trans hψ,u.radical⟩
  have v' : Realizes χ θ LT.L.incl LT.L.levi LT.L.radical := ⟨v.parabolic,v.levi.trans hθ,v.radical⟩
  obtain ⟨K₀,hK,hbase⟩ := enlarge C.baseChart
  have hle (U : ↥(parabolics R a)) : (C.chart U).L.chart.K ≤ K₀.toSubgroup :=
    (common U C.A.base).2.2.le.trans hbase
  have flat (U : ↥(parabolics R a)) : FlatLevel (C.chart U) N :=
    flat_of_le (C.chart U) hK (hle U) (hN.trans hbase)
  have hPK := iwasawa s (hle P)
  have hQK := iwasawa u (hle Q)
  have hTK := iwasawa v (hle T)
  let E₀ := leviEquiv s
  have eP := leviEquiv_val s
  have eQ : ∀ x, (E₀ x).val = LQ.L.chart.i x := fun x => (eP x).trans (common_inclusion (common P Q) x)
  have eT : ∀ x, (E₀ x).val = LT.L.chart.i x := fun x => (eP x).trans (common_inclusion (common P T) x)
  obtain ⟨φ,hφ,Ω₁,z₁,hz₁,h₁⟩ := edgeStart.{v,u} LP LQ e s u' rfl hψ K₀ hK hPK hQK E₀ eP (common P Q)
  obtain ⟨φ₂,hφ₂,h₂'⟩ := edgeStart.{v,u} LQ LT e u' v' hψ hθ K₀ hK hQK hTK E₀ eQ (common Q T)
  obtain ⟨φ₃,hφ₃,h₃'⟩ := edgeStart.{v,u} LP LT e s v' rfl hθ K₀ hK hPK hTK E₀ eP (common P T)
  rw [HeightLift.unique e E₀ hφ₂ hφ] at h₂'
  rw [HeightLift.unique e E₀ hφ₃ hφ] at h₃'
  obtain ⟨Ω₂,z₂,hz₂,h₂⟩ := h₂'
  obtain ⟨Ω₃,z₃,hz₃,h₃⟩ := h₃'
  let V := inducing τ E₀
  obtain ⟨had,hfin,hunit⟩ := inducing_good τ E₀
  obtain ⟨p,hp⟩ := h₁ V had hfin hunit
  obtain ⟨q,hq⟩ := h₂ V had hfin hunit
  obtain ⟨r',hr⟩ := h₃ V had hfin hunit
  have xp : φ z₁ ∈ p.region := hp.symm ▸ hz₁
  have xq : φ z₂ ∈ q.region := hq.symm ▸ hz₂
  have xr : φ z₃ ∈ r'.region := hr.symm ▸ hz₃
  let x : GalleryVertex χ := ⟨χ,rfl⟩
  let y : GalleryVertex χ := ⟨ψ,hψ⟩
  let w : GalleryVertex χ := ⟨θ,hθ⟩
  obtain ⟨S₁,a₁,ha₁⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ X.D.reductive)).1
  obtain ⟨g,hg,hcomp⟩ := gallery_numerators X.D.reductive ha₁ K₀ hK V x y w hPK hQK hTK
    p q r' hd had hfin hunit
    (fun Y hY hf hu => by obtain ⟨b,hb⟩ := h₁ Y hY hf hu; exact ⟨b,hb.trans hp.symm⟩)
    (fun Y hY hf hu => by obtain ⟨b,hb⟩ := h₂ Y hY hf hu; exact ⟨b,hb.trans hq.symm⟩)
    (fun Y hY hf hu => by obtain ⟨b,hb⟩ := h₃ Y hY hf hu; exact ⟨b,hb.trans hr.symm⟩)
  obtain ⟨cp,hcp,hp'⟩ := edge_fraction LP LQ e τ s u' rfl hψ E₀ eP eQ φ hφ.2 K₀ hK hPK hQK
    (hle P) (hle Q) p m (flat P) (flat Q) i j hi hj hφ.1 ⟨_,xp⟩ J hJ
  obtain ⟨cq,hcq,hq'⟩ := edge_fraction LQ LT e τ u' v' hψ hθ E₀ eQ eT φ hφ.2 K₀ hK hQK hTK
    (hle Q) (hle T) q n (flat Q) (flat T) j k hj hk hφ.1 ⟨_,xq⟩ O hO
  obtain ⟨cr,hcr,hr'⟩ := edge_fraction LP LT e τ s v' rfl hθ E₀ eP eT φ hφ.2 K₀ hK hPK hTK
    (hle P) (hle T) r' l (flat P) (flat T) i k hi hk hφ.1 ⟨_,xr⟩ Z hZ
  have hmon := parameter_monomial e E₀ φ hφ.2
  have hpD := regular_dense (regular_pullback φ hmon p.presentation.denominator)
    ⟨z₁,p.presentation.denominator_nonzero ⟨_,xp⟩⟩
  have hqD := regular_dense (regular_pullback φ hmon q.presentation.denominator)
    ⟨z₂,q.presentation.denominator_nonzero ⟨_,xq⟩⟩
  have hrD := regular_dense (regular_pullback φ hmon r'.presentation.denominator)
    ⟨z₃,r'.presentation.denominator_nonzero ⟨_,xr⟩⟩
  obtain ⟨c,hc,hval⟩ := cancel_auxiliary
    (pack LP e τ s rfl E₀ eP φ hφ.2 K₀ hK hPK (hle P) (flat P) i hi)
    (pack LQ e τ u' hψ E₀ eQ φ hφ.2 K₀ hK hQK (hle Q) (flat Q) j hj)
    (pack LT e τ v' hθ E₀ eT φ hφ.2 K₀ hK hTK (hle T) (flat T) k hk)
    (pack_injective LT e τ v' hθ E₀ eT φ hφ.2 K₀ hK hTK (hle T) (flat T) k hk)
    J O Z (fun z => p.presentation.numerator (φ z)) (fun z => q.presentation.numerator (φ z))
    (fun z => r'.presentation.numerator (φ z)) _ _ _ hpD hqD hrD
    cp cq cr g hcp hcq hcr hg hp' hq' hr' (fun z => hcomp (φ z))
  refine ⟨c,hc,fun b hb => ?_⟩
  rw [hAJ b hb,hBO b hb,hDZ b hb]
  exact hval (unitary b) (hSJ hb).1 (hSO hb).1 (hSZ hb).1

end Langlands.Stabilization.Local.WeightedPadic

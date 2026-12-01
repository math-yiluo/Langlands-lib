import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetExpansion
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetLevel

/-! # Sphericity, finiteness and translates of compact data

Vectors spherical outside a finite set stay spherical under integral finite translations and
compact archimedean translations; right invariance under an open finite level together with
finiteness of the archimedean compact translates gives finiteness of all compact translates;
compact data of finite compact data are smooth in the compact variable and finite under right
compact translation. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

universe u

open scoped Classical Matrix.Norms.Operator ContDiff Manifold Topology

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Spherical

variable [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)

omit [CompactSpace (AdeleQuotient F)] in
theorem localInclusion_conj (n : ℕ) (g : FiniteAdelicGL F n) (v : FinitePlace F)
    (k : FiniteLocalGL F n v) :
    g⁻¹ * localInclusion F n v k * g =
      localInclusion F n v ((localProjection F n v g)⁻¹ * k * localProjection F n v g) := by
  apply ext_localProjection
  intro w
  by_cases hw : w = v
  · subst hw
    simp only [map_mul, map_inv, localProjection_localInclusion]
  · simp only [map_mul, map_inv, localProjection_localInclusion_of_ne F n v w hw, mul_one,
      inv_mul_cancel, inv_one]

set_option maxHeartbeats 8000000 in
/-- Integral finite translates of vectors spherical outside `S` are spherical outside `S`. -/
theorem isSphericalOutside_finiteRepresentation {S : Finset (FinitePlace F)} {x : T.Space}
    (hx : RankinSelbergGlobal.IsSphericalOutside F T S x) {g : FiniteAdelicGL F (r + 1)}
    (hg : g ∈ standardIntegral F (r + 1)) :
    RankinSelbergGlobal.IsSphericalOutside F T S (T.realization.finiteRepresentation g x) := by
  intro v hv k hk
  have hgv := (mem_standardIntegral_iff_local F (r + 1) g).mp hg v
  have he : localInclusion F (r + 1) v k * g =
      g * localInclusion F (r + 1) v ((localProjection F (r + 1) v g)⁻¹ * k *
        localProjection F (r + 1) v g) := by
    rw [← localInclusion_conj, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hk' : (localProjection F (r + 1) v g)⁻¹ * k * localProjection F (r + 1) v g ∈
      localIntegral F (r + 1) v :=
    (localIntegral F (r + 1) v).mul_mem ((localIntegral F (r + 1) v).mul_mem
      ((localIntegral F (r + 1) v).inv_mem hgv) hk) hgv
  have h1 := LinearMap.congr_fun (map_mul T.realization.finiteRepresentation
    (localInclusion F (r + 1) v k) g) x
  have h2 := LinearMap.congr_fun (map_mul T.realization.finiteRepresentation g
    (localInclusion F (r + 1) v ((localProjection F (r + 1) v g)⁻¹ * k *
      localProjection F (r + 1) v g))) x
  have h3 := hx v hv _ hk'
  rw [Module.End.mul_apply] at h1 h2
  rw [h3, ← he] at h2
  exact h1.symm.trans h2

/-- Compact archimedean translates of vectors spherical outside `S` are spherical outside `S`. -/
theorem isSphericalOutside_compactRepresentation {S : Finset (FinitePlace F)} {x : T.Space}
    (hx : RankinSelbergGlobal.IsSphericalOutside F T S x) (k : standardInfiniteCompact F (r + 1)) :
    RankinSelbergGlobal.IsSphericalOutside F T S (T.realization.compactRepresentation k x) := by
  intro v hv l hl
  rw [OperatorRealization.finiteRepresentation_compactRepresentation, hx v hv l hl]

/-- The vectors of a compact expansion of a vector spherical outside `S` are spherical outside
`S`. -/
theorem CompactExpansion.isSphericalOutside_vec {S : Finset (FinitePlace F)} {x : T.Space}
    (E : CompactExpansion T.realization x) (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (i : Fin E.size) : RankinSelbergGlobal.IsSphericalOutside F T S (E.vec i) := by
  have hle : FiniteVectors.orbitSpan T.realization.compactRepresentation x ≤
      sphericalSubmodule T S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact isSphericalOutside_compactRepresentation T hx k
  exact hle (E.mem i)

end Spherical

section CompactFinite

/-- A function on `GL_n(𝔸)`, right invariant under an open level `J` of `GL_n(𝔸_f)`, whose right
translates by `K_∞` span a finite-dimensional space, has right translates by the whole standard
compact subgroup spanning a finite-dimensional space. -/
theorem finiteDimensional_span_compact_of_infinite (n : ℕ) (φ : AdelicGL F n → ℂ)
    (J : OpenSubgroup (FiniteAdelicGL F n))
    (hJ : ∀ j ∈ J, ∀ g, φ (g * AdelicGL.ofFinite F n j) = φ g)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun h : standardInfiniteCompact F n =>
      fun g => φ (g * AdelicGL.ofInfinite F n h.val)))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : PrimitiveAdelicHeight.standardCompact F n => fun g => φ (g * k.val))) := by
  let Kf := (standardIntegral F n).toSubgroup
  haveI : CompactSpace Kf := isCompact_iff_compactSpace.mp (isCompact_standardIntegral F n)
  let H : Subgroup Kf := J.toSubgroup.comap Kf.subtype
  have hH : IsOpen (H : Set Kf) := J.isOpen.preimage continuous_subtype_val
  haveI : Finite (Kf ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  let V := Submodule.span ℂ (Set.range fun h : standardInfiniteCompact F n =>
      fun g => φ (g * AdelicGL.ofInfinite F n h.val))
  let tr : Kf ⧸ H → (AdelicGL F n → ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ) := fun c =>
    LinearMap.funLeft ℂ ℂ (fun g => g * AdelicGL.ofFinite F n (Quotient.out c).val)
  let W := ⨆ c : Kf ⧸ H, V.map (tr c)
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  have hk := (PrimitiveAdelicHeight.mem_standardCompact_iff F n k.val).mp k.property
  let kf : Kf := ⟨AdelicGL.finite F n k.val, hk.2⟩
  let c : Kf ⧸ H := QuotientGroup.mk kf
  have hc : (Quotient.out c)⁻¹ * kf ∈ H := by
    have := QuotientGroup.mk_out_eq_mul H kf
    obtain ⟨h, hh⟩ := this
    have e : (Quotient.out c)⁻¹ * kf = (h : Kf)⁻¹ := by
      rw [show (Quotient.out c : Kf) = kf * h from hh, mul_inv_rev, inv_mul_cancel_right]
    rw [e]
    exact H.inv_mem h.property
  refine Submodule.mem_iSup_of_mem c (Submodule.mem_map.mpr
    ⟨fun g => φ (g * AdelicGL.ofInfinite F n (AdelicGL.infinite F n k.val)),
      Submodule.subset_span ⟨⟨_, hk.1⟩, rfl⟩, ?_⟩)
  funext g
  change φ (g * AdelicGL.ofFinite F n (Quotient.out c).val *
      AdelicGL.ofInfinite F n (AdelicGL.infinite F n k.val)) = φ (g * k.val)
  have hsplit : k.val = AdelicGL.ofInfinite F n (AdelicGL.infinite F n k.val) *
      AdelicGL.ofFinite F n (Quotient.out c).val *
        AdelicGL.ofFinite F n ((Quotient.out c)⁻¹ * kf).val := by
    rw [mul_assoc, ← map_mul]
    change k.val = AdelicGL.ofInfinite F n (AdelicGL.infinite F n k.val) *
      AdelicGL.ofFinite F n ((Quotient.out c).val * ((Quotient.out c).val⁻¹ * kf.val))
    rw [mul_inv_cancel_left, AdelicGL.ofInfinite_eq_pair, AdelicGL.ofFinite_eq_pair,
      AdelicGL.pair_mul, mul_one, one_mul]
    exact (AdelicGL.pair_projections F n k.val).symm
  have hc' : ((Quotient.out c)⁻¹ * kf).val ∈ J := hc
  have hg : g * k.val = g * AdelicGL.ofInfinite F n (AdelicGL.infinite F n k.val) *
      AdelicGL.ofFinite F n (Quotient.out c).val *
        AdelicGL.ofFinite F n ((Quotient.out c)⁻¹ * kf).val := by
    conv_lhs => rw [hsplit]
    simp only [mul_assoc]
  rw [hg, hJ _ hc', mul_assoc g, mul_assoc g,
    (AdelicGL.ofFinite_commute_ofInfinite F n _ _).eq]

end CompactFinite

section Datum

/-- Left translation on the actual archimedean group preserves smoothness. -/
theorem smoothFunctions_mul_left {n : ℕ} (a : ArchimedeanGL.SmoothFunctions F n)
    (g : InfiniteAdelicGL F n) :
    (fun x => a.val (g * x)) ∈ ArchimedeanGL.smoothFunctions F n := by
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL F n => a.val (g * (archimedeanGLCoordinates F n).symm x))
  have hg : ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ArchimedeanMatrix F n) ∞
      (fun x : ArchimedeanGL F n => archimedeanGLCoordinates F n g * x) :=
    contMDiff_const.mul contMDiff_id
  simpa only [Function.comp_def, map_mul, ContinuousMulEquiv.symm_apply_apply] using
    a.property.comp hg

variable {r t : ℕ}

/-- A compact average of a finite compact datum has a smooth extension from `K_∞`. Integration
against the fixed weight is a linear combination of point evaluations on the finite orbit
space, so the extension is a finite linear combination of left translates of the datum. -/
theorem IsFiniteCompactDatum.exists_smooth_compactAverage
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} (ha : IsFiniteCompactDatum a)
    {b : compactLevi F r t → ℂ} (hb : Continuous b) :
    ∃ φ : ArchimedeanGL.SmoothFunctions F (r + t + 2),
      ∀ k : standardInfiniteCompact F (r + t + 2),
        φ.val k.val = (letI : MeasurableSpace (compactLevi F r t) := borel _
          ∫ κ, a (compactLeviEmbedding κ * k.val) * b κ ∂(compactLeviHaar F r t)) := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  obtain ⟨V, hfin, haV, hsmooth, hright⟩ := ha
  letI := hfin
  let I (v : V) (κ : compactLevi F r t) := v.val (compactLeviEmbedding κ) * b κ
  have hint (v : V) : Integrable (I v) (compactLeviHaar F r t) :=
    integrable_compactLeviHaar (((ArchimedeanGL.continuous F _ ⟨v.val, hsmooth _ v.property⟩).comp
      continuous_compactLeviEmbedding).mul hb)
  let L : Module.Dual ℂ V :=
    { toFun := fun v => ∫ κ, I v κ ∂(compactLeviHaar F r t)
      map_add' := fun v w => by
        have h : I (v + w) = I v + I w := funext fun κ => add_mul _ _ _
        change (∫ κ, I (v + w) κ ∂(compactLeviHaar F r t)) = _
        rw [h]
        exact integral_add (hint v) (hint w)
      map_smul' := fun c v => by
        change (∫ κ, (c * v.val (compactLeviEmbedding κ)) * b κ ∂(compactLeviHaar F r t)) = _
        simp_rw [mul_assoc, integral_const_mul]
        rfl }
  obtain ⟨s, c, hc⟩ := exists_dual_eq_sum_eval V LinearMap.id (fun _ _ h => h) L
  let φ : InfiniteAdelicGL F (r + t + 2) → ℂ :=
    ∑ g ∈ s, c g • (fun x => a (g * x))
  have hφ : φ ∈ ArchimedeanGL.smoothFunctions F (r + t + 2) :=
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (smoothFunctions_mul_left ⟨a, hsmooth a haV⟩ g)
  refine ⟨⟨φ, hφ⟩, fun k => ?_⟩
  have h := hc ⟨fun g => a (g * k.val), hright a haV k⟩
  change (∫ κ, a (compactLeviEmbedding κ * k.val) * b κ ∂(compactLeviHaar F r t)) =
    ∑ g ∈ s, c g * a (g * k.val) at h
  simpa only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm

end Datum

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

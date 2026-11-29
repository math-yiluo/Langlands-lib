import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicNestedNormalizedPairing
import Langlands.Global.AdelicWeakConstantTermComponentExtraction
import Langlands.Automorphic.GroupSchemeSliceAdelicGrowthReduction
import Langlands.Global.AdelicMaximalCompactFactors
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Square integrability on every compact translate of a norm-one Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable

private theorem memLp_of_integrable_family {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    [mu.IsOpenPosMeasure] (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W]
    (v : X → Y → ℂ) (hcont : ∀ y, Continuous fun x => v x y) (hW : ∀ x, v x ∈ W)
    (hm : ∀ x, AEStronglyMeasurable (v x) nu)
    (hV : Integrable (fun z : X × Y => ‖v z.1 z.2‖ ^ 2) (mu.prod nu)) :
    ∀ x, MemLp (v x) 2 nu := by
  let L : Submodule ℂ (Y → ℂ) :=
    { carrier := {f | MemLp f 2 nu}
      zero_mem' := MemLp.zero
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.const_smul c }
  let S := W ⊓ L
  let : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le (S₂ := W) inf_le_left
  have hgood (x : X) (hx : Integrable (fun y => ‖v x y‖ ^ 2) nu) : v x ∈ S := by
    refine ⟨hW x, (integrable_norm_rpow_iff (p := 2) (hm x) (by norm_num) (by norm_num)).mp ?_⟩
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hx
  have hd : Dense {x | v x ∈ S} := mu.dense_of_ae (hV.prod_right_ae.mono hgood)
  have hc : IsClosed {x | v x ∈ S} := S.closed_of_finiteDimensional.preimage (continuous_pi hcont)
  have hAll : {x | v x ∈ S} = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  intro x
  have hx : x ∈ {x | v x ∈ S} := by rw [hAll]; exact mem_univ x
  exact hx.2

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "Q" => NormOneRationalQuotient F M
local notation "nu" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hKc
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

set_option maxHeartbeats 1200000 in
omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Finite archimedean compact type and an open finite right level give a
finite-dimensional span of translates by the whole maximal compact. -/
theorem finiteDimensional_span_compactTranslates (hKmax : IsMaximalCompactSubgroup F G K)
    {f : A → ℂ} (hS : IsAdelicSmoothFunction F G f)
    (hfin : IsInfiniteSubgroupFiniteFunction F G Kinf f) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun g => f (g * k.val))) := by
  classical
  obtain ⟨L, hLo, hL⟩ := hS.2.2
  obtain ⟨B, hB⟩ := exists_finset_mem_leftCoset ⟨L, hLo⟩ (hKmax.1.image (finite F G).continuous)
  let V : Submodule ℂ (A → ℂ) := Submodule.span ℂ
    (Set.range fun a : Kinf => fun g => f (g * ofInfinite F G a.val))
  let : FiniteDimensional ℂ V := hfin
  let T (b : B) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun g : A => g * ofFinite F G b.val)
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ b : B, V.map (T b))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  obtain ⟨b, hb, hm⟩ := hB (finite F G k.val) ⟨k.val, k.property, rfl⟩
  let a : Kinf := ⟨infinite F G k.val, ((hKmax.mem_iff k.val).mp k.property).1⟩
  let u := b⁻¹ * finite F G k.val
  have he : ofFinite F G b * ofInfinite F G a.val * ofFinite F G u = k.val := by
    rw [(factors_commute F G a.val b).eq.symm, mul_assoc, ← map_mul]
    change ofInfinite F G (infinite F G k.val) * ofFinite F G (b * (b⁻¹ * finite F G k.val)) = _
    rw [mul_inv_cancel_left, ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul,
      pair_projections]
  apply (le_iSup (fun b : B => V.map (T b)) ⟨b, hb⟩)
  refine ⟨fun g => f (g * ofInfinite F G a.val), Submodule.subset_span ⟨a, rfl⟩, ?_⟩
  funext g
  change f (g * ofFinite F G b * ofInfinite F G a.val) = f (g * k.val)
  rw [← he, ← mul_assoc, ← mul_assoc]
  exact (hL _ hm _).symm

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "inc" => map F M G (fam.l J ≫ fam.p J)
local notation "rep[" q "]" => (((q).out : normOneSubgroup F M).val)
local notation "vAt[" f "," k "," q "]" => (f ((inc) rep[q] * (k : K).val))

/-- Weighted square integrability on the compact times the norm-one Levi quotient gives
square integrability on each individual compact slice of an automorphic function. -/
def NormOneLeviSliceIntegrabilityStatement : Prop :=
  IsMaximalCompactSubgroup F G K →
  ∀ (f : A → ℂ), fam.IsAutomorphicOn hsmooth Kinf rho J f →
  ∀ (w : Q → ℂ), AEStronglyMeasurable w nu →
    Integrable (fun z : K × Q => ‖w z.2 * vAt[f,z.1,z.2]‖ ^ 2) ((dk).prod nu) →
    ∀ k : K, MemLp (fun q : Q => w q * vAt[f,k,q]) 2 nu

set_option maxHeartbeats 2200000 in
theorem normOneLeviSliceIntegrability : fam.NormOneLeviSliceIntegrabilityStatement J hKc rho hsmooth := by
  intro hKmax f hf w hw h k
  let : IsFiniteMeasure nu :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M
      (fam.isCompatible J).levi.isConnectedReductive
  let V := Submodule.span ℂ (Set.range fun a : K => fun g : A => f (g * a.val))
  let : FiniteDimensional ℂ V := finiteDimensional_span_compactTranslates hKmax hf.2.1 hf.2.2.1
  let T : (A → ℂ) →ₗ[ℂ] (Q → ℂ) :=
    (LinearMap.mulLeft ℂ w).comp (LinearMap.funLeft ℂ ℂ (fun q : Q => (inc) rep[q]))
  let v (k : K) (q : Q) := w q * vAt[f,k,q]
  have hW (k : K) : v k ∈ V.map T :=
    ⟨fun g => f (g * k.val), Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  have hc (q : Q) : Continuous fun k => v k q :=
    continuous_const.mul (hf.2.1.1.comp (continuous_const.mul continuous_subtype_val))
  have hR (a : K) : Continuous (fun q : Q => vAt[f,a,q]) := by
    let s (m : normOneSubgroup F M) := f ((inc) m.val * a.val)
    let H := rationalNormOneSubgroup F M
    have hS : Continuous s := hf.2.1.1.comp (((inc).continuous.comp continuous_subtype_val).mul_const a.val)
    apply (LeftCosetSpace.continuous_iff H).mpr
    change Continuous (fun m : normOneSubgroup F M => s (LeftCosetSpace.mk H m).out)
    suffices he : ∀ (r : H) m, s (r.val * m) = s m by
      simpa only [LeftCosetSpace.out_mk_of_invariant H s (fun r hr => he ⟨r, hr⟩)] using hS
    intro r m
    have hr := r.property
    have hr' : r.val.val ∈ AdelicGroupPoints.rationalSubgroup F M := by
      obtain ⟨q, hq⟩ := hr
      exact ⟨q, congrArg Subtype.val hq⟩
    change f ((inc) (r.val.val * m.val) * a.val) = f ((inc) m.val * a.val)
    rw [map_comp_apply_of_hom, map_comp_apply_of_hom]
    exact form_rational_mul hf.1 hr' m.val a.val
  exact memLp_of_integrable_family dk nu (V.map T) v hc hW
    (fun a => hw.mul (hR a).aestronglyMeasurable) h k

set_option maxHeartbeats 1400000 in
/-- For a square-integrable inducing form, all its normalized translated slices are square
integrable on the norm-one Levi quotient. -/
theorem memLp_normalizedRelativeLeviSlice_of_squareIntegrableInducedForm
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    {f : A → ℂ} (hf : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) f)
    (x : fam.relativeSimpleRoots J → ℝ) (k : K) :
    MemLp (fun q : Q => fam.normalizedRelativeLeviSlice x k f rep[q]) 2 nu := by
  have hAut : fam.IsAutomorphicOn hsmooth Kinf rho J f := by simpa only [IsAutomorphicOn] using hf.1
  have hInt := (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hKc rho hsmooth hcalc
    hf.1 hf.2.1).mp hf
  have hNorm : Integrable (fun z : K × Q => ‖(fun _ : Q => (1 : ℂ)) z.2 * vAt[f,z.1,z.2]‖ ^ 2)
      ((dk).prod nu) := by
    change Integrable (fun z : K × Q =>
      ‖f (map F (fam.P J) G (fam.p J) (map F M (fam.P J) (fam.l J) rep[z.2]) * z.1.val)‖ ^ 2)
      ((dk).prod nu) at hInt
    simpa only [one_mul, map_comp_apply_of_hom] using hInt
  have h := fam.normOneLeviSliceIntegrability J hKc rho hsmooth hKmax f hAut (fun _ => 1)
    aestronglyMeasurable_const hNorm k
  simp only [one_mul] at h
  convert h using 1
  funext q
  let b := fam.relativeParabolicSplitPoint J ((fam.relativeSplitCoordinatesEquiv J).symm x)
  have hb : b ∈ fam.positiveSplitComponent J := fam.relativeParabolicSplitPoint_mem J _
  have hm := (q.out : normOneSubgroup F M).property
  have hInv (y : A) : f (fam.relativeSplitAdelicPoint J x * y) = fam.halfModulus J b * f y := by
    rw [← fam.map_relativeParabolicSplitPoint]
    exact fam.splitComponentEquivariant_apply J hf.2.1 hb y
  have hδ := parameterPower_ne_zero (halfModulusParameter F (fam.P J)) b
  unfold normalizedRelativeLeviSlice
  rw [mul_assoc, hInv]
  change (fam.halfModulus J (b * map F M (fam.P J) (fam.l J) rep[q]))⁻¹ *
    (fam.halfModulus J b * vAt[f,k,q]) = _
  unfold halfModulus
  rw [InducedInnerProductIntegrable.parameterPower_mul, parameterPower_map_of_mem_normOne _ _ hm,
    mul_one, inv_mul_cancel_left₀ hδ]

end Langlands.Global.StandardParabolicFamily

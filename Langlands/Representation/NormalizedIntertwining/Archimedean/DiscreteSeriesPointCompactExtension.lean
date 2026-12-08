import Langlands.Representation.Archimedean.UnitaryCompactAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCovariant
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPrincipalSeries

/-!
# Extension from compact Levi slices

Continuous right-finite compact slices with the compact Levi covariance extend to
the normalized induced module. The extension uses the smooth compact factor,
and polynomial extension of scalar compact coefficients over `ℝ` and `ℂ`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

/-- The compact Levi inside the ambient compact group. -/
def compactLeviInclusion (B : BlockShape N) : leviCompact F B →* unitaryCompact F N where
  toFun q := ⟨B.leviEmbedding F q.val, leviEmbedding_mem_unitaryCompact_of_mem q.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' q r := Subtype.ext (map_mul _ q.val r.val)

/-- The compact slice conditions for the blocks `π`. -/
def CompactCovariantSlices (π : Blocks F B) (φ : CompactChart F B) : Prop :=
  (∀ k, φ k ∈ leviProduct π) ∧
    ∀ (q : leviCompact F B) (k : unitaryCompact F N) (m : B.Levi F),
      φ (compactLeviInclusion B q * k) m = φ k (m * q.val)

private def translateSpan {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (φ : K → W) : Submodule ℂ (K → W) :=
  Submodule.span ℂ (Set.range fun k : K => fun x => φ (x * k))

private def SmoothCompactScalarExtensionFor (F : Type) [RCLike F] : Prop :=
  ∀ (n : ℕ) (f : unitaryCompact F n → ℂ), Continuous f →
    FiniteDimensional ℂ (translateSpan f) →
    ∃ h : GeneralLinear n F → ℂ, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h ∧
      ∀ k : unitaryCompact F n, h k.val = f k

private theorem finiteDimensional_translateSpan_comp {K L : Type*} [Group K] [Group L]
    (e : L →* K) {f : K → ℂ} (hf : FiniteDimensional ℂ (translateSpan f)) :
    FiniteDimensional ℂ (translateSpan (f ∘ e)) := by
  let C := LinearMap.funLeft ℂ ℂ e
  apply Submodule.finiteDimensional_of_le (S₂ := (translateSpan f).map C)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨fun x => f (x * e k), Submodule.subset_span ⟨e k, rfl⟩, ?_⟩
  funext x
  change f (e x * e k) = f (e (x * k))
  rw [map_mul]

private theorem smoothCompactScalarExtension_real : SmoothCompactScalarExtensionFor ℝ := by
  intro n f hcont hfin
  let e := matrixUnitaryToCompact ℝ n
  obtain ⟨P, hP⟩ := OrthogonalFinitePolynomial.exists_mvPolynomial_of_finiteDimensional_span
    (hcont.comp (continuous_matrixUnitaryToCompact ℝ n))
    (finiteDimensional_translateSpan_comp e hfin)
  let p (x : Matrix (Fin n) (Fin n) ℝ) :=
    MvPolynomial.eval (fun ij => ((x ij.1 ij.2 : ℝ) : ℂ)) P
  have hp : ContDiff ℝ ∞ p := contDiff_iff_contDiffAt.mpr fun _ =>
    PrincipalSeriesExtension.contDiffAt_mvPolynomial_eval P fun ij =>
      (Complex.ofRealCLM.contDiff.comp (contDiff_matrixEntry ij.1 ij.2)).contDiffAt
  refine ⟨fun g => p g.val, contMDiff_of_contDiffOn hp.contDiffOn (fun _ => rfl), fun k => ?_⟩
  let u : Matrix.unitaryGroup (Fin n) ℝ := ⟨k.val.val, k.property⟩
  have hu : e u = k := Subtype.ext (Units.ext rfl)
  have h := (hP u).symm
  change p k.val.val = f (e u) at h
  rwa [hu] at h

private theorem smoothCompactScalarExtension_complex : SmoothCompactScalarExtensionFor ℂ := by
  intro n f hcont hfin
  let e := matrixUnitaryToCompact ℂ n
  obtain ⟨P, hP⟩ := UnitaryFinitePolynomial.exists_mvPolynomial_of_finiteDimensional_span
    (hcont.comp (continuous_matrixUnitaryToCompact ℂ n))
    (finiteDimensional_translateSpan_comp e hfin)
  let coord (v : (Fin n × Fin n) ⊕ (Fin n × Fin n)) (x : Matrix (Fin n) (Fin n) ℂ) :=
    v.elim (fun ij => x ij.1 ij.2) (fun ij => star (x ij.1 ij.2))
  let p (x : Matrix (Fin n) (Fin n) ℂ) := MvPolynomial.eval (fun v => coord v x) P
  have hp : ContDiff ℝ ∞ p := contDiff_iff_contDiffAt.mpr fun _ =>
    ComplexPrincipalSeriesExtension.contDiffAt_mvPolynomial_eval P fun v => by
      rcases v with ij | ij
      · exact (contDiff_matrixEntry ij.1 ij.2).contDiffAt
      · exact (contDiff_star_field.comp (contDiff_matrixEntry ij.1 ij.2)).contDiffAt
  refine ⟨fun g => p g.val, contMDiff_of_contDiffOn hp.contDiffOn (fun _ => rfl), fun k => ?_⟩
  let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨k.val.val, k.property⟩
  have hu : e u = k := Subtype.ext (Units.ext rfl)
  have h := (hP u).symm
  change p k.val.val = f (e u) at h
  rwa [hu] at h

private def compactPartInK (κ : CompactFactor F N) (g : GeneralLinear N F) : unitaryCompact F N :=
  ⟨κ.part g, κ.part_mem g⟩

private def extendSlices (κ : CompactFactor F N) (B : BlockShape N) (s : Fin B.length → ℂ) :
    CompactChart F B →ₗ[ℂ] (GeneralLinear N F → ℂ) where
  toFun φ g := inducingCharacter B s (κ.leviPart B g) *
    φ (compactPartInK κ g) (κ.leviPart B g)
  map_add' φ ψ := by funext g; exact mul_add _ _ _
  map_smul' a φ := by funext g; exact mul_left_comm _ _ _

private theorem extendSlices_mul {κ : CompactFactor F N} {s : Fin B.length → ℂ}
    {φ : CompactChart F B} (hφ : CompactCovariantSlices π φ)
    (p : B.parabolic F) (k : unitaryCompact F N) :
    extendSlices κ B s φ (p.val * k.val) = inducingCharacter B s (B.leviProjection F p) *
      φ k (B.leviProjection F p) := by
  obtain ⟨q, hq, hpart, hlevi⟩ := κ.exists_leviCompact_of_eq_mul B p k.property rfl
  have hk : compactPartInK κ (p.val * k.val) = compactLeviInclusion B ⟨q, hq⟩ * k :=
    Subtype.ext hpart
  change inducingCharacter B s _ * φ (compactPartInK κ _) _ = _
  rw [hk, hlevi, hφ.2, inv_mul_cancel_right, inducingCharacter_mul,
    inducingCharacter_eq_one s (inv_mem hq), mul_one]

private theorem extendSlices_covariant (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    {φ : CompactChart F B} (hφ : CompactCovariantSlices π φ) :
    extendSlices κ B s φ ∈ covariantFunctions π s := by
  constructor
  · intro u hu g
    obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.mp hu
    have hg : (B.parabolic F).subtype u' * g =
        (u' * κ.parabolicPart B g : B.parabolic F).val * (compactPartInK κ g).val := by
      rw [Subgroup.coe_mul, mul_assoc]
      exact congrArg (fun y => u'.val * y) (κ.parabolicPart_mul_part B g).symm
    rw [hg, extendSlices_mul hφ, map_mul, MonoidHom.mem_ker.mp hu', one_mul]
    rfl
  · intro g
    let m₀ := κ.leviPart B g
    let k := compactPartInK κ g
    have hslice : slice B s (extendSlices κ B s φ) g =
        inducingCharacter B s m₀ • fun m => φ k (m * m₀) := by
      funext m
      have hpar : B.leviEmbedding F m * g =
          (B.leviInParabolic F m * κ.parabolicPart B g : B.parabolic F).val * k.val := by
        rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc]
        exact congrArg (B.leviEmbedding F m * ·) (κ.parabolicPart_mul_part B g).symm
      simp only [slice, hpar, extendSlices_mul hφ, map_mul, BlockShape.leviProjection_section,
        inducingCharacter_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
      rfl
    rw [hslice, leviProduct_eq_leviSpan]
    exact Submodule.smul_mem _ _
      (translate_mem_leviSpan (fun i v hv => (π i).translate _ v hv) (hφ.1 k))

private theorem extendSlices_finite (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    {φ : CompactChart F B} (hφ : CompactCovariantSlices π φ)
    (hf : FiniteDimensional ℂ (translateSpan φ)) :
    extendSlices κ B s φ ∈ kFiniteVectors
      (Whittaker.rightTranslation ℂ (GeneralLinear N F)) (unitaryCompact F N) := by
  rw [mem_kFiniteVectors_iff]
  apply Submodule.finiteDimensional_of_le (S₂ := (translateSpan φ).map (extendSlices κ B s))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let ψ : CompactChart F B := fun x => φ (x * k)
  have hψ : CompactCovariantSlices π ψ :=
    ⟨fun x => hφ.1 (x * k), fun q x m => by simpa [ψ, mul_assoc] using hφ.2 q (x * k) m⟩
  refine ⟨ψ, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext g
  change extendSlices κ B s ψ g = extendSlices κ B s φ (g * k.val)
  have hg : g * k.val = (κ.parabolicPart B g).val * (compactPartInK κ g * k).val := by
    change _ = _ * (κ.part g * k.val)
    rw [← mul_assoc, κ.parabolicPart_mul_part]
  rw [hg, extendSlices_mul hφ]
  rfl

private theorem extendSlices_smooth (hExt : SmoothCompactScalarExtensionFor F)
    (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    {φ : CompactChart F B} (hφ : CompactCovariantSlices π φ)
    (hcont : ∀ m : B.Levi F, Continuous fun k => φ k m)
    (hfinite : FiniteDimensional ℂ (translateSpan φ)) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (extendSlices κ B s φ) := by
  let E := Submodule.span ℂ (Set.range φ)
  have hE : E ≤ leviProduct π := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hφ.1 k)
  have : FiniteDimensional ℂ E := by
    apply Submodule.finiteDimensional_of_le (S₂ := (translateSpan φ).map (LinearMap.proj 1))
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨fun a => φ (a * k), Submodule.subset_span ⟨k, rfl⟩, by simp⟩
  obtain ⟨t, e, he, hint⟩ := exists_interpolation E
  have hfin (m : B.Levi F) : FiniteDimensional ℂ (translateSpan (fun k => φ k m)) := by
    apply Submodule.finiteDimensional_of_le
      (S₂ := (translateSpan φ).map ((LinearMap.proj m).compLeft (unitaryCompact F N)))
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨fun a => φ (a * k), Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  choose A hA using fun m => hExt N (fun k => φ k m) (hcont m) (hfin m)
  have hrepr : extendSlices κ B s φ = fun g =>
      ∑ m ∈ t, A m (κ.part g) *
        (inducingCharacter B s (κ.leviPart B g) * e m (κ.leviPart B g)) := by
    funext g
    change inducingCharacter B s _ * φ (compactPartInK κ g) _ = _
    conv_lhs => rw [hint _ (Submodule.subset_span ⟨compactPartInK κ g, rfl⟩)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hAm : A m (κ.part g) = φ (compactPartInK κ g) m :=
      (hA m).2 (compactPartInK κ g)
    rw [hAm]
    ring
  rw [hrepr]
  refine contMDiff_finsetSum fun m _ => contMDiff_mul_fun
    (by simpa only [one_mul] using κ.contMDiff_comp_mul_part (hA m).1 1)
    (contMDiff_mul_fun ?_ ?_)
  · refine κ.contMDiff_comp_leviPart_of_mem B (U := fun i => Submodule.span ℂ
      {detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ))}) ?_ ?_
    · intro i v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact contMDiff_const_mul_fun (contMDiff_detCharacter _ _) a
    · rw [inducingCharacter_eq_prodFun]
      exact prodFun_mem_leviSpan fun _ => Submodule.mem_span_singleton_self _
  · exact κ.contMDiff_comp_leviPart_of_mem B (fun i => (π i).smooth) (hE (he m))

/-- The compact slice chart contains all continuous right-finite compact
covariant slices. -/
def CompactSliceExtensionFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ)
    (φ : CompactChart F B), CompactCovariantSlices π φ →
    (∀ m : B.Levi F, Continuous fun k => φ k m) →
    FiniteDimensional ℂ (translateSpan φ) →
    ∃ f : inducedKFinite π s, compactRestriction f = φ

private theorem compactSliceExtension_of_scalar (hExt : SmoothCompactScalarExtensionFor F)
    (κ : ∀ N, CompactFactor F N) : CompactSliceExtensionFor F := by
  intro N B π s φ hφ hc hf
  let f := extendSlices (κ N) B s φ
  have hmem : f ∈ inducedKFinite π s :=
    smoothCovariantKFiniteInduced F N (κ N) B π s f (extendSlices_smooth hExt _ _ hφ hc hf)
      (extendSlices_covariant _ _ hφ) (extendSlices_finite _ _ hφ hf)
  refine ⟨⟨f, hmem⟩, ?_⟩
  funext k m
  change (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * k.val) = φ k m
  rw [← BlockShape.leviInParabolic_val, show f _ = _ from
    extendSlices_mul (κ := κ N) (s := s) hφ (B.leviInParabolic F m) k,
    BlockShape.leviProjection_section, ← mul_assoc,
    inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

/-- Compact slice extension on the real and complex general linear groups. -/
def CompactSliceExtensionStatement : Prop := CompactSliceExtensionFor ℝ ∧ CompactSliceExtensionFor ℂ

theorem compactSliceExtension : CompactSliceExtensionStatement :=
  ⟨compactSliceExtension_of_scalar smoothCompactScalarExtension_real realCompactFactor,
    compactSliceExtension_of_scalar smoothCompactScalarExtension_complex complexCompactFactor⟩

end Langlands.NormalizedIntertwining.Archimedean

import Langlands.Stabilization.Local.WeightedPadic.FixedCentralProjection
import Langlands.Stabilization.Local.WeightedPadic.CentralApartmentPairingProof
import Langlands.Stabilization.Local.WeightedPadic.CentralContraction
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Integral rays of projected local heights -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace BruhatTits.Cartan Endoscopy Plancherel

universe u
variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Apply a rational functional to the real coefficients in a cocharacter vector,
clearing a common denominator for all character evaluations at once. -/
private theorem clear_evaluations (p : ℝ →ₗ[ℚ] ℚ) (x : V T) :
    ∃ (k : ℕ) (ξ : cocharacterLattice T), 0 < k ∧ ∀ χ : characterLattice T,
      (latticePairing T χ ξ : ℚ) = (k : ℚ) * p (eval T χ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r ν =>
    refine ⟨(p r).den, (p r).num • ν, (p r).pos, fun χ => ?_⟩
    have he (n : ℤ) : p (r * n) = (n : ℚ) * p r := by
      simpa only [zsmul_eq_mul, mul_comm] using map_zsmul p n r
    rw [eval_tmul, map_zsmul, zsmul_eq_mul, he, Int.cast_mul, Int.cast_id,
      ← Rat.mul_den_eq_num]
    ring
  | add x y hx hy =>
    obtain ⟨k, ξ, hk, hξ⟩ := hx
    obtain ⟨l, ζ, hl, hζ⟩ := hy
    refine ⟨k * l, l • ξ + k • ζ, Nat.mul_pos hk hl, fun χ => ?_⟩
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_mul, hξ, hζ, map_add, map_add]
    push_cast
    ring

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {t : T.toGrp ⟶ G} {θ : G ≅ G} {σ : T ≅ T} {d : ℕ}

/-- On the real center it suffices to know integrality up to scale on
characters restricted from the whole group. -/
theorem integral_ray_of_central (hG : IsConnectedReductive G) (ht : IsMaximalSplitTorus t)
    {x : V T} (hx : x ∈ relativeCentralDirections t) {c : ℝ} (hc : c ≠ 0)
    (hint : ∀ χ, ∃ n : ℤ, restrictionEvaluation t x χ = n • c) :
    ∃ (k : ℕ) (ξ : cocharacterLattice T), 0 < k ∧ c ⊗ₜ[ℤ] ξ = (k : ℝ) • x := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one ℚ hc
  obtain ⟨k, ξ, hk, he⟩ := clear_evaluations p x
  have hm (α : characterLattice T) (n : ℤ) (hn : eval T α x = n • c) :
      eval T α (c ⊗ₜ[ℤ] ξ) = eval T α ((k : ℝ) • x) := by
    have h := he α
    rw [hn, map_zsmul, hp, zsmul_eq_mul, mul_one] at h
    have hh : (latticePairing T α ξ : ℝ) = (k : ℝ) * n := by exact_mod_cast h
    rw [eval_tmul, map_smul, hn, hh, zsmul_eq_mul, smul_eq_mul]
    ring
  have hξ : c ⊗ₜ[ℤ] ξ ∈ relativeCentralDirections t := by
    rw [mem_relativeCentralDirections] at hx ⊢
    intro α hα
    rw [hm α 0 (by rw [hx α hα, zero_smul]), map_smul, hx α hα, smul_zero]
  have hinj := (centralApartmentPairing t hG ht).1.injective
  refine ⟨k, ξ, hk, congrArg Subtype.val (hinj (a₁ := ⟨_, hξ⟩)
    (a₂ := ⟨_, (relativeCentralDirections t).smul_mem (k : ℝ) hx⟩) ?_)⟩
  apply AddMonoidHom.ext
  intro χ
  obtain ⟨n, hn⟩ := hint χ
  exact hm (BruhatTits.Cartan.characterRestriction t χ) n hn

/-- A central vector fixed by an inner correction gives a genuinely fixed
central cocharacter whenever it is a nonzero scalar times that cocharacter. -/
theorem central_fixed_of_tmul (hG : IsConnectedReductive G) (ht : IsMaximalSplitTorus t)
    {g : Over.mk (𝟙 _) ⟶ G.X}
    (hg : t ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ t)
    {c : ℝ} (hc : c ≠ 0) {ξ : cocharacterLattice T}
    (hz : c ⊗ₜ[ℤ] ξ ∈ relativeCentralDirections t)
    (hf : cocharacterRealCongr σ (c ⊗ₜ[ℤ] ξ) = c ⊗ₜ[ℤ] ξ) :
    IsCentral (CommGroupScheme.groupHom ξ ≫ t) ∧
      (CommGroupScheme.groupHom ξ ≫ t) ≫ θ.hom = CommGroupScheme.groupHom ξ ≫ t := by
  have := hG.smooth
  have := hG.connectedSpace
  have hcent : IsCentral (CommGroupScheme.groupHom ξ ≫ t) := by
    apply rootAnnihilatorCentrality F G T ht.isSplitSubtorus.1 t ξ
    intro α hα
    have h := (mem_relativeCentralDirections t _).mp hz α hα
    rw [eval_tmul] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hc
  have hfix : ξ ≫ σ.hom = ξ := by
    rw [cocharacterRealCongr_tmul] at hf
    apply ht.isSplitSubtorus.1.isPerfPair_latticePairing.bijective_right.injective
    apply LinearMap.ext
    intro χ
    have h := congrArg (eval T χ) hf
    rw [eval_tmul, eval_tmul] at h
    change latticePairing T χ (ξ ≫ σ.hom) = latticePairing T χ ξ
    exact_mod_cast mul_left_cancel₀ hc h
  refine ⟨hcent, ?_⟩
  apply (cancel_mono (G.innerIso g).hom).mp
  rw [hcent.comp_innerIso_hom, Category.assoc, Category.assoc, hg]
  change CommGroupScheme.groupHom (ξ ≫ σ.hom) ≫ t = _
  rw [hfix]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The local height of a rational point in the fixed central apartment. -/
def FixedCentralProjection.height (P : FixedCentralProjection t θ σ d)
    (m : rationalPoints G) : V T :=
  P.project (localHeight G m).toAdd

/-- Clearing the orbit-average denominator gives an integral cocharacter on the
ray through the projected local height, in units of the log residue cardinality. -/
theorem FixedCentralProjection.integral_ray (P : FixedCentralProjection t θ σ d)
    (hG : IsConnectedReductive G) (ht : IsMaximalSplitTorus t) (hd : 0 < d)
    (m : rationalPoints G) :
    ∃ (k : ℕ) (ξ : cocharacterLattice T), 0 < k ∧
      Real.log (LocalField.residueCardinality F : ℝ) ⊗ₜ[ℤ] ξ = (k : ℝ) • P.height m := by
  let l := (localHeight G m).toAdd
  let c := Real.log (LocalField.residueCardinality F : ℝ)
  have hc : 0 < c := Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  have hx := (relativeCentralDirections t).smul_mem (d : ℝ) (P.central l)
  have hint (χ : rationalCharacters G) :
      ∃ n : ℤ, restrictionEvaluation t ((d : ℝ) • P.project l) χ = n • c := by
    rw [map_smul, AddMonoidHom.smul_apply, smul_eq_mul, P.average]
    let ψ := characterOrbitSum θ d χ
    refine ⟨-(rationalCharacterValuation G m).toAdd ψ, ?_⟩
    change (∑ j ∈ Finset.range d, l ((characterRestrict θ.hom)^[j] χ)) = _
    rw [← map_sum]
    change (localHeight G m).toAdd ψ = _
    rw [localHeight_apply, rationalNormLogarithm_eq_intValuation, zsmul_eq_mul, Int.cast_neg]
    rw [neg_mul, neg_mul, mul_comm]
  obtain ⟨k, ξ, hk, hξ⟩ := integral_ray_of_central hG ht hx hc.ne' hint
  exact ⟨k * d, ξ, Nat.mul_pos hk hd, by rw [hξ, smul_smul, Nat.cast_mul, height]⟩

end Langlands.Stabilization.Local.WeightedPadic

import Langlands.Endoscopy.Weighted.TorusExponential
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.Endoscopy.Weighted.RootExponential
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.MatrixRepresentation.BaseChangedWeightExistence
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.LocalField.RingEquivTransport
import Langlands.Shimura.ProPLevels

/-! # The exponential graph and character tests for local tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped Matrix CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology

universe u
namespace TorusExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section MatrixLimits

variable {F : Type u} [Field F] [TopologicalSpace F]
    {E : Type u} [NormedField E] [Algebra F E]
    {n : ℕ} {J : Type*} {l : Filter J}

/-- Matrix convergence can be tested on vectors after extending scalars. -/
private theorem matrix_limit {M : J → Matrix (Fin n) (Fin n) F} {B : Matrix (Fin n) (Fin n) F}
    (h : IsInducing (algebraMap F E)) :
    Tendsto M l (𝓝 B) ↔ ∀ v : Fin n → E,
      Tendsto (fun i => (M i).map (algebraMap F E) *ᵥ v) l (𝓝 (B.map (algebraMap F E) *ᵥ v)) := by
  constructor
  · intro ht v
    have hc : Continuous (fun A : Matrix (Fin n) (Fin n) F => A.map (algebraMap F E) *ᵥ v) :=
      Continuous.matrix_mulVec (continuous_pi fun i => continuous_pi fun j =>
        h.continuous.comp ((continuous_apply j).comp (continuous_apply i))) continuous_const
    exact (hc.tendsto B).comp ht
  · intro ht
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.tendsto_nhds_iff.mpr ?_
    have hj := ht (Pi.single j 1)
    simp only [Matrix.mulVec_single_one] at hj
    exact tendsto_pi_nhds.mp hj i

private theorem scalar_limit {f : J → E} {a : E} {v : Fin n → E} (hv : v ≠ 0)
    (ht : Tendsto (fun i => f i • v) l (𝓝 (a • v))) : Tendsto f l (𝓝 a) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have h := (tendsto_pi_nhds.mp ht j).div_const (v j)
  simpa only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hj] using h

omit [TopologicalSpace F] in
private theorem pow_action {M : Matrix (Fin n) (Fin n) F} {a : E} {v : Fin n → E}
    (h : M.map (algebraMap F E) *ᵥ v = a • v) (m : ℕ) :
    (M ^ m).map (algebraMap F E) *ᵥ v = a ^ m • v := by
  rw [Matrix.map_pow]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h,
      smul_smul, pow_succ]

end MatrixLimits

section Weights

variable {F : Type u} [Field F] (E : Type u) [NormedField E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]

local notation "TE" => Functor.obj (CommGroupScheme.baseChange (baseMap F E)) T
local notation "Xstar" => characterLattice TE
local notation "rc" => rationalCharacters.equivCharacterLattice TE

private local instance affineBC : IsAffineHom (baseChanged F E T.toGrp).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd T.toGrp.X.hom (baseMap F E)))

variable {n : ℕ} (ρ : MatrixRepresentation T.toGrp (Fin n))
    (χ : rationalCharacters (baseChanged F E T.toGrp)) {v : Fin n → E}
    (hv : v ∈ (ρ.baseChange (baseMap F E)).characterSpace χ)

include hv in
private theorem differential_action (X : Additive (lieKernel T.toGrp F)) :
    (ρ.kernelDifferential F X).map (algebraMap F E) *ᵥ v = torusDifferential E T (rc χ) X • v := by
  let t := (Lie.kernelBaseChangeEquiv F E T.toGrp E).symm
    (lieKernelMap T.toGrp (Algebra.ofId F E) X.toMul)
  have h := (ρ.baseChange (baseMap F E)).tangentMatrix_mulVec_of_mem_characterSpace χ hv t
  rw [MatrixRepresentation.tangentMatrix_baseChange, show Lie.kernelBaseChangeEquiv F E T.toGrp E t =
    lieKernelMap T.toGrp (Algebra.ofId F E) X.toMul from MulEquiv.apply_symm_apply _ _,
    MatrixRepresentation.tangentMatrix_naturality] at h
  exact h

include hv in
private theorem point_action (g : rationalPoints T.toGrp) :
    (ρ.rationalMatrix g : Matrix (Fin n) (Fin n) F).map (algebraMap F E) *ᵥ v =
      torusValue E T (rc χ) g • v := by
  have he := RealCompactForm.rationalMatrix_baseChange_extend (L := E) ρ g
  rw [RealCompactForm.rationalMatrix_eq_coeffMatrix] at he
  have h := MatrixRepresentation.characterSpace_affine hv (CommAlgCat.of E E)
    (rationalCoeffEquiv E _ (rationalExtend F E T.toGrp g))
  rw [he] at h
  exact h

variable [TopologicalSpace F] (he : IsInducing (algebraMap F E))
    (hT : IsSplitTorus (baseChanged F E T.toGrp))

include he hT in
/-- Compare simultaneous scalar actions on all weights with convergence in
all rational representations. Each character occurs over the splitting
field in at least one of those representations. -/
private theorem character_limits {J : Type*} (l : Filter J)
    (M : ∀ n : ℕ, MatrixRepresentation T.toGrp (Fin n) → J → Matrix (Fin n) (Fin n) F)
    (B : ∀ n : ℕ, MatrixRepresentation T.toGrp (Fin n) → Matrix (Fin n) (Fin n) F)
    (f : Xstar → J → E) (b : Xstar → E)
    (ha : ∀ n (r : MatrixRepresentation T.toGrp (Fin n)) ψ,
      ∀ v ∈ (r.baseChange (baseMap F E)).characterSpace ψ,
        (∀ i, (M n r i).map (algebraMap F E) *ᵥ v = f (rc ψ) i • v) ∧
        (B n r).map (algebraMap F E) *ᵥ v = b (rc ψ) • v) :
    (∀ n r, Tendsto (M n r) l (𝓝 (B n r))) ↔ ∀ ψ, Tendsto (f ψ) l (𝓝 (b ψ)) := by
  have hspan (n) (r : MatrixRepresentation T.toGrp (Fin n)) :=
    MatrixRepresentation.iSup_characterSpace_eq_top_of_isSplitTorus hT (r.baseChange (baseMap F E))
  constructor
  · intro ht ψ
    obtain ⟨χ, rfl⟩ := (rc).surjective ψ
    obtain ⟨n, r, hr⟩ := MatrixRepresentation.exists_weight_baseChange_of_characterSpan
      (G := T.toGrp) (K := E) hspan χ
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
    obtain ⟨hm, hb⟩ := ha n r χ x hx
    have h := (matrix_limit he).mp (ht n r) x
    simp only [hm, hb] at h
    exact scalar_limit hx0 h
  · intro ht n r
    refine (matrix_limit he).mpr fun x => ?_
    have hx : x ∈ ⨆ ψ, (r.baseChange (baseMap F E)).characterSpace ψ := by
      rw [hspan]
      trivial
    refine Submodule.iSup_induction _ (motive := fun y =>
      Tendsto (fun i => (M n r i).map (algebraMap F E) *ᵥ y) l
        (𝓝 ((B n r).map (algebraMap F E) *ᵥ y))) hx ?_ ?_ ?_
    · intro ψ y hy
      obtain ⟨hm, hb⟩ := ha n r ψ y hy
      simp only [hm, hb]
      exact (ht _).smul tendsto_const_nhds
    · simp only [Matrix.mulVec_zero]
      exact tendsto_const_nhds
    · intro y z hy hz
      simp only [Matrix.mulVec_add]
      exact hy.add hz

include he hT in
private theorem nilpotent_iff (X : Additive (lieKernel T.toGrp F)) :
    IsTopNilpotent T.toGrp X ↔ ∀ ψ, ‖torusDifferential E T ψ X‖ < 1 := by
  simp_rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  refine character_limits E T he hT atTop (fun _ r m => (r.kernelDifferential F X) ^ m)
    (fun _ _ => 0) (fun ψ m => torusDifferential E T ψ X ^ m) (fun _ => 0) ?_
  intro n r ψ v hv
  exact ⟨pow_action (differential_action E T r ψ hv X), by
    rw [Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, zero_smul]⟩

include he hT in
private theorem exp_iff (X : Additive (lieKernel T.toGrp F)) (g : rationalPoints T.toGrp) :
    IsLieExponential T.toGrp X g ↔ ∀ ψ,
      HasSum (fun m : ℕ => torusDifferential E T ψ X ^ m / (m.factorial : E)) (torusValue E T ψ g) := by
  refine character_limits E T he hT (atTop : Filter (Finset ℕ))
    (fun _ r s => ∑ m ∈ s, (m.factorial : F)⁻¹ • (r.kernelDifferential F X) ^ m)
    (fun _ r => (r.rationalMatrix g).val)
    (fun ψ s => ∑ m ∈ s, torusDifferential E T ψ X ^ m / (m.factorial : E))
    (fun ψ => torusValue E T ψ g) ?_
  intro n r ψ v hv
  refine ⟨fun s => ?_, point_action E T r ψ hv g⟩
  let A := r.kernelDifferential F X
  let q : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) E := (algebraMap F E).mapMatrix
  change q (∑ m ∈ s, (m.factorial : F)⁻¹ • A ^ m) *ᵥ v = _
  rw [map_sum, Matrix.sum_mulVec, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmap : q ((m.factorial : F)⁻¹ • A ^ m) =
      (m.factorial : E)⁻¹ • (A ^ m).map (algebraMap F E) := by
    ext i j
    change algebraMap F E ((m.factorial : F)⁻¹ * (A ^ m) i j) =
      (m.factorial : E)⁻¹ * algebraMap F E ((A ^ m) i j)
    rw [map_mul, map_inv₀, map_natCast]
  rw [hmap, Matrix.smul_mulVec, pow_action (differential_action E T r ψ hv X),
    smul_smul, div_eq_mul_inv, mul_comm]

include he hT in
private theorem powers_iff (p : ℕ) (g : rationalPoints T.toGrp) :
    (∀ n (r : MatrixRepresentation T.toGrp (Fin n)),
      Tendsto (fun m : ℕ => (r.rationalMatrix g).val ^ (p ^ m)) atTop (𝓝 1)) ↔
    ∀ ψ, Tendsto (fun m : ℕ => torusValue E T ψ g ^ (p ^ m)) atTop (𝓝 1) := by
  refine character_limits E T he hT atTop (fun _ r (m : ℕ) => (r.rationalMatrix g).val ^ (p ^ m))
    (fun _ _ => 1) (fun ψ m => torusValue E T ψ g ^ (p ^ m)) (fun _ => 1) ?_
  intro n r ψ v hv
  exact ⟨fun m => pow_action (point_action E T r ψ hv g) (p ^ m), by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, one_smul]⟩

end Weights

section Convergence

variable {E : Type*} [NormedField E] [IsUltrametricDist E]
  {p : ℕ} [hpp : Fact p.Prime]

private theorem factorial_valuation (k : ℕ) :
    (p - 1) * padicValNat p (p ^ k).factorial + 1 = p ^ k := by
  rw [sub_one_mul_padicValNat_factorial]
  have hd : (p.digits (p ^ k)).sum = 1 := by
    rw [← mul_one (p ^ k), Nat.digits_base_pow_mul hpp.out.one_lt zero_lt_one]
    simp [Nat.digits_of_lt p 1 one_ne_zero hpp.out.one_lt]
  rw [hd, Nat.sub_add_cancel (pow_pos hpp.out.pos k)]

/-- Outside the strict disk the terms of index `p ^ k` have norm at least
`‖z‖`, which prevents convergence when `z` is nonzero. -/
private theorem radius_of_hasSum [CharZero E] (hp : ‖(p : E)‖ < 1) {z w : E}
    (hs : HasSum (fun m : ℕ => z ^ m / (m.factorial : E)) w) :
    ‖z‖ ^ (p - 1) < ‖(p : E)‖ := by
  have hp0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hpp.out.ne_zero)
  by_cases hz : z = 0
  · rwa [hz, norm_zero, zero_pow (Nat.sub_ne_zero_of_lt hpp.out.one_lt)]
  have ht := hs.summable.tendsto_atTop_zero.norm.comp (tendsto_pow_atTop_atTop_of_one_lt hpp.out.one_lt)
  rw [norm_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))).exists
  change ‖z ^ (p ^ k) / (((p ^ k).factorial) : E)‖ < ‖z‖ at hk
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (p ^ k).factorial_ne_zero p hpp.out.ne_one
  have hv := factorial_valuation (p := p) k
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [he, padicValNat.mul (pow_ne_zero _ hpp.out.ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm, add_zero] at hv
  rw [norm_div, norm_pow, he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    norm_natCast_eq_one_of_not_dvd hp hm, mul_one, div_lt_iff₀ (pow_pos hp0 _),
    ← hv, pow_succ', pow_mul] at hk
  exact lt_of_not_ge fun h => hk.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le h _) (norm_nonneg _))

end Convergence

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type u} [NormedField E] [Algebra F E]

private theorem embedding (h : Continuous (algebraMap F E)) : IsInducing (algebraMap F E) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let : ContinuousSMul F E := ⟨by
    simp_rw [Algebra.smul_def]
    exact (h.comp continuous_fst).mul continuous_snd⟩
  exact (LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)).isInducing

private theorem norm_p (h : Continuous (algebraMap F E)) : ‖(residueChar F : E)‖ < 1 := by
  have ht := (LocalField.valuation_lt_one_iff_tendsto_pow _).mp (valuation_residueChar_lt_one F)
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (by
    simpa only [Function.comp_def, map_pow, map_natCast, map_zero] using (h.tendsto 0).comp ht)

end Topology

end TorusExponential

open TorusExponential

/-- Character tests, strict radii and the scalar series description of the
exponential graph over any finite splitting field of a local torus. -/
theorem torusExponential : TorusExponentialStatement.{u} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ hc T _ hT hb
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.toGrp.X
  have ht : IsTorus T.toGrp := ⟨E, inferInstance, inferInstance, hT⟩
  let : Smooth T.toGrp.X.hom := ht.smooth
  have hG := ht.isConnectedReductive_of_fieldSplitting
  obtain ⟨hforward, hinverse⟩ := localExponential F T.toGrp hG hb
  have hp := norm_p hc
  have he := embedding hc
  have graph := exp_iff E T he hT
  have radius (g : rationalPoints T.toGrp) (hg : IsTopUnipotent (residueChar F) g) :
      ∀ χ, ‖torusValue E T χ g - 1‖ ^ (residueChar F - 1) < ‖(residueChar F : E)‖ := by
    obtain ⟨X, ⟨_, hx⟩, _⟩ := hinverse g hg
    intro χ
    have hs := (graph X g).mp hx χ
    have hz := radius_of_hasSum hp hs
    rw [hs.unique (hasSum_root_exp hp hz), norm_exp_sub_one_eq hp hz]
    exact hz
  refine ⟨hp, nilpotent_iff E T he hT, ?_, ?_, radius, fun X g _ => graph X g⟩
  · intro g
    constructor
    · intro hg χ
      exact lt_of_not_ge fun h => (radius g hg χ).not_ge (hp.le.trans (one_le_pow₀ h))
    · intro hg
      have hm := (powers_iff E T he hT (residueChar F) g).mpr fun ψ =>
        Langlands.Shimura.PrincipalUnits.tendsto_pow_pow (norm_one (α := E)).le hp (hg ψ)
      let := LocalGalois.localNormedField F
      let := LocalGalois.localNormedField_complete F
      exact LocalExp.topUnipotent_of_matrix (G := T.toGrp) g hm
  · intro X hX χ
    obtain ⟨g, hx, _⟩ := (hforward X hX).1
    exact radius_of_hasSum hp ((graph X g).mp hx χ)

end Langlands.Endoscopy.Weighted

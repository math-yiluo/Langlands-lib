import Langlands.Endoscopy.Weighted.DiagramGeometricExp
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.JordanComponents.ClosedLift

/-! # The exponential graph on geometric points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.Lie GroupScheme.MatrixRepresentation GeneralLinear.DualNumber
  CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

universe u

namespace DiagramExp

section Separation

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A : Type u} [CommRing A] [Algebra k A]

/-- Induction over the coordinate algebra along coefficients of representations. -/
theorem coefficient_induction (P : coordinateAlgebra G → Prop)
    (entry : ∀ (n) (ρ : MatrixRepresentation G (Fin n)) i j, P (ρ.coordinateMatrix i j))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : k) a, P a → P (c • a)) (c : coordinateAlgebra G) : P c := by
  obtain ⟨n, ρ, h⟩ := exists_representation_coefficient_span G c
  refine Submodule.span_induction (p := fun a _ => P a) ?_ zero
    (fun a b _ _ => add a b) (fun c a _ => smul c a) h
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact entry n ρ i j

/-- Matrix coefficients of all representations separate points over any coefficient algebra. -/
theorem point_ext (g h : AffinePoints G A)
    (he : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of k) A) g : Matrix (Fin n) (Fin n) A) =
        ρ.affineMatrix (CommAlgCat.of (CommRingCat.of k) A) h) :
    g = h := by
  apply (pointCoordinates G).injective
  apply AlgHom.ext
  refine coefficient_induction (fun c => pointCoordinates G g c = pointCoordinates G h c)
    ?_ (by simp) ?_ ?_
  · intro n ρ i j
    have h1 := congrArg (fun M => M i j) (coordinateMatrix_map ρ g)
    have h2 := congrArg (fun M => M i j) (coordinateMatrix_map ρ h)
    simp only [Matrix.map_apply] at h1 h2
    rw [h1, h2, he]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c a ha
    rw [map_smul, map_smul, ha]

/-- The identity derivation of a tangent vector on a coefficient is the corresponding entry of
its tangent matrix. -/
theorem derivation_entry (X : lieKernel G A) {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (i j : Fin n) :
    kernelDerivationEquiv G X (ρ.coordinateMatrix i j) = ρ.tangentMatrix A X i j := by
  rw [kernelDerivationEquiv_apply]
  have h := congrArg (fun M => (M i j).snd) (coordinateMatrix_map ρ X.val)
  rw [affineMatrix_lieKernel, matrixUnit_val, Matrix.add_apply,
    TrivSqZeroExt.snd_add, epsilonMatrix_apply, TrivSqZeroExt.snd_inr] at h
  have hz : ((1 : Matrix (Fin n) (Fin n) (DualNumber A)) i j).snd = 0 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simpa only [hz, zero_add, Matrix.map_apply] using h

attribute [local instance] coordinateOriginAlgebra in
/-- Differentials in all representations separate tangent vectors over any coefficient
algebra. -/
theorem tangent_ext (X Y : Additive (lieKernel G A))
    (he : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      ρ.kernelDifferential A X = ρ.kernelDifferential A Y) : X = Y := by
  apply Additive.toMul.injective
  apply (kernelDerivationEquiv G).injective
  apply Derivation.ext
  refine coefficient_induction (fun c => kernelDerivationEquiv G X.toMul c =
    kernelDerivationEquiv G Y.toMul c) ?_ (by simp) ?_ ?_
  · intro n ρ i j
    rw [derivation_entry, derivation_entry, ← kernelDifferential_apply,
      ← kernelDifferential_apply, he]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c a ha
    rw [Derivation.map_smul, Derivation.map_smul, ha]

end Separation

section MatrixPair

variable {L : Type*} [Field L] [TopologicalSpace L] {n : ℕ}

/-- The two limits of the exponential graph for one pair of matrices. -/
def MatrixPair (p : ℕ) (A B : Matrix (Fin n) (Fin n) L) : Prop :=
  HasSum (fun m : ℕ => (m.factorial : L)⁻¹ • A ^ m) B ∧
    Tendsto (fun m : ℕ => ((p : L) ^ m)⁻¹ • (B ^ (p ^ m) - 1)) atTop (𝓝 A)

variable {L' : Type*} [Field L'] [TopologicalSpace L'] {n' : ℕ} {p : ℕ}

/-- Continuous ring maps that are semilinear over a field map preserve matrix pairs. -/
theorem MatrixPair.map {A B : Matrix (Fin n) (Fin n) L} (h : MatrixPair p A B)
    (ψ : L →+* L') (φ : Matrix (Fin n) (Fin n) L →+* Matrix (Fin n') (Fin n') L')
    (hφ : Continuous φ) (hs : ∀ (c : L) M, φ (c • M) = ψ c • φ M) :
    MatrixPair p (φ A) (φ B) := by
  have e1 (m : ℕ) : φ ((m.factorial : L)⁻¹ • A ^ m) = (m.factorial : L')⁻¹ • φ A ^ m := by
    rw [hs, map_pow, map_inv₀, map_natCast]
  have e2 (m : ℕ) : φ (((p : L) ^ m)⁻¹ • (B ^ (p ^ m) - 1)) =
      ((p : L') ^ m)⁻¹ • (φ B ^ (p ^ m) - 1) := by
    rw [hs, map_sub, map_pow, map_one, map_inv₀, map_pow, map_natCast]
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, e1] using h.1.map φ hφ
  · simpa only [Function.comp_def, e2] using (hφ.tendsto A).comp h.2

omit [TopologicalSpace L] [TopologicalSpace L'] in
/-- Entrywise field maps are semilinear on matrices. -/
theorem map_smul_matrix (ψ : L →+* L') (c : L) (M : Matrix (Fin n) (Fin n) L) :
    ψ.mapMatrix (c • M) = ψ c • ψ.mapMatrix M := by
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply]

/-- Entrywise maps of matrix pairs by continuous field maps. -/
theorem MatrixPair.map_entries {A B : Matrix (Fin n) (Fin n) L} (h : MatrixPair p A B)
    (ψ : L →+* L') (hψ : Continuous ψ) : MatrixPair p (A.map ψ) (B.map ψ) :=
  h.map ψ ψ.mapMatrix (continuous_id.matrix_map hψ) (map_smul_matrix ψ)

/-- Matrix pairs descend along inducing field maps. -/
theorem MatrixPair.of_map_entries {A B : Matrix (Fin n) (Fin n) L} (ψ : L →+* L')
    (hψ : IsInducing ψ) (h : MatrixPair p (A.map ψ) (B.map ψ)) : MatrixPair p A B := by
  have hi : IsInducing (ψ.mapMatrix (m := Fin n)) := hψ.matrix_map
  have e1 (m : ℕ) : ψ.mapMatrix ((m.factorial : L)⁻¹ • A ^ m) =
      (m.factorial : L')⁻¹ • A.map ψ ^ m := by
    rw [map_smul_matrix, map_pow, map_inv₀, map_natCast]
    rfl
  have e2 (m : ℕ) : ψ.mapMatrix (((p : L) ^ m)⁻¹ • (B ^ (p ^ m) - 1)) =
      ((p : L') ^ m)⁻¹ • (B.map ψ ^ (p ^ m) - 1) := by
    rw [map_smul_matrix, map_sub, map_pow, map_one, map_inv₀, map_pow, map_natCast]
    rfl
  refine ⟨(hi.hasSum_iff _ B).mp ?_, hi.tendsto_nhds_iff.mpr ?_⟩
  · simpa only [Function.comp_def, e1, RingHom.mapMatrix_apply] using h.1
  · simpa only [Function.comp_def, e2, RingHom.mapMatrix_apply] using h.2

/-- The scaled limit forces the `p ^ m`-th powers to tend to the identity. -/
theorem MatrixPair.tendsto_pow [IsTopologicalRing L] {A B : Matrix (Fin n) (Fin n) L}
    (h : MatrixPair p A B) (ht : Tendsto (fun m : ℕ => (p : L) ^ m) atTop (𝓝 0))
    (hp : (p : L) ≠ 0) :
    Tendsto (fun m : ℕ => B ^ (p ^ m)) atTop (𝓝 1) := by
  have cancel (m : ℕ) : (p : L) ^ m * ((p : L) ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp)
  simpa only [smul_smul, cancel, one_smul, sub_add_cancel, zero_smul, zero_add]
    using (ht.smul h.2).add (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) L)))

/-- Convergence of powers to the identity descends along inducing field maps. -/
theorem tendsto_pow_of_map {B : Matrix (Fin n) (Fin n) L} (ψ : L →+* L') (hψ : IsInducing ψ)
    {q : ℕ → ℕ} (h : Tendsto (fun m => B.map ψ ^ q m) atTop (𝓝 1)) :
    Tendsto (fun m => B ^ q m) atTop (𝓝 1) := by
  have hi : IsInducing (ψ.mapMatrix (m := Fin n)) := hψ.matrix_map
  refine hi.tendsto_nhds_iff.mpr ?_
  simpa only [Function.comp_def, map_pow, map_one, RingHom.mapMatrix_apply] using h

/-- Conjugation by an invertible matrix as a ring endomorphism. -/
def conjHom (P : (Matrix (Fin n) (Fin n) L)ˣ) :
    Matrix (Fin n) (Fin n) L →+* Matrix (Fin n) (Fin n) L where
  toFun M := P.val * M * P⁻¹.val
  map_one' := by simp
  map_mul' M N := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' M N := by simp only [mul_add, add_mul]

/-- Conjugation by an invertible matrix preserves matrix pairs. -/
theorem MatrixPair.conj [IsTopologicalRing L] {A B : Matrix (Fin n) (Fin n) L}
    (h : MatrixPair p A B) (P : (Matrix (Fin n) (Fin n) L)ˣ) :
    MatrixPair p (P.val * A * P⁻¹.val) (P.val * B * P⁻¹.val) :=
  h.map (RingHom.id L) (conjHom P) ((continuous_const.mul continuous_id).mul continuous_const)
    fun c M => by simp [conjHom]

end MatrixPair

section GeometricMatrix

open GaloisPointComparison

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {n : ℕ}
  (ρ : MatrixRepresentation G (Fin n))

/-- The differential of an adjoint image is the conjugated differential. -/
theorem kernelDifferential_adjoint (a : G.affinePoints 𝔸) (X : Additive (lieKernel G Ω)) :
    ρ.kernelDifferential Ω (a • X) =
      (ρ.affineMatrix 𝔸 a).val * ρ.kernelDifferential Ω X * (ρ.affineMatrix 𝔸 a)⁻¹.val :=
  ρ.tangentMatrix_conjugation Ω a X.toMul

omit [IsAffineHom G.X.hom] in
/-- The matrix of a conjugate point is the conjugated matrix. -/
theorem affineMatrix_conj (a g : G.affinePoints 𝔸) :
    (ρ.affineMatrix 𝔸 (a * g * a⁻¹)).val =
      (ρ.affineMatrix 𝔸 a).val * (ρ.affineMatrix 𝔸 g).val * (ρ.affineMatrix 𝔸 a)⁻¹.val := by
  rw [map_mul, map_mul, map_inv]
  rfl

/-- The differential of a Galois conjugate vector is the entrywise conjugate matrix. -/
theorem kernelDifferential_galois (σ : Ω ≃ₐ[F] Ω) (X : Additive (lieKernel G Ω)) :
    ρ.kernelDifferential Ω (σ • X) = (ρ.kernelDifferential Ω X).map σ :=
  ρ.tangentMatrix_naturality σ.toAlgHom X.toMul

omit [IsAffineHom G.X.hom] in
/-- The matrix of a Galois conjugate point is the entrywise conjugate matrix. -/
theorem affineMatrix_galois (σ : Ω ≃ₐ[F] Ω) (g : G.affinePoints 𝔸) :
    (ρ.affineMatrix 𝔸 (σ • g)).val = (ρ.affineMatrix 𝔸 g).val.map σ :=
  congrArg Units.val (ρ.affineMatrix_naturality (CommAlgCat.ofHom σ.toAlgHom) g)

/-- The differential of an extended rational vector is the extended rational matrix. -/
theorem kernelDifferential_extend (X : Additive (lieKernel G F)) :
    ρ.kernelDifferential Ω (GeometricLie.extend Ω G X).val =
      (ρ.kernelDifferential F X).map (algebraMap F Ω) :=
  ρ.tangentMatrix_naturality (Algebra.ofId F Ω) X.toMul

omit [IsAffineHom G.X.hom] in
/-- The matrix of the geometric image of a rational point is the extended rational matrix. -/
theorem affineMatrix_twist (g : rationalPoints G) :
    (ρ.affineMatrix 𝔸 (twistRationalMap F G g)).val =
      (ρ.rationalMatrix g).val.map (algebraMap F Ω) := by
  have h := ρ.affineMatrix_naturality (CommAlgCat.ofHom (Algebra.ofId F Ω))
    (rationalCoeffEquiv F G g)
  rw [JordanComponents.rationalMatrix_eq_affineMatrix, ← rationalCoeffEquiv_eq]
  exact congrArg Units.val h

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- Differentials of restricted representations are differentials of target vectors. -/
theorem kernelDifferential_restrict (i : H ⟶ G) (X : Additive (lieKernel H Ω)) :
    (ρ.restrict i).kernelDifferential Ω X =
      ρ.kernelDifferential Ω (Lie.targetMapLinear i Ω X) :=
  ρ.tangentMatrix_restrict i X.toMul

end GeometricMatrix

section Topology

open LocalGalois LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω

attribute [local instance] sepClosureTopology

/-- The separable closure with the spectral norm topology is a topological ring. -/
theorem sep_isTopologicalRing : IsTopologicalRing Ω := by
  let := sepClosureNormedField F
  infer_instance

/-- The spectral norm topology on the separable closure is Hausdorff. -/
theorem sep_t2Space : T2Space Ω := by
  let := sepClosureNormedField F
  infer_instance

/-- The spectral norm extends the norm of `F`, so the inclusion of `F` is inducing. -/
theorem sep_isInducing_algebraMap : IsInducing (algebraMap F Ω) := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := sepClosureNormedField F
  have h : Isometry (algebraMap F Ω) := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact spectralNorm_extends (a - b)
  exact h.isUniformInducing.isInducing

/-- Galois automorphisms preserve the spectral norm and so are continuous. -/
theorem sep_continuous_galois (σ : Ω ≃ₐ[F] Ω) : Continuous σ := by
  let := localNormedField F
  let := sepClosureNormedField F
  have h : Isometry σ := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (spectralNorm_eq_of_equiv σ (a - b)).symm
  exact h.continuous

/-- A geometric graph pair is a matrix pair in every representation. -/
theorem pair_iff {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G Ω)) (g : G.affinePoints 𝔸) :
    DiagramExpPair G X g ↔ ∀ n (ρ : MatrixRepresentation G (Fin n)),
      MatrixPair (residueChar F) (ρ.kernelDifferential Ω X) (ρ.affineMatrix 𝔸 g).val :=
  Iff.rfl

end Topology

section Rational

open LocalGalois LocalExp

set_option maxHeartbeats 1000000 in
/-- The spectral bound for tangent vectors of a maximal torus under the group bound. -/
theorem torus_tangent_bound {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hb : WaldspurgerGroupBound K G) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) {n : ℕ} (ρ : MatrixRepresentation T.toGrp (Fin n))
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1) :
    letI := localNormedField K
    R ^ (residueChar K - 1) = ‖(residueChar K : K)‖ →
    ∀ X : lieKernel T.toGrp K, ∀ z : AlgebraicClosure K,
      ((ρ.tangentMatrix K X).map (algebraMap K (AlgebraicClosure K))).charpoly.IsRoot z →
      spectralNorm K _ z < 1 → spectralNorm K _ z < R := by
  obtain ⟨L, _, _, hfin, hgal, hsplit⟩ := torusFiniteGaloisSplitting K T.toGrp hj.1
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨e, _, he, _, hnum⟩ := lattice_bound (K := K) (L := L) (T := T) hb j hj.2.1 f hsplit
  let := localNormedField K
  let := Ramification.Wintenberger.localField_isPerfectResidueLocalField K
  intro hrp
  have hp := residue_norm_lt_one K
  have ho := norm_pow_le_of_ord K (p := residueChar K) he
  exact torus_tangent_estimate (K := K) (L := L) (T := T) ρ hp ho hnum hr hr1 hrp f hsplit

set_option maxHeartbeats 1600000 in
/-- For a rational topologically nilpotent vector and its rational exponential, the scaled
powers recover the differential. -/
theorem rational_scaled_limit {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hb : WaldspurgerGroupBound K G)
    (X : Additive (lieKernel G K)) (hX : IsTopNilpotent G X)
    (g : rationalPoints G) (hg : IsLieExponential G X g)
    {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) :
    Tendsto (fun m : ℕ => ((residueChar K : K) ^ m)⁻¹ •
      ((ρ.rationalMatrix g).val ^ (residueChar K ^ m) - 1)) atTop
        (𝓝 (ρ.kernelDifferential K X)) := by
  let : Smooth G.X.hom := hG.smooth
  let := localNormedField K
  let := localNormedField_ultrametric K
  let := localNormedField_complete K
  let := local_nonarchimedean K
  let := spectralNorm.normedField K (AlgebraicClosure K)
  let := spectralNorm.normedAlgebra K (AlgebraicClosure K)
  let : IsUltrametricDist (AlgebraicClosure K) := IsUltrametricDist.of_normedAlgebra K
  obtain ⟨R, hr, hr1, hrp⟩ := exists_radius K
  have hp := residue_norm_lt_one K
  have hfac := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  have hf : ∀ z : AlgebraicClosure K,
      ((ρ.kernelDifferential K X).charpoly.map (algebraMap K _)).IsRoot z → ‖z‖ < R := by
    intro z hz
    have hz1 := norm_root_lt_one (hX n ρ) hz
    rw [← Matrix.charpoly_map] at hz
    obtain ⟨T, j, hj, Y, hY⟩ := tangent_root_on_torus ρ X.toMul hz
    exact torus_tangent_bound (T := T) hb j hj (ρ.restrict j) hr hr1 hrp Y z hY hz1
  obtain ⟨y, hy, hl⟩ := forward_spectral hr hr1.le hfac hp _ hf
  rwa [hy.unique (hg n ρ)] at hl

/-- A convergent exponential series over a nonarchimedean local field of characteristic zero
has topologically nilpotent matrix. -/
theorem tendsto_pow_of_hasSum {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : HasSum (fun m : ℕ => (m.factorial : K)⁻¹ • A ^ m) B) :
    Tendsto (fun m : ℕ => A ^ m) atTop (𝓝 0) := by
  let := localNormedField K
  let := localNormedField_ultrametric K
  have h0 := h.summable.tendsto_atTop_zero
  rw [LocalExp.tendsto_entries] at h0 ⊢
  intro i j
  have hij := h0 i j
  simp only [Matrix.zero_apply] at hij ⊢
  refine squeeze_zero_norm (fun m => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hij)
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have e : (A ^ m) i j = (m.factorial : K) * ((m.factorial : K)⁻¹ • A ^ m) i j := by
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rw [e, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

end Rational

end DiagramExp

open DiagramExp LocalGalois LocalGalois.Separable

set_option maxHeartbeats 1600000 in
/-- The exponential graph on geometric points: it defines an equivariant injection on its
domain, it is functorial, and under the group bound it restricts to the rational exponential
graph and detects topological unipotence. -/
theorem diagramGeometricExp : DiagramGeometricExpStatement.{u} := by
  intro F _ _ _ _ _ G _ _
  let : TopologicalSpace (SeparableClosure F) := sepClosureTopology F
  have := sep_isTopologicalRing (F := F)
  have := sep_t2Space (F := F)
  have uniq : ∀ X g g', DiagramExpPair G X g → DiagramExpPair G X g' → g = g' := by
    intro X g g' h h'
    exact point_ext g g' fun n ρ =>
      ((pair_iff _ _).mp h n ρ).1.unique ((pair_iff _ _).mp h' n ρ).1
  have conjPair : ∀ (a : G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X g,
      DiagramExpPair G X g → DiagramExpPair G (a • X) (a * g * a⁻¹) := by
    intro a X g h
    refine (pair_iff _ _).mpr fun n ρ => ?_
    rw [kernelDifferential_adjoint, affineMatrix_conj]
    exact ((pair_iff _ _).mp h n ρ).conj (ρ.affineMatrix _ a)
  have galPair : ∀ (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) X g,
      DiagramExpPair G X g → DiagramExpPair G (σ • X) (σ • g) := by
    intro σ X g h
    refine (pair_iff _ _).mpr fun n ρ => ?_
    rw [kernelDifferential_galois, affineMatrix_galois]
    exact ((pair_iff _ _).mp h n ρ).map_entries (σ : SeparableClosure F →+* SeparableClosure F)
      (sep_continuous_galois σ)
  classical
  let D : Set (Additive (lieKernel G (SeparableClosure F))) := {X | ∃ g, DiagramExpPair G X g}
  let e : Additive (lieKernel G (SeparableClosure F)) →
      G.affinePoints (CommAlgCat.of F (SeparableClosure F)) := fun X =>
    if h : ∃ g, DiagramExpPair G X g then h.choose else 1
  have he : ∀ X (h : ∃ g, DiagramExpPair G X g), DiagramExpPair G X (e X) := by
    intro X h
    simp only [e, h, ↓reduceDIte]
    exact h.choose_spec
  have graph : ∀ X g, DiagramExpPair G X g ↔ X ∈ D ∧ e X = g := by
    intro X g
    constructor
    · intro h
      exact ⟨⟨g, h⟩, uniq X _ _ (he X ⟨g, h⟩) h⟩
    · rintro ⟨hX, rfl⟩
      exact he X hX
  refine ⟨⟨{
    exp := e
    domain := D
    graph := graph
    injective := by
      intro X hX Y hY hXY
      have h1 := he X hX
      have h2 := he Y hY
      rw [hXY] at h1
      exact tangent_ext X Y fun n ρ =>
        tendsto_nhds_unique ((pair_iff _ _).mp h1 n ρ).2 ((pair_iff _ _).mp h2 n ρ).2
    stable := fun a X ⟨g, h⟩ => ⟨_, conjPair a X g h⟩
    conjugate := fun a X hX => ((graph _ _).mp (conjPair a X (e X) (he X hX))).2
    invariant := fun σ X ⟨g, h⟩ => ⟨_, galPair σ X g h⟩
    galois := fun σ X hX => ((graph _ _).mp (galPair σ X (e X) (he X hX))).2.symm }⟩,
    ?_, ?_⟩
  · intro H _ i X g h
    refine (pair_iff _ _).mpr fun n ρ => ?_
    have h' := (pair_iff _ _).mp h n (ρ.restrict i)
    rw [kernelDifferential_restrict, ρ.affineMatrix_restrict] at h'
    exact h'
  · intro hG hb
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    have hind := sep_isInducing_algebraMap (F := F)
    have key : ∀ X g, DiagramExpPair G (GeometricLie.extend (SeparableClosure F) G X).val
        (twistRationalMap F G g) ↔ IsTopNilpotent G X ∧ IsLieExponential G X g := by
      intro X g
      rw [pair_iff]
      simp only [kernelDifferential_extend]
      constructor
      · intro h
        have h' (n : ℕ) (ρ : MatrixRepresentation G (Fin n)) :
            MatrixPair (residueChar F) (ρ.kernelDifferential F X) (ρ.rationalMatrix g).val := by
          have hρ := h n ρ
          rw [affineMatrix_twist] at hρ
          exact hρ.of_map_entries (algebraMap F (SeparableClosure F)) hind
        exact ⟨fun n ρ => tendsto_pow_of_hasSum (h' n ρ).1, fun n ρ => (h' n ρ).1⟩
      · rintro ⟨hX, hg⟩ n ρ
        rw [affineMatrix_twist]
        exact MatrixPair.map_entries ⟨hg n ρ, rational_scaled_limit hG hb X hX g hg ρ⟩
          (algebraMap F (SeparableClosure F)) hind.continuous
    refine ⟨key, fun E g => ⟨?_, ?_⟩⟩
    · rintro ⟨Y, hY, hYg⟩
      have h := (pair_iff _ _).mp ((E.graph Y _).mpr ⟨hY, hYg⟩)
      let := localNormedField F
      let := localNormedField_complete F
      have hp := LocalExp.residue_norm_lt_one F
      have htF : Tendsto (fun m : ℕ => ((residueChar F : ℕ) : F) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
      have ht : Tendsto (fun m : ℕ => ((residueChar F : ℕ) : SeparableClosure F) ^ m)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_pow, map_natCast, map_zero] using
          (hind.continuous.tendsto 0).comp htF
      have hp0 : ((residueChar F : ℕ) : SeparableClosure F) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fact.out : (residueChar F).Prime).ne_zero
      refine LocalExp.topUnipotent_of_matrix g fun n ρ => ?_
      have hn := (h n ρ).tendsto_pow ht hp0
      rw [affineMatrix_twist] at hn
      exact tendsto_pow_of_map (algebraMap F (SeparableClosure F)) hind hn
    · intro hg
      obtain ⟨X, hX, -⟩ := (localExponential F G hG hb).2 g hg
      have h := (E.graph _ _).mp ((key X g).mpr hX)
      exact ⟨_, h.1, h.2⟩

end Langlands.Endoscopy.Weighted

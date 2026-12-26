import Langlands.Stabilization.Geometric.StableCentralSeparation
import Langlands.Stabilization.Geometric.CentralClassSeparationProof
import Langlands.Stabilization.Geometric.Descent.PolynomialPowers
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedness

/-! # Proof: stable class functions separating central translates of the unipotent set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Polynomial Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

namespace StableCentralSeparation

variable {K : Type u} [Field K]

/-- The structure morphism of the geometric point, as a morphism to the base. -/
abbrev baseArrow (K : Type u) [Field K] :
    barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
  Over.homMk (barSpec K).hom

/-- Two morphisms to the base object `Over.mk (𝟙 S)` agree. -/
theorem base_hom_ext {S : Scheme.{u}} {Z : Over S} (p q : Z ⟶ Over.mk (𝟙 S)) : p = q :=
  Over.mkIdTerminal.hom_ext p q

/-- The matrix of a geometric point, with entries in the algebraic closure. -/
abbrev geomMatrix {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) (g : barSpec K ⟶ G.X) :
    Matrix (Fin n) (Fin n) (AlgebraicClosure K) :=
  (σ.affineMatrix (CommAlgCat.of K (AlgebraicClosure K)) g :
    Matrix (Fin n) (Fin n) (AlgebraicClosure K))

/-- Geometric matrices are multiplicative. -/
theorem geomMatrix_mul {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) (g h : barSpec K ⟶ G.X) :
    geomMatrix σ (g * h) = geomMatrix σ g * geomMatrix σ h := by
  simp only [geomMatrix, map_mul, Units.val_mul]

/-- The geometric matrix of a rational point is its rational matrix with entries mapped
to the algebraic closure. -/
theorem geomMatrix_rational {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) (x : rationalPoints G) :
    geomMatrix σ (baseArrow K ≫ x) =
      (σ.rationalMatrix x : Matrix (Fin n) (Fin n) K).map (algebraMap K (AlgebraicClosure K)) := by
  let f : CommAlgCat.of (CommRingCat.of K) K ⟶
      CommAlgCat.of (CommRingCat.of K) (AlgebraicClosure K) :=
    CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K))
  have hpt : baseArrow K ≫ x =
      (algSpec (CommRingCat.of K)).map f.op ≫ MatrixRepresentation.rationalAffinePoint x := by
    rw [MatrixRepresentation.rationalAffinePoint, ← Category.assoc]
    exact congrArg (· ≫ x) (base_hom_ext _ _)
  rw [geomMatrix, hpt, σ.affineMatrix_naturality f, ← MatrixRepresentation.rationalMatrix_eq_affineMatrix]
  rfl

/-- The diagonal isomorphisms of a frame are the identity. -/
theorem frame_self {F : Type u} [Field F] [CharZero F] {I : Type} {C : I → Component F}
    (f : Frame C) (i : I) {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ (C i).G.X) : (f.ψ i i).toFun a x = x := by
  have h := f.comp i i i a x
  exact ((f.ψ i i).toFun a).injective h.symm

/-- A matrix whose nonnegative powers are the specializations of one polynomial matrix at the
natural numbers is unipotent: high iterated forward differences of the entries vanish. -/
theorem isNilpotent_sub_one_of_powers {L : Type*} [CommRing L] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) L) (P : Matrix (Fin n) (Fin n) L[X])
    (hP : ∀ k : ℕ, (aeval (k : L)).mapMatrix P = V ^ k) : IsNilpotent (V - 1) := by
  let d := (Finset.univ.sup fun a : Fin n × Fin n => (P a.1 a.2).natDegree) + 1
  refine ⟨d, ?_⟩
  ext i j
  have hd : (P i j).natDegree < d := Nat.lt_succ_of_le
    (Finset.le_sup (f := fun a : Fin n × Fin n => (P a.1 a.2).natDegree) (Finset.mem_univ (i,j)))
  have step (m k : ℕ) : (fwdDiff (1 : L))^[m] (P i j).eval (k : L) =
      ((V - 1) ^ m * V ^ k) i j := by
    induction m generalizing k with
    | zero =>
      simpa [AlgHom.mapMatrix_apply, coe_aeval_eq_eval] using congrArg (fun A => A i j) (hP k)
    | succ m ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ, ih, ih,
        pow_succ (V - 1), mul_assoc, sub_mul, one_mul, pow_succ', mul_sub, Matrix.sub_apply]
  simpa [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd] using (step d 0).symm

/-- The geometric point of a specialized affine point is obtained by composing the
specialization with the inclusion of the base field into its algebraic closure. -/
theorem baseArrow_comp_specialize {Z : GroupScheme (Spec (CommRingCat.of K))} {B : Type u}
    [CommRing B] [Algebra K B] (f : B →ₐ[K] K) (y : Z.affinePoints (CommAlgCat.of K B)) :
    baseArrow K ≫ JordanComponents.specialize f y =
      (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom ((Algebra.ofId K (AlgebraicClosure K)).comp f)).op ≫ y := by
  have h : (algSpec (CommRingCat.of K)).map
      (CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K))).op ≫ (ringTestSelfIso K).hom =
      baseArrow K := base_hom_ext _ _
  have hs : ∀ p : RingPoint K Z.X K,
      (rationalPointEquiv K Z.X).symm p = (ringTestSelfIso K).inv ≫ p := by
    intro p
    apply Over.OverMorphism.ext
    rw [rationalPointEquiv_symm_left, Over.comp_left]
    exact (Category.id_comp _).symm
  rw [JordanComponents.specialize, hs, GroupScheme.affinePointMap_apply, ← h]
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
  rfl

/-- Geometric matrices respect powers. -/
theorem geomMatrix_pow {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) (g : barSpec K ⟶ G.X) (k : ℕ) :
    geomMatrix σ (g ^ k) = geomMatrix σ g ^ k := by
  simp only [geomMatrix, map_pow, Units.val_pow_eq_pow_val]

/-- A local isomorphism over the geometric point sends a unipotent rational point to a point
with unipotent geometric matrix: the powers of a unipotent point are interpolated by one
polynomial point, and the local isomorphism transports this interpolation. -/
theorem geomMatrix_unipotent [CharZero K] {D : Component K}
    {G : GroupScheme (Spec (CommRingCat.of K))} (e : LocalGroupIso D.G G (barSpec K)) {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) {u : D.points} (hu : D.Unipotent u) :
    IsNilpotent (geomMatrix σ ((e.toFun (𝟙 _)) (baseArrow K ≫ u)) - 1) := by
  have hcl : IsClosedSubgroup (𝟙 D.G) := by
    change IsClosedImmersion (𝟙 D.G.X.left)
    infer_instance
  obtain ⟨y, hy⟩ := Descent.PolynomialPowers.of_map (𝟙 D.G) hcl (p := u)
    (by rw [rationalPoints.map_apply]; convert hu using 2; exact Category.comp_id u)
  let incl : CommAlgCat.of K K[X] ⟶ CommAlgCat.of K (AlgebraicClosure K)[X] :=
    CommAlgCat.ofHom (Polynomial.mapAlgHom (Algebra.ofId K (AlgebraicClosure K)))
  let c : CommAlgCat.of K (AlgebraicClosure K) ⟶ CommAlgCat.of K (AlgebraicClosure K)[X] :=
    CommAlgCat.ofHom ((Algebra.ofId (AlgebraicClosure K) (AlgebraicClosure K)[X]).restrictScalars K)
  let w := e.toFun ((algSpec (CommRingCat.of K)).map c.op)
    ((algSpec (CommRingCat.of K)).map incl.op ≫ y)
  refine isNilpotent_sub_one_of_powers _
    (σ.affineMatrix (CommAlgCat.of K (AlgebraicClosure K)[X]) w :
      Matrix (Fin n) (Fin n) (AlgebraicClosure K)[X]) fun k => ?_
  let ev : CommAlgCat.of K (AlgebraicClosure K)[X] ⟶ CommAlgCat.of K (AlgebraicClosure K) :=
    CommAlgCat.ofHom ((aeval (k : AlgebraicClosure K)).restrictScalars K)
  have hc : c ≫ ev = 𝟙 _ := by
    ext a
    simp [ev, c]
  have hincl : incl ≫ ev = CommAlgCat.ofHom ((Algebra.ofId K (AlgebraicClosure K)).comp
      (aeval (k : K))) := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    simp [incl, ev]
  have h1 : (algSpec (CommRingCat.of K)).map ev.op ≫ (algSpec (CommRingCat.of K)).map c.op =
      𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, hc, op_id, CategoryTheory.Functor.map_id]
  have h2 : (algSpec (CommRingCat.of K)).map ev.op ≫
      (algSpec (CommRingCat.of K)).map incl.op ≫ y = baseArrow K ≫ u ^ k := by
    rw [← hy k, baseArrow_comp_specialize, ← Category.assoc, ← Functor.map_comp, ← op_comp, hincl]
  have h3 : (algSpec (CommRingCat.of K)).map ev.op ≫ w =
      e.toFun (𝟙 _) (baseArrow K ≫ u ^ k) := by
    rw [← e.naturality, h1, h2]
  have h4 : (aeval (k : AlgebraicClosure K)).mapMatrix
      (σ.affineMatrix (CommAlgCat.of K (AlgebraicClosure K)[X]) w :
        Matrix (Fin n) (Fin n) (AlgebraicClosure K)[X]) =
      geomMatrix σ ((algSpec (CommRingCat.of K)).map ev.op ≫ w) := by
    rw [geomMatrix, σ.affineMatrix_naturality ev]
    rfl
  rw [h4, h3, MonObj.comp_pow, map_pow, geomMatrix_pow]

/-- The geometric point of a rational point is its base change to the algebraic closure. -/
theorem baseArrow_comp_eq_changeRing {X : Over (Spec (CommRingCat.of K))}
    (x : RationalPoint K X) :
    baseArrow K ≫ x = RingPoint.changeRing (Algebra.ofId K (AlgebraicClosure K))
      (rationalPointEquiv K X x) := by
  have h : rationalPointEquiv K X x = (ringTestSelfIso K).hom ≫ x := by
    apply Over.OverMorphism.ext
    rw [rationalPointEquiv_left, Over.comp_left]
    exact (Category.id_comp _).symm
  change _ = ringTestMap K _ ≫ rationalPointEquiv K X x
  rw [h, ← Category.assoc]
  exact congrArg (· ≫ x) (base_hom_ext _ _)

/-- A `K`-linear functional applied to the traced transported matrix of a rational point is a
regular function of the point, hence continuous: it is computed from the universal point of
`H` over `K̄ ⊗[K] Γ(H)`, whose specialization along a rational point `x` is the geometric point
of `x`. -/
theorem continuous_transport [TopologicalSpace K] {H G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine H.X.left] (e : LocalGroupIso H G (barSpec K)) {n : ℕ}
    (σ : MatrixRepresentation G (Fin n)) (B : Matrix (Fin n) (Fin n) K)
    (lam : AlgebraicClosure K →ₗ[K] K) :
    letI := rationalPointTopology K H.X
    Continuous fun x : rationalPoints H =>
      lam ((B.map (algebraMap K (AlgebraicClosure K)) *
        geomMatrix σ ((e.toFun (𝟙 _)) (baseArrow K ≫ x))).trace) := by
  let := rationalPointTopology K H.X
  let U : RingPoint K H.X (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X) :=
    (affineSchemePointEquiv K H.X _).symm
      (AlgPoint.ofAlgHom Algebra.TensorProduct.includeRight)
  let aA : ringTest K (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X) ⟶ barSpec K :=
    ringTestMap K (Algebra.TensorProduct.includeLeft (S := K))
  let Fa : AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X :=
    Matrix.trace (B.map (algebraMap K (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X)) *
      (σ.affineMatrix (CommAlgCat.of K (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X))
        (e.toFun aA U) :
          Matrix (Fin n) (Fin n) (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X)))
  let Φ : AffineCoordinateRing K H.X :=
    TensorProduct.lid K _ (TensorProduct.map lam LinearMap.id Fa)
  have key : ∀ x : rationalPoints H, lam ((B.map (algebraMap K (AlgebraicClosure K)) *
        geomMatrix σ ((e.toFun (𝟙 _)) (baseArrow K ≫ x))).trace) =
      rationalPointAlgebraHom K H.X x Φ := by
    intro x
    let s : AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X →ₐ[K] AlgebraicClosure K :=
      Algebra.TensorProduct.lift (AlgHom.id K (AlgebraicClosure K))
        ((Algebra.ofId K (AlgebraicClosure K)).comp (rationalPointAlgebraHom K H.X x))
        fun _ _ => Commute.all _ _
    have hsU : RingPoint.changeRing s U = baseArrow K ≫ x := by
      apply (affineSchemePointEquiv K H.X (AlgebraicClosure K)).injective
      rw [affineSchemePointEquiv_changeRing, Equiv.apply_symm_apply,
        baseArrow_comp_eq_changeRing, affineSchemePointEquiv_changeRing]
      ext g0
      simp [s, rationalPointAlgebraHom, AlgPoint.ofAlgHom]
    have hsa : ringTestMap K s ≫ aA = 𝟙 _ := by
      have hc : s.comp (Algebra.TensorProduct.includeLeft (S := K)) =
          AlgHom.id K (AlgebraicClosure K) := by
        ext a
        simp [s]
      rw [← ringTestMap_comp, hc, ringTestMap_id]
    have hval : ringTestMap K s ≫ e.toFun aA U = e.toFun (𝟙 _) (baseArrow K ≫ x) := by
      rw [← e.naturality, hsa, ← hsU]
      rfl
    have hmat : geomMatrix σ (e.toFun (𝟙 _) (baseArrow K ≫ x)) =
        s.mapMatrix (σ.affineMatrix
          (CommAlgCat.of K (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X))
          (e.toFun aA U) :
            Matrix (Fin n) (Fin n) (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X)) := by
      rw [← hval, show ringTestMap K s = (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom s).op from rfl, geomMatrix, σ.affineMatrix_naturality]
      rfl
    have htr : (B.map (algebraMap K (AlgebraicClosure K)) * s.mapMatrix (σ.affineMatrix
          (CommAlgCat.of K (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X))
          (e.toFun aA U) :
            Matrix (Fin n) (Fin n) (AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X))).trace =
          s Fa := by
      simp only [Fa, Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul,
        Matrix.map_apply, AlgHom.mapMatrix_apply, AlgHom.commutes]
    have hlam : ∀ t : AlgebraicClosure K ⊗[K] AffineCoordinateRing K H.X,
        lam (s t) = rationalPointAlgebraHom K H.X x
          (TensorProduct.lid K _ (TensorProduct.map lam LinearMap.id t)) := by
      intro t
      refine TensorProduct.inductionOn t (fun a g0 => ?_) (fun t t' h h' => ?_)
      · simp only [s, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          Algebra.ofId_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.lid_tmul, map_smul, smul_eq_mul]
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      · simp only [map_add, h, h']
    rw [hmat, htr]
    exact hlam Fa
  have hc : Continuous fun x : rationalPoints H => rationalPointAlgebraHom K H.X x Φ :=
    (AlgPoint.continuous_eval Φ).comp ((affineSchemePointHomeomorph K H.X K).continuous.comp
      (rationalPointHomeomorph K H.X).continuous)
  convert hc using 1
  funext x
  exact key x

/-- The trace of `B` times a conjugate of `P` equals that of `B P` when `B` commutes with the
conjugating matrix. -/
theorem trace_mul_conj {R : Type*} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    (B P Q Qi : Matrix n n R) (hQ : Qi * Q = 1) (hB : Commute B Qi) :
    (B * (Q * P * Qi)).trace = (B * P).trace := by
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← hB.eq,
    mul_assoc B, hQ, mul_one]

/-- Traces commute with entrywise ring homomorphisms. -/
theorem trace_map_mul {R L : Type*} [CommRing R] [CommRing L] {n : Type} [Fintype n]
    (f : R →+* L) (B P : Matrix n n R) :
    (B.map f * P.map f).trace = f (B * P).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

end StableCentralSeparation

open StableCentralSeparation in
/-- Stable class functions separating central points modulo the central torus. The value at a
point `x` of the component `k` is `λ(tr(B̄ · σ(ψ_{ik}(x̄))))`: here `σ` is a closed linear
embedding of the quotient of the component `i` by the torus composed with the quotient map,
`B` a polynomial in the difference of the matrices of the two central points, `ψ_{ik}` the
local isomorphism of a fixed frame applied to the geometric point `x̄` of `x`, and
`λ : K̄ → K` a `K`-linear retraction of the inclusion. -/
theorem stableCentralSeparation (K : Type u) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (M : MultipleGroup K) (C : Centre M) (T : CentralTorus M) (i : M.Index)
    (z y : rationalPoints C.Z.toGrp)
    (hzy : ∀ t : rationalPoints T.Z.toGrp,
      C.onPoints i y ≠ rationalPoints.map (T.embed i) t * C.onPoints i z) :
    StableCentralSeparationStatement K M C T i z y hzy := by
  have hG : IsConnectedReductive (M.component i).G := (M.component i).reductive
  have : IsAffineHom (M.component i).G.X.hom := hG.isAffineHom
  have : Smooth (M.component i).G.X.hom := hG.smooth
  have : IsAffine (M.component i).G.X.left := isAffine_of_isAffineHom (M.component i).G.X.hom
  -- The torus is a normal closed subgroup, so the quotient exists.
  have hnormal : (SubgroupFunctor.range (T.embed i)).IsNormal := by
    intro T' g x _ hx
    obtain ⟨t, rfl⟩ := hx
    have hc := commute_of_mem_center (T.central i T' t) g
    change g * (t ≫ (T.embed i).hom.hom) * g⁻¹ ∈ _
    rw [← hc.eq, mul_inv_cancel_right]
    exact ⟨t, rfl⟩
  obtain ⟨Q, q, hQf, hQa, hq⟩ :=
    affineNormalSubgroupQuotient K (M.component i).G T.Z.toGrp (T.embed i) (T.closed i) hnormal
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement K Q hQa hQf
  let σ : MatrixRepresentation (M.component i).G (Fin N) := q ≫ ρ
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion (T.embed i).hom.hom.left := T.closed i
  have hrep : (SubgroupFunctor.range (T.embed i)).IsRepresentedBy (T.embed i) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  -- Two rational points have the same matrix exactly when they differ by a point of `T`.
  have hfib : ∀ g h : (M.component i).points, σ.rationalMatrix g = σ.rationalMatrix h ↔
      ∃ t : rationalPoints T.Z.toGrp, rationalPoints.map (T.embed i) t = g⁻¹ * h := by
    intro g h
    rw [show σ = ρ.restrict q from rfl, JordanComponents.rationalMatrix_restrict,
      JordanComponents.rationalMatrix_restrict, ρ.rationalMatrix_injective.eq_iff]
    exact hq.fibers_iff hrep (Over.mk (𝟙 _)) g h
  have hσT : ∀ t : rationalPoints T.Z.toGrp,
      σ.rationalMatrix (rationalPoints.map (T.embed i) t) = 1 := by
    intro t
    rw [← map_one σ.rationalMatrix, hfib]
    exact ⟨t⁻¹, by rw [map_inv, mul_one]⟩
  have hne : σ.rationalMatrix (C.onPoints i z) ≠ σ.rationalMatrix (C.onPoints i y) := by
    intro h
    obtain ⟨t, ht⟩ := (hfib _ _).1 h
    apply hzy t
    rw [ht, mul_assoc, (C.commute_onPoints i y (C.onPoints i z)).eq, inv_mul_cancel_left]
  -- Central points act by geometrically semisimple matrices.
  have hM : IsMultiplicativeType C.Z.toGrp :=
    centerMultiplicativeType K (M.component i).G C.Z.toGrp (C.embed i) hG
      ⟨C.closed i, (C.represents i).2⟩
  have : IsClosedImmersion (C.embed i).hom.hom.left := C.closed i
  have : IsAffine C.Z.toGrp.X.left := isAffine_of_isAffineHom (C.embed i).hom.hom.left
  have hss : ∀ c : rationalPoints C.Z.toGrp, Lie.IsGeometricallySemisimpleMatrix
      (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K) := by
    intro c
    let τ : MatrixRepresentation C.Z.toGrp (Fin N) := σ.restrict (C.embed i)
    have h1 : σ.rationalMatrix (C.onPoints i c) = τ.rationalMatrix c :=
      (JordanComponents.rationalMatrix_restrict σ (C.embed i) c).symm
    let f : CommAlgCat.of (CommRingCat.of K) K ⟶
        CommAlgCat.of (CommRingCat.of K) (AlgebraicClosure K) :=
      CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K))
    have h2 := τ.affineMatrix_naturality f (MatrixRepresentation.rationalAffinePoint c)
    have h3 := SemisimplePoints.isSemisimple_of_isMultiplicativeType C.Z.toGrp hM τ
      ((algSpec (CommRingCat.of K)).map f.op ≫ MatrixRepresentation.rationalAffinePoint c)
    rw [h2] at h3
    unfold Lie.IsGeometricallySemisimpleMatrix
    rw [h1, MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact h3
  have hcomm : ∀ (c : rationalPoints C.Z.toGrp) (x : (M.component i).points),
      Commute (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K)
        (σ.rationalMatrix x : Matrix (Fin N) (Fin N) K) := fun c x =>
    ((C.commute_onPoints i c x).map σ.rationalMatrix).units_val
  -- The coefficient matrix.
  have hD : ¬ IsNilpotent ((σ.rationalMatrix (C.onPoints i z) : Matrix (Fin N) (Fin N) K) -
      (σ.rationalMatrix (C.onPoints i y) : Matrix (Fin N) (Fin N) K)) :=
    CentralClassSeparation.not_isNilpotent_sub (hcomm z (C.onPoints i y)) (hss z) (hss y)
      (fun h => hne (Units.ext h))
  obtain ⟨B, hBmem, hBtr⟩ := CentralClassSeparation.exists_mem_adjoin_trace_mul_ne_zero hD
  -- A frame, and a `K`-linear retraction of `K → K̄`.
  obtain ⟨f₀, hf₀, -⟩ := M.isClass
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K (AlgebraicClosure K))
    (LinearMap.ker_eq_bot.mpr (algebraMap K (AlgebraicClosure K)).injective)
  have hlam' : ∀ s : K, lam (algebraMap K (AlgebraicClosure K) s) = s := fun s => by
    simpa using LinearMap.congr_fun hlam s
  let Bb : Matrix (Fin N) (Fin N) (AlgebraicClosure K) := B.map (algebraMap K _)
  -- Geometric points of the centre are central among geometric points.
  have hcen : ∀ (k : M.Index) (c : rationalPoints C.Z.toGrp)
      (g : barSpec K ⟶ (M.component k).G.X), Commute (baseArrow K ≫ C.onPoints k c) g := by
    intro k c g
    have hmem : C.onPoints k c ∈ (Langlands.GroupScheme.center (M.component k).G).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
      rw [← (C.represents k).2]
      exact ⟨c, rfl⟩
    exact hmem (barSpec K) (baseArrow K) g
  have hgcomm : ∀ (c : rationalPoints C.Z.toGrp) (g : barSpec K ⟶ (M.component i).G.X),
      Commute (geomMatrix σ (baseArrow K ≫ C.onPoints i c)) (geomMatrix σ g) := fun c g =>
    ((hcen i c g).map (σ.affineMatrix (CommAlgCat.of K (AlgebraicClosure K)))).units_val
  have hBb : ∀ g : barSpec K ⟶ (M.component i).G.X, Commute Bb (geomMatrix σ g) := by
    intro g
    let φa : Matrix (Fin N) (Fin N) K →ₐ[K] Matrix (Fin N) (Fin N) (AlgebraicClosure K) :=
      (Algebra.ofId K (AlgebraicClosure K)).mapMatrix
    have hmem : φa B ∈ Algebra.adjoin K {(φa
        ((σ.rationalMatrix (C.onPoints i z) : Matrix (Fin N) (Fin N) K) -
          (σ.rationalMatrix (C.onPoints i y) : Matrix (Fin N) (Fin N) K)))} := by
      rw [← Set.image_singleton, ← AlgHom.map_adjoin]
      exact ⟨B, hBmem, rfl⟩
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hmem fun D hD' => ?_).symm
    have h1 : ∀ c, φa (σ.rationalMatrix (C.onPoints i c) : Matrix (Fin N) (Fin N) K) =
        geomMatrix σ (baseArrow K ≫ C.onPoints i c) := fun c => (geomMatrix_rational σ _).symm
    rw [Set.mem_singleton_iff.mp hD', map_sub, h1, h1]
    exact ((hgcomm z g).sub_left (hgcomm y g)).symm
  -- The function.
  let Φ : ∀ k : M.Index, (M.component k).points → AlgebraicClosure K := fun k x =>
    (Bb * geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) (baseArrow K ≫ x))).trace
  have hΦi : ∀ x : (M.component i).points,
      lam (Φ i x) = (B * (σ.rationalMatrix x : Matrix (Fin N) (Fin N) K)).trace := by
    intro x
    simp only [Φ, frame_self, geomMatrix_rational, Bb]
    rw [trace_map_mul, hlam']
  refine ⟨fun p => lam (Φ p.1 p.2), ?_, ?_, ?_, ?_⟩
  · -- Separation of the two central points.
    intro h
    change lam (Φ i _) = lam (Φ i _) at h
    rw [hΦi, hΦi] at h
    apply hBtr
    rw [mul_sub, Matrix.trace_sub, h, sub_self]
  · -- Invariance under geometric conjugacy modulo the torus.
    rintro ⟨k, a⟩ ⟨l, b⟩ t hconj
    change lam (Φ k a) = lam (Φ l b)
    congr 1
    obtain ⟨g, hg⟩ : ∃ g, g * (baseArrow K ≫ a) * g⁻¹ = (f₀.ψ k l).toFun (𝟙 _)
        (baseArrow K ≫ (rationalPoints.map (T.embed l) t * b)) :=
      isConj_iff.mp (hconj f₀ hf₀)
    have hT : geomMatrix σ ((f₀.ψ i l).toFun (𝟙 _)
        (baseArrow K ≫ rationalPoints.map (T.embed l) t)) = 1 := by
      rw [rationalPoints.map_apply, ← Category.assoc, T.compatible f₀ hf₀ i l, Category.assoc,
        ← rationalPoints.map_apply, geomMatrix_rational, hσT, Units.val_one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have hkey : (f₀.ψ i k).toFun (𝟙 _) g * (f₀.ψ i k).toFun (𝟙 _) (baseArrow K ≫ a) *
        ((f₀.ψ i k).toFun (𝟙 _) g)⁻¹ =
        (f₀.ψ i l).toFun (𝟙 _) (baseArrow K ≫ rationalPoints.map (T.embed l) t) *
          (f₀.ψ i l).toFun (𝟙 _) (baseArrow K ≫ b) := by
      rw [← map_mul, ← map_inv, ← map_mul, hg, ← f₀.comp, MonObj.comp_mul, map_mul]
    have hinv : geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) g)⁻¹ *
        geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) g) = 1 := by
      rw [← geomMatrix_mul, inv_mul_cancel]
      simp [geomMatrix]
    calc Φ k a = (Bb * (geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) g) *
          geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) (baseArrow K ≫ a)) *
          geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) g)⁻¹)).trace :=
          (trace_mul_conj _ _ _ _ hinv (hBb _)).symm
      _ = Φ l b := by
        rw [← geomMatrix_mul, ← geomMatrix_mul, hkey, geomMatrix_mul, hT, one_mul]
  · -- Constancy on central translates of the unipotent set.
    intro c k u hu
    change lam (Φ k _) = lam (Φ k _)
    congr 1
    have hC : (f₀.ψ i k).toFun (𝟙 _) (baseArrow K ≫ C.onPoints k c) =
        baseArrow K ≫ C.onPoints i c := by
      simp only [Centre.onPoints, rationalPoints.map_apply]
      rw [← Category.assoc, C.compatible f₀ hf₀ i k, Category.assoc]
    have hnil := geomMatrix_unipotent (f₀.ψ i k) σ hu
    have hP : Commute (Bb * geomMatrix σ (baseArrow K ≫ C.onPoints i c))
        (geomMatrix σ ((f₀.ψ i k).toFun (𝟙 _) (baseArrow K ≫ u)) - 1) :=
      ((hBb _).mul_left (hgcomm c _)).sub_right (Commute.one_right _)
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent (hP.isNilpotent_mul_left hnil)).eq_zero
    rw [mul_sub, mul_one, Matrix.trace_sub, sub_eq_zero] at ht
    simp only [Φ]
    rw [MonObj.comp_mul, map_mul, geomMatrix_mul, hC, ← mul_assoc]
    exact ht
  · -- Continuity on each component.
    intro k
    have : IsAffineHom (M.component k).G.X.hom := (M.component k).reductive.isAffineHom
    have : IsAffine (M.component k).G.X.left := isAffine_of_isAffineHom (M.component k).G.X.hom
    exact continuous_transport (f₀.ψ i k) σ B lam

end Langlands.Stabilization.Geometric

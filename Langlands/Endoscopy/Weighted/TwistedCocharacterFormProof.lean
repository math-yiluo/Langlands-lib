import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup
import Langlands.GroupScheme.MatrixRepresentationConjugate

/-!
# An invariant quadratic form on the cocharacters of a twisted Levi model

This file proves `Langlands.Endoscopy.Weighted.TwistedCocharacterFormStatement`
(Waldspurger 2009, §2.1, p. 120). For a faithful matrix representation `ρ` of `G`, the weight
polynomial of a cocharacter `c` is the trace of `ρ ∘ c` at the universal point of `𝔾_m`, a
Laurent polynomial `∑ Tᵉ` over the weights `e` of `c`. The form `Q` sums, over the powers
`θ ^ j` (`j < orderOf θ`) of the finite-order automorphism `θ` of the pinning, the squared
weights of `θ ^ j ∘ c`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme


namespace CocharacterWeight

variable {k : Type u} [Field k]

/-- The Laurent polynomial algebra `k[T, T⁻¹]` as a test algebra over `k`. -/
abbrev laurentAlgebra (k : Type u) [Field k] : CommAlgCat (CommRingCat.of k) :=
  CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial k)

/-- The universal point of `𝔾_m` over `k`, with values in `k[T, T⁻¹]`. -/
def universalAffinePoint (k : Type u) [Field k] :
    (algSpec (CommRingCat.of k)).obj (op (laurentAlgebra k)) ⟶
      (Gm (Spec (CommRingCat.of k))).X :=
  Gm.universalPoint (CommRingCat.of k)

/-- The weight polynomial of a cocharacter in a matrix representation. -/
def weightPolynomial {H : GroupScheme (Spec (CommRingCat.of k))} {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation H n)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) : LaurentPolynomial k :=
  Matrix.trace (ρ.affineMatrix (laurentAlgebra k)
    (universalAffinePoint k ≫ c.hom.hom) : Matrix n n (LaurentPolynomial k))

variable {H : GroupScheme (Spec (CommRingCat.of k))} {n : Type} [Fintype n] [DecidableEq n]

/-- Conjugating a cocharacter by a rational point does not change its weight polynomial. -/
theorem weightPolynomial_innerIso (ρ : MatrixRepresentation H n)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X) :
    weightPolynomial ρ (c ≫ (H.innerIso g).hom) = weightPolynomial ρ c := by
  unfold weightPolynomial
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj _ _

/-- Conjugating the representation by a rational point of `GL_n` does not change weight
polynomials. -/
theorem weightPolynomial_conjugate (ρ : MatrixRepresentation H n)
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (GeneralLinear.groupScheme n (CommRingCat.of k)).X)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    weightPolynomial (ρ.conjugate q) c = weightPolynomial ρ c := by
  unfold weightPolynomial
  rw [MatrixRepresentation.conjugate_affineMatrix, Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj _ _

/-- A cocharacter acting diagonally with exponents `e` has weight polynomial `∑ᵢ T ^ e i`. -/
theorem weightPolynomial_eq_of_diagonal (ρ : MatrixRepresentation H n)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) (e : n → ℤ)
    (h : c ≫ ρ = GeneralLinear.diagonalCocharacter n (CommRingCat.of k) e) :
    weightPolynomial ρ c = ∑ i, LaurentPolynomial.T (e i) := by
  unfold weightPolynomial
  rw [MatrixRepresentation.affineMatrix_apply, Category.assoc, ← Grp.comp_hom_hom, h,
    GeneralLinear.CocharacterDiagonal.affinePointsEquiv_diagonalCocharacter]
  have hT : Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj
      (op (laurentAlgebra k))).hom (universalAffinePoint k) =
      Gm.relativeCoordUnit k :=
    Units.ext (Gm.affinePointsEquiv_universalPoint (CommRingCat.of k))
  rw [hT]
  exact (Matrix.trace_diagonal _).trans
    (Finset.sum_congr rfl fun i _ => Gm.relativeCoordUnit_zpow_val k (e i))

section Conj

variable {S S' : Scheme.{u}} (b : S' ⟶ S)

/-- If after base change along `b` the morphism `α` is `β` followed by an inner automorphism,
then on points over `S'` the morphisms `α` and `β` differ by a conjugation. -/
theorem exists_conj_of_baseChange {G H : GroupScheme S} (α β : G ⟶ H)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X)
    (h : (GroupScheme.baseChange b).map α =
      (GroupScheme.baseChange b).map β ≫ (((GroupScheme.baseChange b).obj H).innerIso g).hom)
    (T' : Over S') (x : (Over.map b).obj T' ⟶ G.X) :
    ∃ y : (Over.map b).obj T' ⟶ H.X, x ≫ α.hom.hom = y * (x ≫ β.hom.hom) * y⁻¹ := by
  refine ⟨baseChangePointsEquiv b H T'
    (((GroupScheme.baseChange b).obj H).constantPoint g T'), ?_⟩
  obtain ⟨z, rfl⟩ := (baseChangePointsEquiv b G T').surjective x
  rw [← baseChangePointsEquiv_comp, ← baseChangePointsEquiv_comp, h, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv]

end Conj

/-- Two morphisms `α, β : H → H'` that differ by conjugation on the points of `H` over the
Laurent test scheme of a field extension `K` give every cocharacter the same weight
polynomial. -/
theorem weightPolynomial_eq_of_conj (K : Type u) [Field K] [Algebra k K]
    {H' : GroupScheme (Spec (CommRingCat.of k))} (ρ : MatrixRepresentation H' n) (α β : H ⟶ H')
    (hconj : ∀ x : (Over.map (algebraBaseMap k K)).obj (Gm.relativeLaurent (CommRingCat.of K)) ⟶
      H.X, ∃ y, x ≫ α.hom.hom = y * (x ≫ β.hom.hom) * y⁻¹)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    weightPolynomial ρ (c ≫ α) = weightPolynomial ρ (c ≫ β) := by
  apply LaurentGaloisDescent.extend_injective k K
  let f : laurentAlgebra k ⟶ CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial K) :=
    CommAlgCat.ofHom (GaloisCocharacterDescent.extendAlg k K)
  let z := (algSpec (CommRingCat.of k)).map f.op ≫ universalAffinePoint k ≫ c.hom.hom
  have key : ∀ ψ : H ⟶ H', LaurentGaloisDescent.extend k K (weightPolynomial ρ (c ≫ ψ)) =
      Matrix.trace (ρ.affineMatrix _ (z ≫ ψ.hom.hom) : Matrix n n (LaurentPolynomial K)) := by
    intro ψ
    unfold weightPolynomial
    rw [AddMonoidHom.map_trace]
    simp only [z, Grp.comp_hom_hom, Category.assoc]
    rw [ρ.affineMatrix_naturality]
    rfl
  rw [key α, key β]
  obtain ⟨y, hy⟩ := hconj ((GaloisCocharacterDescent.laurentBaseIso k K).inv ≫ z)
  have hz : z ≫ α.hom.hom = ((GaloisCocharacterDescent.laurentBaseIso k K).hom ≫ y) *
      (z ≫ β.hom.hom) * ((GaloisCocharacterDescent.laurentBaseIso k K).hom ≫ y)⁻¹ := by
    have := congrArg ((GaloisCocharacterDescent.laurentBaseIso k K).hom ≫ ·) hy
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Iso.hom_inv_id_assoc, Category.assoc] using this
  rw [hz, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj _ _

/-- An inner automorphism followed by any morphism `ψ` gives every cocharacter the weight
polynomial of `ψ`. -/
theorem weightPolynomial_innerIso_comp {H' : GroupScheme (Spec (CommRingCat.of k))}
    (ρ : MatrixRepresentation H' n) (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (ψ : H ⟶ H') (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    weightPolynomial ρ (c ≫ (H.innerIso g).hom ≫ ψ) = weightPolynomial ρ (c ≫ ψ) := by
  refine weightPolynomial_eq_of_conj k ρ _ _ (fun x => ?_) c
  refine ⟨H.constantPoint g _ ≫ ψ.hom.hom, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp]

/-- The sum of the weight polynomials of the translates of a cocharacter by the first `N`
powers of an automorphism `θ`. -/
def orbitWeight (ρ : MatrixRepresentation H n) (θ : Aut H) (N : ℕ)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) : LaurentPolynomial k :=
  ∑ j ∈ Finset.range N, weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)

/-- If `θ ^ N = 1`, the orbit weight is invariant under `θ`. -/
theorem orbitWeight_comp (ρ : MatrixRepresentation H n) (θ : Aut H) {N : ℕ} (hN : θ ^ N = 1)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    orbitWeight ρ θ N (c ≫ θ.asIso.hom) = orbitWeight ρ θ N c := by
  unfold orbitWeight
  have hf : ∀ j : ℕ, weightPolynomial ρ ((c ≫ θ.asIso.hom) ≫ (θ ^ j).asIso.hom) =
      weightPolynomial ρ (c ≫ (θ ^ (j + 1)).asIso.hom) := by
    intro j
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => hf j]
  have h := (Finset.sum_range_succ'
    (fun j => weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)) N).symm.trans
    (Finset.sum_range_succ (fun j => weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)) N)
  simp only [hN, pow_zero] at h
  exact add_right_cancel h

/-- Conjugation by a rational point does not change the orbit weight. -/
theorem orbitWeight_innerIso (ρ : MatrixRepresentation H n) (θ : Aut H) (N : ℕ)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    orbitWeight ρ θ N (c ≫ (H.innerIso g).hom) = orbitWeight ρ θ N c := by
  unfold orbitWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, weightPolynomial_innerIso_comp]

/-- The sum of the squares of the exponents of a Laurent polynomial, weighted by its
coefficients: `∑ aₑ Tᵉ ↦ ∑ e² aₑ`. -/
def sqWeight : LaurentPolynomial k →+ k :=
  (Finsupp.liftAddHom fun e : ℤ => AddMonoidHom.mulLeft (((e ^ 2 : ℤ)) : k)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- `sqWeight (T ^ e) = e ^ 2`. -/
theorem sqWeight_T (e : ℤ) : sqWeight (LaurentPolynomial.T e : LaurentPolynomial k) =
    ((e ^ 2 : ℤ) : k) := by
  change (Finsupp.liftAddHom fun e : ℤ => AddMonoidHom.mulLeft (((e ^ 2 : ℤ)) : k))
    (Finsupp.single e 1) = _
  rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mulLeft, mul_one]

open scoped Classical in
/-- An element of `k` that is an integer, as a real number; zero off the integers. -/
def intPart (x : k) : ℝ :=
  if h : ∃ z : ℤ, (z : k) = x then (h.choose : ℝ) else 0

/-- In characteristic zero, `intPart` recovers an integer. -/
theorem intPart_intCast [CharZero k] (z : ℤ) : intPart (z : k) = z := by
  unfold intPart
  split_ifs with h
  · exact congrArg (fun w : ℤ => (w : ℝ)) (Int.cast_injective h.choose_spec)
  · exact absurd ⟨z, rfl⟩ h

/-- A morphism of group schemes whose underlying morphism of schemes is a monomorphism can be
cancelled on the right. -/
theorem cancel_mono_left {S : Scheme.{u}} {G₁ G₂ G₃ : GroupScheme S} {f g : G₁ ⟶ G₂}
    (i : G₂ ⟶ G₃) [Mono i.hom.hom.left] (h : f ≫ i = g ≫ i) : f = g := by
  have h1 := congrArg (fun φ : G₁ ⟶ G₃ => φ.hom.hom.left) h
  simp only [Grp.comp_hom_hom, Over.comp_left] at h1
  apply (Grp.forget (Over S)).map_injective
  apply (Over.forget S).map_injective
  exact Mono.right_cancellation (f := i.hom.hom.left) _ _ h1

/-- The underlying morphism of schemes of an isomorphism of group schemes is an isomorphism. -/
theorem isIso_left {S : Scheme.{u}} {G₁ G₂ : GroupScheme S} (e : G₁ ≅ G₂) :
    IsIso e.hom.hom.hom.left := by
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  exact (Over.forget _).map_isIso e.hom.hom.hom

open RealTorusSpace TensorProduct in
/-- On the cocharacters of a split torus `s : S → H`, the squared weights of the orbit weight in
a faithful representation are the values of a positive definite symmetric bilinear form. -/
theorem exists_bilinForm [CharZero k] {N : ℕ} (ρ : MatrixRepresentation H (Fin N))
    (hρ : IsClosedSubgroup ρ) (θ : Aut H) {L : ℕ} (hL : 0 < L)
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ H)
    (hS : IsSplitTorus S.toGrp) (hs : Mono s.hom.hom.left) :
    ∃ β : LinearMap.BilinForm ℝ (V S), β.IsSymm ∧ (∀ x, x ≠ 0 → 0 < β x x) ∧
      ∀ ν : cocharacterLattice S, β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) =
        intPart (sqWeight (orbitWeight ρ θ L (CommGroupScheme.groupHom ν ≫ s))) := by
  classical
  choose q χ hqχ using fun j : ℕ =>
    MatrixRepresentation.exists_hasTorusCharacterDiagonal ρ (s ≫ (θ ^ j).asIso.hom) hS
  let χ' : ℕ → Fin N → characterLattice S := fun j i =>
    rationalCharacters.equivCharacterLattice S (χ j i)
  -- The orbit weight of a cocharacter of `S`.
  have hw : ∀ ν : cocharacterLattice S, orbitWeight ρ θ L (CommGroupScheme.groupHom ν ≫ s) =
      ∑ j ∈ Finset.range L, ∑ i, LaurentPolynomial.T (latticePairing S (χ' j i) ν) := by
    intro ν
    unfold orbitWeight
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← weightPolynomial_conjugate ρ (q j)]
    exact weightPolynomial_eq_of_diagonal _ _ _
      (by simpa only [Category.assoc] using (hqχ j).cocharacter ν)
  -- The bilinear form.
  let β : LinearMap.BilinForm ℝ (V S) := ∑ j ∈ Finset.range L, ∑ i,
    (LinearMap.mul ℝ ℝ).compl₁₂ (eval S (χ' j i)) (eval S (χ' j i))
  have hβ : ∀ x y, β x y = ∑ j ∈ Finset.range L, ∑ i, eval S (χ' j i) x * eval S (χ' j i) y := by
    intro x y
    simp [β, LinearMap.sum_apply]
  -- Injectivity of the evaluations at the characters of the untwisted torus.
  let Φ : cocharacterLattice S →ₗ[ℤ] (Fin N → ℤ) :=
    LinearMap.pi fun i => latticePairing S (χ' 0 i)
  have hmono : Mono ((s ≫ (θ ^ 0).asIso.hom) ≫ ρ.conjugate (q 0)).hom.hom.left := by
    have : IsClosedImmersion ρ.hom.hom.left := hρ
    have := isIso_left (θ ^ 0).asIso
    have := isIso_left ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of k)).innerIso (q 0))
    simp only [MatrixRepresentation.conjugate, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hΦ : Function.Injective Φ := by
    intro ν ν' h
    have hd : CommGroupScheme.groupHom ν ≫ (s ≫ (θ ^ 0).asIso.hom) ≫ ρ.conjugate (q 0) =
        CommGroupScheme.groupHom ν' ≫ (s ≫ (θ ^ 0).asIso.hom) ≫ ρ.conjugate (q 0) := by
      rw [(hqχ 0).cocharacter ν, (hqχ 0).cocharacter ν']
      exact congrArg (GeneralLinear.diagonalCocharacter _ _) h
    exact cancel_mono_left _ hd
  let Ψ : V S →ₗ[ℤ] (Fin N → ℝ) :=
    (TensorProduct.piScalarRight ℤ ℤ ℝ (Fin N)).toLinearMap ∘ₗ LinearMap.lTensor ℝ Φ
  have hΨ : Function.Injective Ψ :=
    (TensorProduct.piScalarRight ℤ ℤ ℝ (Fin N)).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) Φ hΦ)
  have hΨe : ∀ x : V S, Ψ x = fun i => eval S (χ' 0 i) x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r ν =>
      funext i
      change TensorProduct.piScalarRight ℤ ℤ ℝ (Fin N) (r ⊗ₜ[ℤ] Φ ν) i = _
      rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, eval_tmul]
      change ((latticePairing S (χ' 0 i)) ν) • r = r * _
      rw [zsmul_eq_mul, mul_comm]
    | add x y hx hy =>
      rw [map_add, hx, hy]
      funext i
      simp
  have hinj : ∀ x : V S, (∀ i, eval S (χ' 0 i) x = 0) → x = 0 := by
    intro x hx
    apply hΨ
    rw [map_zero, hΨe]
    funext i
    exact hx i
  refine ⟨β, ?_, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    simp only [hβ, mul_comm]
  · intro x hx
    rw [hβ]
    have hpos : 0 < ∑ i, eval S (χ' 0 i) x * eval S (χ' 0 i) x := by
      by_contra hlt
      have hle := not_lt.1 hlt
      apply hx
      apply hinj
      intro i
      have h0 : ∑ i, eval S (χ' 0 i) x * eval S (χ' 0 i) x = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_self_nonneg _)).1 h0 i (Finset.mem_univ _))
    exact hpos.trans_le (Finset.single_le_sum
      (f := fun j => ∑ i, eval S (χ' j i) x * eval S (χ' j i) x)
      (fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Finset.mem_range.2 hL))
  · intro ν
    rw [hβ, hw, map_sum]
    simp_rw [map_sum, sqWeight_T]
    have hcast : ∑ j ∈ Finset.range L, ∑ i, (((latticePairing S (χ' j i) ν) ^ 2 : ℤ) : k) =
        ((∑ j ∈ Finset.range L, ∑ i, (latticePairing S (χ' j i) ν) ^ 2 : ℤ) : k) := by
      push_cast
      rfl
    rw [hcast, intPart_intCast]
    push_cast
    simp [eval_tmul, sq]

end CocharacterWeight

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.CocharacterWeight Langlands.AlgebraicGeometry.PointTopology
open CategoryTheory.Limits

universe v

attribute [local instance] twistedHeightTopology

namespace TwistedCocharacterForm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G}

/-- On points over the inertia-fixed field, `θ` is `δ` followed by an inner automorphism. -/
theorem theta_conj_delta (T : TwistedLeviModel B U m)
    (T' : Over (Spec (CommRingCat.of (LocalGalois.Separable.inertiaFixedField F))))
    (x : (Over.map (algebraBaseMap F (LocalGalois.Separable.inertiaFixedField F))).obj T' ⟶
      G.X) :
    ∃ y, x ≫ T.pinning.θ.asIso.hom.hom.hom = y * (x ≫ T.δ.hom.hom.hom) * y⁻¹ := by
  have h := congrArg Iso.hom (T.pinning.lift.symm.trans T.pinning.correction)
  simp only [Functor.mapIso_hom, Iso.trans_hom] at h
  exact exists_conj_of_baseChange _ _ _ _ h T' x

/-- Replacing `θ` by `δ` before any morphism `ψ` does not change weight polynomials. -/
theorem weightPolynomial_delta_comp (T : TwistedLeviModel B U m) {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation G n) (ψ : G ⟶ G)
    (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    weightPolynomial ρ (c ≫ T.δ.hom ≫ ψ) =
      weightPolynomial ρ (c ≫ T.pinning.θ.asIso.hom ≫ ψ) := by
  refine (weightPolynomial_eq_of_conj (LocalGalois.Separable.inertiaFixedField F) ρ _ _
    (fun x => ?_) c).symm
  obtain ⟨y, hy⟩ := theta_conj_delta T _ x
  refine ⟨y ≫ ψ.hom.hom, ?_⟩
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, hy, MonObj.mul_comp,
    MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]

/-- The orbit weight over the powers of `θ` is invariant under `δ`. -/
theorem orbitWeight_delta (T : TwistedLeviModel B U m) {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation G n)
    (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    orbitWeight ρ T.pinning.θ (orderOf T.pinning.θ) (c ≫ T.δ.hom) =
      orbitWeight ρ T.pinning.θ (orderOf T.pinning.θ) c := by
  rw [← orbitWeight_comp ρ T.pinning.θ (pow_orderOf_eq_one T.pinning.θ) c]
  unfold orbitWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, weightPolynomial_delta_comp]

/-- The group `G` of a twisted Levi model is locally of finite type, being the generic fibre of
its integral model. -/
theorem locallyOfFiniteType (T : TwistedLeviModel B U m) : LocallyOfFiniteType G.X.hom := by
  have : IsIso T.ambient.genericIso.inv.hom.hom.left := isIso_left T.ambient.genericIso.symm
  have h1 : LocallyOfFiniteType T.ambient.genericIso.inv.hom.hom.left := inferInstance
  have h2 : LocallyOfFiniteType
      (pullback.snd T.ambient.group.X.hom (Spec.algebraMap _ F)) := inferInstance
  rw [← Over.w T.ambient.genericIso.inv.hom.hom]
  exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ h1 h2

end TwistedCocharacterForm

open TwistedCocharacterForm in
/-- **An invariant quadratic form on the rational cocharacters of `G`** (Waldspurger 2009,
§2.1, p. 120). -/
theorem twistedCocharacterFormStatement : TwistedCocharacterFormStatement.{u, v} := by
  intro F _ _ _ _ G M _ X B U m T
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance
    (locallyOfFiniteType T)
  have := T.charZero
  refine ⟨fun c => intPart (sqWeight (orbitWeight ρ T.pinning.θ (orderOf T.pinning.θ) c)),
    fun g c => ?_, fun c => ?_, fun S s hS hs => ?_⟩
  · simp only [orbitWeight_innerIso]
  · simp only [orbitWeight_delta]
  · exact exists_bilinForm ρ hρ T.pinning.θ T.pinning.finite.orderOf_pos S s hS hs

end Langlands.Endoscopy.Weighted

import Langlands.Endoscopy.Weighted.FacetDoubleCosets
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.AffineWeilParabolicRadicalTransportProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Dynamic.UnipotentWeightProjector
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.Endoscopy.Weighted.CentralizerAdjointPosition
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.GroupScheme.Torus.UnipotentHom
import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetLeviProjection
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.Endoscopy.Weighted.FacetParabolicModel

/-! # Levi projection of the full fixer

This file proves `Facet.ProjectionStatement`: if `l b` fixes a chart position, with `l` in
the Levi and `b` in the unipotent radical of a parabolic, then `l` fixes it. A cocharacter
`ν` realizes the parabolic, its Levi and its radical dynamically. The weight parts `π n` of
the adjoint action of `ν` on the geometric Lie algebra preserve every split bound. They
commute with the Levi and satisfy `π n * Ad b * π n = π n` on the radical. Hence
`Ad l = ∑ n, π n * Ad (l b) * π n`. -/

noncomputable section

namespace Langlands.GroupScheme.GeneralLinear

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

variable {n : Type} [Fintype n] [DecidableEq n]

/-- On an affine test, a point of the block Levi subgroup functor has zero matrix
entries between distinct weights. -/
theorem affinePointsEquiv_apply_of_mem_blockLevi {R : CommRingCat.{u}} (e : n → ℤ)
    (S : CommAlgCat.{u} R) {x : (algSpec R).obj (op S) ⟶ (groupScheme n R).X}
    (hx : x ∈ (blockLevi n R e).carrier ((algSpec R).obj (op S))) {i j : n}
    (hij : e i ≠ e j) :
    (affinePointsEquiv n R S x : Matrix n n S) i j = 0 := by
  have h := (mem_blockLevi e).1 hx i j hij
  rw [pointsEquiv_eq_affinePointsEquiv, coe_map_GL, Matrix.map_apply] at h
  apply (ConcreteCategory.bijective_of_isIso (Corepresented.affineSectionsIso S).inv).1
  refine h.trans ?_
  simp

/-- A block diagonal matrix commutes with the diagonal indicator of one weight. -/
theorem diagonal_indicator_mul_of_blockLevi {A : Type*} [CommRing A] (e : n → ℤ) (a : ℤ)
    {Y : Matrix n n A} (hY : ∀ i j, e i ≠ e j → Y i j = 0) :
    (Matrix.diagonal fun i => if e i = a then (1 : A) else 0) * Y =
      Y * Matrix.diagonal fun i => if e i = a then (1 : A) else 0 := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : e i = e j
  · rw [hij, mul_comm]
  · rw [hY i j hij, mul_zero, zero_mul]

section Field

variable {K : Type u} [Field K]
  (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ groupScheme n (CommRingCat.of K))

/-- A point of the dynamic centralizer of a cocharacter of `GL_n` commutes with every weight
projector of the cocharacter. -/
theorem weightProjector_mul_of_mem_centralizer
    {A : Type u} [CommRing A] [Algebra K A]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)) ⟶
      (groupScheme n (CommRingCat.of K)).X)
    (hx : x ∈ (Dynamic.centralizer ψ).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)))) (a : ℤ) :
    (weightProjector ψ a).map (algebraMap K A) *
        (affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x :
          Matrix n n A) =
      (affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x :
          Matrix n n A) * (weightProjector ψ a).map (algebraMap K A) := by
  obtain ⟨g, e, hge⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter ψ
  have hπ : weightProjector ψ a = ((g⁻¹ : GL n K) : Matrix n n K) *
      (Matrix.diagonal fun i => if e i = a then (1 : K) else 0) * (g : Matrix n n K) := by
    have h := weightProjector_innerIso ψ g a
    rw [hge, weightProjector_diagonalCocharacter] at h
    rw [h]
    simp only [← Matrix.mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have hx' := (Dynamic.mem_centralizer_conj ψ (baseOfMatrix (CommRingCat.of K) g)).1 hx
  rw [hge, centralizer_diagonalCocharacter] at hx'
  set G' := Matrix.GeneralLinearGroup.map (algebraMap K A) g
  set X := affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x
  have hY : ∀ i j, e i ≠ e j →
      ((G' * X * G'⁻¹ : GL n A) : Matrix n n A) i j = 0 := by
    intro i j hij
    have h := affinePointsEquiv_apply_of_mem_blockLevi e _ hx' hij
    rw [map_mul, map_mul, map_inv, affinePointsEquiv_constantPoint_baseOfMatrix] at h
    exact h
  have hkey := diagonal_indicator_mul_of_blockLevi e a hY
  have hD : (Matrix.diagonal fun i => if e i = a then (1 : K) else 0).map (algebraMap K A) =
      Matrix.diagonal fun i => if e i = a then (1 : A) else 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : e i = a <;> simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hg : (g : Matrix n n K).map (algebraMap K A) = (G' : Matrix n n A) :=
    (coe_map_GL _ _).symm
  have hginv : ((g⁻¹ : GL n K) : Matrix n n K).map (algebraMap K A) =
      ((G'⁻¹ : GL n A) : Matrix n n A) := by
    rw [← map_inv]
    exact (coe_map_GL _ _).symm
  rw [hπ, Matrix.map_mul, Matrix.map_mul, hD, hg, hginv]
  set P := (G' : Matrix n n A)
  set Q := ((G'⁻¹ : GL n A) : Matrix n n A)
  set Dg := Matrix.diagonal fun i => if e i = a then (1 : A) else 0
  have hQP : Q * P = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPQ : P * Q = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Units.val_mul, Units.val_mul] at hkey
  change Dg * (P * (X : Matrix n n A) * Q) = P * (X : Matrix n n A) * Q * Dg at hkey
  calc Q * Dg * P * (X : Matrix n n A)
      = Q * (Dg * (P * (X : Matrix n n A) * Q)) * P := by
        simp only [Matrix.mul_assoc, hQP, Matrix.mul_one]
    _ = Q * (P * (X : Matrix n n A) * Q * Dg) * P := by rw [hkey]
    _ = (X : Matrix n n A) * (Q * Dg * P) := by
        simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]

end Field

end Langlands.GroupScheme.GeneralLinear

namespace Langlands.GroupScheme.MatrixRepresentation

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open _root_.Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  {n : Type} [Fintype n] [DecidableEq n]

/-- In a matrix representation `ρ`, a point of the dynamic centralizer `Z(ν)` commutes with
every weight projector of `ρ ∘ ν`. -/
theorem weightProjector_mul_affineMatrix_of_mem_centralizer (ρ : MatrixRepresentation G n)
    (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) {A : Type u} [CommRing A] [Algebra K A]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)) ⟶ G.X)
    (hx : x ∈ (Dynamic.centralizer ν).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)))) (a : ℤ) :
    (weightProjector (ν ≫ ρ) a).map (algebraMap K A) *
        (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of K) A) x : Matrix n n A) =
      (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of K) A) x : Matrix n n A) *
        (weightProjector (ν ≫ ρ) a).map (algebraMap K A) := by
  rw [affineMatrix_apply]
  exact weightProjector_mul_of_mem_centralizer (ν ≫ ρ) (x ≫ ρ.hom.hom)
    (Dynamic.centralizer_le_comap ν ρ _ hx) a

end Langlands.GroupScheme.MatrixRepresentation

namespace Langlands.GroupScheme.Lie.FiniteCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : FiniteCoordinates G d)
  (L : Type u) [Field L] [Algebra F L]

/-- Matrices over `L` acting on the Lie algebra over `L` through the coordinates `c`. -/
def matrixEnd : Matrix (Fin d) (Fin d) L →ₐ[L] Module.End L (Additive (lieKernel G L)) :=
  ((c.equiv (CommAlgCat.of (CommRingCat.of F) L)).symm.conjAlgEquiv L).toAlgHom.comp
    Matrix.toLinAlgEquiv'.toAlgHom

theorem equiv_matrixEnd (M : Matrix (Fin d) (Fin d) L) (X : Additive (lieKernel G L)) :
    c.equiv (CommAlgCat.of (CommRingCat.of F) L) (c.matrixEnd L M X) =
      M *ᵥ c.equiv (CommAlgCat.of (CommRingCat.of F) L) X := by
  simp [matrixEnd, LinearEquiv.conjAlgEquiv_apply, Matrix.toLinAlgEquiv'_apply]

/-- The adjoint action over `L` is the matrix of the adjoint representation. -/
theorem adjoint_eq_matrixEnd (x : Lie.AffinePoints G L) :
    GroupScheme.adjoint G L x = c.matrixEnd L
      ((adjointRepresentation c).affineMatrix (CommAlgCat.of (CommRingCat.of F) L) x :
        Matrix (Fin d) (Fin d) L) := by
  apply LinearMap.ext
  intro X
  apply (c.equiv (CommAlgCat.of (CommRingCat.of F) L)).injective
  rw [equiv_matrixEnd, ← MatrixRepresentation.affineAction_apply,
    adjointRepresentation_affineAction]

variable (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The weight-`m` part over `L` of the Lie algebra for the cocharacter `Ad ∘ ν`. -/
def weightPart (m : ℤ) : Module.End L (Additive (lieKernel G L)) :=
  c.matrixEnd L ((GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) m).map
    (algebraMap F L))

/-- The weight parts sum to the identity. -/
theorem sum_weightPart :
    ∑ m ∈ GeneralLinear.cocharacterWeightSupport (ν ≫ adjointRepresentation c),
      c.weightPart L ν m = 1 := by
  simp only [weightPart, ← RingHom.mapMatrix_apply, ← map_sum]
  rw [GeneralLinear.sum_weightProjector, map_one, map_one]

/-- The weight parts are orthogonal idempotents. -/
theorem weightPart_mul (p m : ℤ) :
    c.weightPart L ν p * c.weightPart L ν m = if p = m then c.weightPart L ν m else 0 := by
  simp only [weightPart, ← map_mul, ← Matrix.map_mul]
  rw [GeneralLinear.weightProjector_mul]
  split_ifs
  · rfl
  · rw [Matrix.map_zero _ (map_zero _), map_zero]

/-- A point of the dynamic centralizer commutes with the weight parts. -/
theorem weightPart_mul_adjoint_of_mem_centralizer (x : Lie.AffinePoints G L)
    (hx : x ∈ (Dynamic.centralizer ν).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) L)))) (m : ℤ) :
    c.weightPart L ν m * GroupScheme.adjoint G L x =
      GroupScheme.adjoint G L x * c.weightPart L ν m := by
  rw [adjoint_eq_matrixEnd, weightPart, ← map_mul, ← map_mul,
    MatrixRepresentation.weightProjector_mul_affineMatrix_of_mem_centralizer _ ν x hx]

/-- A point of the dynamic unipotent subgroup is the identity on each weight block. -/
theorem weightPart_mul_adjoint_mul_of_mem_unipotent (x : Lie.AffinePoints G L)
    (hx : x ∈ (Dynamic.unipotent ν).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) L)))) (m : ℤ) :
    c.weightPart L ν m * GroupScheme.adjoint G L x * c.weightPart L ν m =
      c.weightPart L ν m := by
  rw [adjoint_eq_matrixEnd, weightPart, ← map_mul, ← map_mul,
    MatrixRepresentation.weightProjector_mul_affineMatrix_mul_of_mem_unipotent _ ν x hx]

/-- The extension of a rational weight vector of weight `m` lies in the weight-`m` part. -/
theorem weightPart_lieKernelMapLinear {m : ℤ} {Z : Additive (lieKernel G F)}
    (hZ : Z ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) m)) (n : ℤ) :
    c.weightPart L ν n (lieKernelMapLinear G (Algebra.ofId F L) Z) =
      if n = m then lieKernelMapLinear G (Algebra.ofId F L) Z else 0 := by
  apply (c.equiv (CommAlgCat.of (CommRingCat.of F) L)).injective
  have hv : c.equiv (CommAlgCat.of (CommRingCat.of F) L)
      (lieKernelMapLinear G (Algebra.ofId F L) Z) =
        fun i => algebraMap F L (c.equiv (CommAlgCat.of (CommRingCat.of F) F) Z i) :=
    c.naturality (CommAlgCat.ofHom (Algebra.ofId F L)) Z
  have key : ∀ (E : Matrix (Fin d) (Fin d) F) (w : Fin d → F),
      E.map (algebraMap F L) *ᵥ (fun i => algebraMap F L (w i)) =
        fun i => algebraMap F L ((E *ᵥ w) i) :=
    fun E w => funext fun i => (RingHom.map_mulVec (algebraMap F L) E w i).symm
  have h := Endoscopy.Weighted.CentralizerAdjointPosition.weightProjector_mulVec_of_mem c ν hZ n
  rw [weightPart, equiv_matrixEnd, hv, key, h]
  split_ifs
  · rw [hv]
  · rw [map_zero]
    funext i
    simp

end Langlands.GroupScheme.Lie.FiniteCoordinates

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

local notation "K" => SeparableClosure F

local instance projectionRootsFintype : Fintype R := Fintype.ofFinite R

/-- Character values on a split torus over a field can be prescribed. -/
theorem exists_torus_characterValue_eq {L : Type u} [Field L]
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (hT : IsSplitTorus T.toGrp)
    (φ : characterLattice T →+ Additive Lˣ) :
    ∃ s : Lie.AffinePoints T.toGrp L,
      ∀ χ : characterLattice T, Lie.characterValue χ s = (φ χ).toMul := by
  let ψ : Multiplicative (characterLattice T) →*
      (Γ(((algSpec (CommRingCat.of L)).obj
        (Opposite.op (CommAlgCat.of (CommRingCat.of L) L))).left, ⊤))ˣ :=
    { toFun := fun χ => Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.toMonoidHom
        (φ χ.toAdd).toMul
      map_one' := by simp
      map_mul' := fun χ ψ => by simp }
  refine ⟨(characterLattice.pointCharactersEquiv T hT _).symm ψ, fun χ => ?_⟩
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.toMonoidHom
    (characterLattice.pointCharacters T _
      ((characterLattice.pointCharactersEquiv T hT _).symm ψ) (.ofAdd χ)) = _
  have hψ : characterLattice.pointCharacters T _
      ((characterLattice.pointCharactersEquiv T hT _).symm ψ) =
        ψ := (characterLattice.pointCharactersEquiv T hT _).apply_symm_apply ψ
  rw [hψ]
  apply Units.ext
  simp [ψ]

/-- For a family `π` with `∑ π n = 1`, an element `a` commuting with every `π n` and an
element `u` with `π n * u * π n = π n`, the block-diagonal part of `a * u` is `a`. -/
theorem sum_mul_mul_right_eq {M Idx : Type*} [Semiring M] (s : Finset Idx) (π : Idx → M)
    (hs : ∑ n ∈ s, π n = 1) {a u : M} (ha : ∀ n, π n * a = a * π n)
    (hu : ∀ n, π n * u * π n = π n) : ∑ n ∈ s, π n * (a * u) * π n = a := by
  calc ∑ n ∈ s, π n * (a * u) * π n = ∑ n ∈ s, a * (π n * u * π n) :=
        Finset.sum_congr rfl fun n _ => by rw [← mul_assoc, ha n]; simp only [mul_assoc]
    _ = a := by simp_rw [hu]; rw [← Finset.mul_sum, hs, mul_one]

/-- The same as `sum_mul_mul_right_eq` for the product `u * a`. -/
theorem sum_mul_mul_left_eq {M Idx : Type*} [Semiring M] (s : Finset Idx) (π : Idx → M)
    (hs : ∑ n ∈ s, π n = 1) {a u : M} (ha : ∀ n, π n * a = a * π n)
    (hu : ∀ n, π n * u * π n = π n) : ∑ n ∈ s, π n * (u * a) * π n = a := by
  calc ∑ n ∈ s, π n * (u * a) * π n = ∑ n ∈ s, π n * u * π n * a :=
        Finset.sum_congr rfl fun n _ => by simp only [mul_assoc]; rw [ha n]
    _ = a := by simp_rw [hu]; rw [← Finset.sum_mul, hs, one_mul]

/-- A property of vectors containing zero, closed under addition and under every `π n`, and
preserved by `f`, is preserved by `∑ n ∈ s, π n * f * π n`. -/
theorem sum_mul_mul_apply_mem {R V Idx : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (p : V → Prop) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (s : Finset Idx)
    (π : Idx → Module.End R V) (hπ : ∀ n x, p x → p (π n x)) (f : Module.End R V)
    (hf : ∀ x, p x → p (f x)) {x : V} (hx : p x) : p ((∑ n ∈ s, π n * f * π n) x) := by
  rw [LinearMap.sum_apply]
  exact Finset.sum_induction _ p hadd h0 fun n _ => hπ n _ (hf _ (hπ n x hx))

namespace Chart

variable (C : Chart R P)

theorem splitBound_zero (v : ToralPoint D ℚ) (d : ℚ) : C.splitBound v d 0 := by
  refine ⟨fun χ => ?_, fun a => ?_⟩ <;> simp

theorem splitBound_add {v : ToralPoint D ℚ} {d : ℚ} {X X' : Additive (lieKernel C.G K)}
    (hX : C.splitBound v d X) (hX' : C.splitBound v d X') : C.splitBound v d (X + X') := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_add, Prod.fst_add, LinearMap.add_apply]
    exact (le_min (hX.1 χ) (hX'.1 χ)).trans (AddValuation.map_add _ _ _)
  · rw [map_add, Prod.snd_add, Pi.add_apply]
    exact (le_min (hX.2 a) (hX'.2 a)).trans (AddValuation.map_add _ _ _)

/-- Keeping or dropping the toral part and scaling each root coordinate by zero or one
preserves every split bound. -/
theorem splitBound_select {v : ToralPoint D ℚ} {d : ℚ} {H : ToralPoint D K} {z : R → K}
    (h : C.splitBound v d (C.expand (H, z))) (b : Bool) (σ : R → K)
    (hσ : ∀ a, σ a = 0 ∨ σ a = 1) :
    C.splitBound v d (C.expand (if b then H else 0, fun a => σ a * z a)) := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [LinearEquiv.symm_apply_apply] at h₁ h₂
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · simp only [LinearEquiv.symm_apply_apply]
    cases b
    · simp
    · exact h₁ χ
  · simp only [LinearEquiv.symm_apply_apply]
    rcases hσ a with h0 | h1
    · simp [h0]
    · simpa [h1] using h₂ a

/-- Distinct characters take distinct values at some geometric point of the chart torus. -/
theorem exists_characterValue_ne {χ χ' : D.X} (h : χ ≠ χ') :
    ∃ s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (Lie.characterValue (C.L.weight χ) s : K) ≠ Lie.characterValue (C.L.weight χ') s := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr h)
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, u ^ f (χ - χ') ≠ u ^ (0 : ℤ) := by
    by_contra! hu
    exact hf (FlagCore.eq_of_forall_zpow_eq hu)
  let φ : characterLattice C.p.toSplitPinning.torus →+ Additive Kˣ :=
    { toFun := fun ψ => Additive.ofMul (u ^ f (C.L.weight.symm ψ))
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add] }
  obtain ⟨s, hs⟩ := exists_torus_characterValue_eq C.p.toSplitPinning.isSplitTorus φ
  refine ⟨s, fun he => hu ?_⟩
  have he' : u ^ f χ = u ^ f χ' := by
    have h2 := Units.ext he
    rw [hs, hs] at h2
    simpa [φ] using h2
  rw [map_sub, zpow_sub, he', mul_inv_cancel, zpow_zero]

/-- Root characters are nontrivial on the chart torus. -/
theorem exists_root_ne_one (a : R) :
    ∃ s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (Lie.characterValue (C.L.weight (D.datum.root a)) s : K) ≠ 1 := by
  obtain ⟨s, hs⟩ := C.exists_characterValue_ne (D.datum.ne_zero a)
  refine ⟨s, ?_⟩
  simpa using hs

open Classical in
/-- A common eigenvector of the chart torus with a root character lies on that root line. -/
theorem eq_of_eigen (a : R) {X : Additive (lieKernel C.G K)}
    (hX : ∀ s, GroupScheme.adjoint C.G K (C.point s) X =
      (Lie.characterValue (C.L.weight (D.datum.root a)) s : K) • X) :
    X = C.expand (0, Pi.single a ((C.expand.symm X).2 a)) := by
  classical
  set H := (C.expand.symm X).1
  set z := (C.expand.symm X).2
  have hy : X = C.expand (H, z) := (C.expand.apply_symm_apply X).symm
  have compare (s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
      (H, fun b : R => (Lie.characterValue (C.L.weight (D.datum.root b)) s : K) * z b) =
        (Lie.characterValue (C.L.weight (D.datum.root a)) s : K) • (H, z) := by
    apply C.expand.injective
    rw [map_smul, ← C.adjoint_point_expand, ← hy]
    exact hX s
  obtain ⟨s₀, hs₀⟩ := C.exists_root_ne_one a
  have hH : H = 0 := by
    have h := congrArg Prod.fst (compare s₀)
    simp only [Prod.smul_fst] at h
    have h' : (1 - (Lie.characterValue (C.L.weight (D.datum.root a)) s₀ : K)) • H = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hs₀))
  have hz : ∀ b, b ≠ a → z b = 0 := by
    intro b hb
    obtain ⟨s, hs⟩ := C.exists_characterValue_ne (χ := D.datum.root b) (χ' := D.datum.root a)
      (fun e => hb (Subtype.ext (D.datum.root.injective e)))
    have h := congrFun (congrArg Prod.snd (compare s)) b
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at h
    have h' : ((Lie.characterValue (C.L.weight (D.datum.root b)) s : K) -
        Lie.characterValue (C.L.weight (D.datum.root a)) s) * z b = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hs)
  conv_lhs => rw [hy]
  rw [hH]
  refine congrArg C.expand (Prod.ext rfl (funext fun b => ?_))
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb, hz b hb]

open Classical in
theorem expand_single (a : R) (r : K) :
    C.expand (0, Pi.single a r) = r • C.expand (0, Pi.single a 1) := by
  rw [← map_smul]
  refine congrArg C.expand (Prod.ext (by simp) (funext fun b => ?_))
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

open Classical in
theorem expand_eq_sum (H : ToralPoint D K) (z : R → K) :
    C.expand (H, z) = C.expand (H, 0) + ∑ a : R, z a • C.expand (0, Pi.single a 1) := by
  classical
  have h₁ : C.expand (H, z) = C.expand (H, 0) + C.expand (0, z) := by
    rw [← map_add]
    simp
  have h₂ : (0, z) = ∑ a : R, ((0 : ToralPoint D K), Pi.single a (z a)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      exact (Finset.univ_sum_single z).symm
  rw [h₁, h₂, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => C.expand_single a (z a))

/-- An idempotent commuting with the chart torus, which fixes or kills all toral vectors,
acts on chart coordinates by keeping or dropping the toral part and scaling each root
coordinate by zero or one. -/
theorem exists_select (π : Module.End K (Additive (lieKernel C.G K))) (hπ : π * π = π)
    (htorus : ∀ s, π * GroupScheme.adjoint C.G K (C.point s) =
      GroupScheme.adjoint C.G K (C.point s) * π)
    (b : Bool) (htoral : ∀ H, π (C.expand (H, 0)) = if b then C.expand (H, 0) else 0) :
    ∃ σ : R → K, (∀ a, σ a = 0 ∨ σ a = 1) ∧ ∀ H z,
      π (C.expand (H, z)) = C.expand (if b then H else 0, fun a => σ a * z a) := by
  classical
  have heig (a : R) (s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
      GroupScheme.adjoint C.G K (C.point s) (C.expand (0, Pi.single a 1)) =
        (Lie.characterValue (C.L.weight (D.datum.root a)) s : K) •
          C.expand (0, Pi.single a 1) := by
    rw [C.adjoint_point_expand, ← map_smul]
    refine congrArg C.expand (Prod.ext (by simp) (funext fun b => ?_))
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  let σ : R → K := fun a => (C.expand.symm (π (C.expand (0, Pi.single a 1)))).2 a
  have hroot (a : R) : π (C.expand (0, Pi.single a 1)) = σ a • C.expand (0, Pi.single a 1) := by
    rw [← C.expand_single]
    apply C.eq_of_eigen a
    intro s
    rw [← Module.End.mul_apply, ← htorus, Module.End.mul_apply, heig, map_smul]
  have hne (a : R) : C.expand (0, Pi.single a (1 : K)) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg Prod.snd (C.expand.injective (h0.trans (map_zero _).symm))) a
    simp at h1
  refine ⟨σ, fun a => ?_, fun H z => ?_⟩
  · have h := congrArg (fun f : Module.End K (Additive (lieKernel C.G K)) =>
      f (C.expand (0, Pi.single a 1))) hπ
    simp only [Module.End.mul_apply] at h
    rw [hroot, map_smul, hroot, smul_smul] at h
    exact IsIdempotentElem.iff_eq_zero_or_one.mp (smul_left_injective K (hne a) h)
  · rw [C.expand_eq_sum H z, C.expand_eq_sum (if b then H else 0), map_add, map_sum, htoral]
    congr 1
    · cases b <;> simp; exact (map_zero C.expand).symm
    · exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hroot, smul_smul, mul_comm]

/-- Such an idempotent preserves every split bound. -/
theorem splitBound_of_select (π : Module.End K (Additive (lieKernel C.G K))) (hπ : π * π = π)
    (htorus : ∀ s, π * GroupScheme.adjoint C.G K (C.point s) =
      GroupScheme.adjoint C.G K (C.point s) * π)
    (b : Bool) (htoral : ∀ H, π (C.expand (H, 0)) = if b then C.expand (H, 0) else 0)
    {v : ToralPoint D ℚ} {d : ℚ} {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) :
    C.splitBound v d (π X) := by
  obtain ⟨σ, hσ, hπσ⟩ := C.exists_select π hπ htorus b htoral
  have hy : X = C.expand ((C.expand.symm X).1, (C.expand.symm X).2) :=
    (C.expand.apply_symm_apply X).symm
  rw [hy] at hX ⊢
  rw [hπσ]
  exact C.splitBound_select hX b σ hσ

end Chart

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

theorem exists_cocharacter : ∃ ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G,
    SubgroupFunctor.range J.Q.p = Dynamic.parabolic ν ∧
    SubgroupFunctor.range J.l = Dynamic.centralizer ν ∧
    SubgroupFunctor.range (J.u ≫ J.Q.p) = Dynamic.unipotent ν := by
  obtain ⟨ν, hP, hL⟩ := GroupScheme.DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    GroupScheme.parabolicDynamic GroupScheme.dynamicGeometricUnipotentRadical Y.C.redG
    J.Q.parabolic J.Q.levi
  refine ⟨ν, hP, ?_, ?_⟩
  · rw [← J.Q.inclusion]
    exact hL
  · have : IsClosedImmersion J.Q.p.hom.hom.left := J.Q.parabolic.isClosedSubgroup
    have hrep : (Dynamic.parabolic ν).IsRepresentedBy J.Q.p := ⟨Over.mono_of_mono_left _, hP⟩
    exact (GroupScheme.AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical
      Y.C.redG ν hrep J.radical).2

/-- The radical carries no rational character, so its points have zero valuation height. -/
theorem valuationHeight_unipotent (y : rationalPoints J.U) :
    valuationHeight Y.C.G (rationalPoints.map (J.u ≫ J.Q.p) y) = 0 := by
  rw [valuationHeight_map]
  refine AddMonoidHom.ext fun χ => ?_
  have h1 : (J.u ≫ J.Q.p) ≫ χ.toMul = (1 : J.U ⟶ (Gm (Spec (CommRingCat.of F))).toGrp) := by
    rw [J.radical.isUnipotent.hom_eq_zero_of_isSplitTorus isSplitTorus_gm ((J.u ≫ J.Q.p) ≫ χ.toMul),
      J.radical.isUnipotent.hom_eq_zero_of_isSplitTorus isSplitTorus_gm
        (1 : J.U ⟶ (Gm (Spec (CommRingCat.of F))).toGrp)]
  have h2 : characterRestrict (J.u ≫ J.Q.p) χ = 0 := congrArg Additive.ofMul h1
  rw [AddMonoidHom.comp_apply, h2, map_zero, AddMonoidHom.zero_apply]

variable {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G}

/-- The chart torus points lie in the Levi. -/
theorem point_mem_centralizer (hL : SubgroupFunctor.range J.l = Dynamic.centralizer ν)
    (s : Lie.AffinePoints Y.C.p.toSplitPinning.torus.toGrp K) :
    Y.C.point s ∈ (Dynamic.centralizer ν).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) := by
  obtain ⟨b, hb, -⟩ := J.restricts.torus s
  rw [← hL]
  exact SubgroupFunctor.mem_range.mpr ⟨J.L.point b, hb⟩

/-- Geometric points of rational Levi points lie in the dynamic centralizer. -/
theorem map_mem_centralizer (hL : SubgroupFunctor.range J.l = Dynamic.centralizer ν)
    (x : rationalPoints J.L.G) :
    Lie.affineMap Y.C.G (Algebra.ofId F K)
        (AffineWeil.sectionsCoeffEquiv F Y.C.G (rationalPoints.map J.l x)) ∈
      (Dynamic.centralizer ν).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) := by
  rw [← hL, AffineWeil.sectionsCoeffEquiv_target, Lie.affineMap_apply]
  exact SubgroupFunctor.mem_range.mpr ⟨_, Category.assoc _ _ _⟩

/-- Geometric points of rational radical points lie in the dynamic unipotent subgroup. -/
theorem unipotent_mem (hU : SubgroupFunctor.range (J.u ≫ J.Q.p) = Dynamic.unipotent ν)
    (y : rationalPoints J.U) :
    Lie.affineMap Y.C.G (Algebra.ofId F K)
        (AffineWeil.sectionsCoeffEquiv F Y.C.G (rationalPoints.map (J.u ≫ J.Q.p) y)) ∈
      (Dynamic.unipotent ν).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) := by
  rw [← hU, AffineWeil.sectionsCoeffEquiv_target, Lie.affineMap_apply]
  exact SubgroupFunctor.mem_range.mpr ⟨_, Category.assoc _ _ _⟩

/-- Toral chart vectors lie in the geometric Lie algebra of the Levi. -/
theorem expand_toral_mem_range (H : ToralPoint D K) :
    Y.C.expand (H, 0) ∈ LinearMap.range (Lie.targetMapLinear J.l K) := by
  have h0 : insertRoots J.sub (0 : T → K) = 0 := by
    funext a
    unfold insertRoots
    split_ifs <;> rfl
  refine ⟨J.L.expand (H, 0), ?_⟩
  rw [J.restricts.expand H 0, h0]

/-- The geometric Lie algebra of the Levi is the weight-zero part. -/
theorem weightPart_of_mem_range (hL : SubgroupFunctor.range J.l = Dynamic.centralizer ν)
    {X : Additive (lieKernel Y.C.G K)} (hX : X ∈ LinearMap.range (Lie.targetMapLinear J.l K))
    (n : ℤ) :
    (Lie.finiteCoordinates Y.C.G).weightPart K ν n X = if n = 0 then X else 0 := by
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  have hr : (Dynamic.centralizer ν).IsRepresentedBy J.l := ⟨Over.mono_of_mono_left _, hL⟩
  have hj : LinearMap.range (Lie.targetMapLinear J.l F) =
      weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) 0) := by
    ext Z
    rw [mem_range_of_represented_iff hr]
    exact (dynamicLie F Y.C.G ν Z.toMul).1
  have hspan := Lie.range_targetMapLinear_le_span K J.l _ hj.le hX
  clear hX
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Z, hZ, rfl⟩ := hx
    exact (Lie.finiteCoordinates Y.C.G).weightPart_lieKernelMapLinear K ν hZ n
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs <;> simp
  | smul a x _ hx =>
    rw [map_smul, hx]
    split_ifs <;> simp

/-- Every weight part preserves every split bound. -/
theorem splitBound_weightPart (hL : SubgroupFunctor.range J.l = Dynamic.centralizer ν) (n : ℤ)
    {v : ToralPoint D ℚ} {d : ℚ} {X : Additive (lieKernel Y.C.G K)}
    (hX : Y.C.splitBound v d X) :
    Y.C.splitBound v d ((Lie.finiteCoordinates Y.C.G).weightPart K ν n X) := by
  refine Y.C.splitBound_of_select _ ?_ (fun s => ?_) (decide (n = 0)) (fun H => ?_) hX
  · rw [Lie.FiniteCoordinates.weightPart_mul]
    simp
  · exact (Lie.finiteCoordinates Y.C.G).weightPart_mul_adjoint_of_mem_centralizer K ν _
      (J.point_mem_centralizer hL s) n
  · rw [J.weightPart_of_mem_range hL (J.expand_toral_mem_range H) n]
    by_cases hn : n = 0 <;> simp [hn]

/-- An element `l b` of the parabolic fixing a chart position has its Levi component `l`
fixing the same position. -/
theorem projects {w' : ToralPoint D ℚ} {Z' : Residual t w'} (D' : Y.At Z') :
    J.Projects D' := by
  obtain ⟨ν, -, hL, hU⟩ := J.exists_cocharacter
  intro l b hg
  have hg' : rationalPoints.map (J.u ≫ J.Q.p) b⁻¹ * rationalPoints.map J.l l⁻¹ ∈
      D'.compact.K := by
    rw [map_inv, map_inv, ← mul_inv_rev]
    exact inv_mem hg
  rw [D'.full] at hg
  rw [D'.full] at hg'
  rw [D'.full]
  unfold Chart.Fixes at hg hg' ⊢
  obtain ⟨hv, hs⟩ := hg
  obtain ⟨-, hs'⟩ := hg'
  set c := Lie.finiteCoordinates Y.C.G
  have hsum := c.sum_weightPart K ν
  have hcomm (x : rationalPoints J.L.G) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map J.l x) =
        Y.C.geometricAdjoint (rationalPoints.map J.l x) * c.weightPart K ν n :=
    c.weightPart_mul_adjoint_of_mem_centralizer K ν _ (J.map_mem_centralizer hL x) n
  have hunip (y : rationalPoints J.U) (n : ℤ) :
      c.weightPart K ν n * Y.C.geometricAdjoint (rationalPoints.map (J.u ≫ J.Q.p) y) *
        c.weightPart K ν n = c.weightPart K ν n :=
    c.weightPart_mul_adjoint_mul_of_mem_unipotent K ν _ (J.unipotent_mem hU y) n
  have preserve (d : ℚ) (s : Finset ℤ) (f : Module.End K (Additive (lieKernel Y.C.G K)))
      (hf : ∀ X, Y.C.splitBound w' d X → Y.C.splitBound w' d (f X))
      {X : Additive (lieKernel Y.C.G K)} (hX : Y.C.splitBound w' d X) :
      Y.C.splitBound w' d ((∑ n ∈ s, c.weightPart K ν n * f * c.weightPart K ν n) X) :=
    sum_mul_mul_apply_mem (Y.C.splitBound w' d) (Y.C.splitBound_zero w' d)
      (fun _ _ => Y.C.splitBound_add) s (c.weightPart K ν)
      (fun n _ hx => J.splitBound_weightPart hL n hx) f hf hX
  have hA : ∀ d X, Y.C.splitBound w' d X →
      Y.C.splitBound w' d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) := by
    intro d X hX
    rw [← sum_mul_mul_right_eq _ _ hsum (hcomm l) (hunip b)]
    refine preserve d _ _ (fun x hx => ?_) hX
    rw [← map_mul]
    exact (hs d x).mpr hx
  have hA' : ∀ d X, Y.C.splitBound w' d X →
      Y.C.splitBound w' d (Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) X) := by
    intro d X hX
    rw [← sum_mul_mul_left_eq _ _ hsum (hcomm l⁻¹) (hunip b⁻¹)]
    refine preserve d _ _ (fun x hx => ?_) hX
    rw [← map_mul]
    exact (hs' d x).mpr hx
  have hinv : Y.C.geometricAdjoint (rationalPoints.map J.l l⁻¹) *
      Y.C.geometricAdjoint (rationalPoints.map J.l l) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  refine ⟨?_, fun d X => ⟨fun h => ?_, hA d X⟩⟩
  · rwa [valuationHeight_mul, J.valuationHeight_unipotent, add_zero] at hv
  · have h' := hA' d (Y.C.geometricAdjoint (rationalPoints.map J.l l) X) h
    rwa [← Module.End.mul_apply, hinv, Module.End.one_apply] at h'

end Inherited.Parabolic

/-- Full fixers of chart positions are compatible with the Levi projection of a parabolic. -/
theorem projection : ProjectionStatement.{i,x,y,r,u,w} := by
  unfold ProjectionStatement
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J D'
  exact J.projects D'

end Langlands.Endoscopy.Weighted.Facet

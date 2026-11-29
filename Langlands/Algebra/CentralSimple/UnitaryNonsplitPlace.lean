import Langlands.Algebra.CentralSimple.UnitarySplitPlace
import Langlands.Algebra.CentralSimple.UnitaryLocalWitt
import Langlands.Algebra.LocalUnitaryDivisionCommutativeProof
import Langlands.Algebra.CentralSimple.UnitaryDivisionSplitting
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Shimura.Unitary.HermitianAdjointChart
import Langlands.Global.FiniteCompletionLocalField

/-! # Unitary algebras at finite places not split in the quadratic center -/

noncomputable section

set_option linter.unusedSectionVars false

open scoped TensorProduct
open Module NumberField IsDedekindDomain

namespace Langlands.CentralSimple.UnitaryNonsplitPlace

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Global.AdelicFunctoriality
open Langlands.CentralSimple.UnitaryLocalQuadratic Langlands.CentralSimple.UnitarySplitPlace
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

variable {F E B : Type u} [Field F] [NumberField F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] [NumberField E]

section Place

variable (w : Langlands.Global.FinitePlace F)
  (h : ¬ IsSquare (algebraMap F (w.adicCompletion F) (skewSq F E)))

include h in
/-- At a place where `K_w ⊗ E` is a field there is a unique place of `E` above `w`. -/
theorem place_unique (q q' : FinitePlacesAbove E w) : q = q' := by
  classical
  by_contra hne
  have hfield := isField_of_not_isSquare F E (w.adicCompletion F) h
  obtain ⟨x, hx⟩ := ((completedTensorComparison F E).1 w).2 (Pi.single q 1)
  have hidem : IsIdempotentElem x := by
    apply ((completedTensorComparison F E).1 w).1
    change finiteTensorMap (L := E) w (x * x) = finiteTensorMap (L := E) w x
    rw [map_mul, hx]
    funext r
    by_cases hr : r = q
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  let := hfield.toField
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hidem with h0 | h1
  · have := congrFun hx q
    rw [h0, map_zero, Pi.single_eq_same, Pi.zero_apply] at this
    exact zero_ne_one this
  · have := congrFun hx q'
    rw [h1, map_one, Pi.single_eq_of_ne (Ne.symm hne)] at this
    exact one_ne_zero this

include h in
theorem centerCoordinate_bijective (q : FinitePlacesAbove E w) :
    Function.Bijective (centerCoordinate w q) := by
  refine ⟨fun x y hxy => ((completedTensorComparison F E).1 w).1 ?_,
    centerCoordinate_surjective w q⟩
  funext q'
  obtain rfl := place_unique w h q q'
  exact hxy

include h in
theorem algebraCoordinate_bijective (q : FinitePlacesAbove E w) :
    Function.Bijective (algebraCoordinate (B := B) w q) := by
  refine ⟨fun x y hxy =>
    (Langlands.Shimura.PlaceTensor.placeTensorEquiv (K := E) w B).injective ?_,
    algebraCoordinate_surjective w q⟩
  funext q'
  obtain rfl := place_unique w h q q'
  exact hxy

variable (q : FinitePlacesAbove E w)

/-- The completed center `K_w ⊗[F] E` is the completion of `E` at the place above `w`. -/
def centerEquiv : (w.adicCompletion F) ⊗[F] E ≃ₐ[w.adicCompletion F] q.1.adicCompletion E :=
  AlgEquiv.ofBijective (centerCoordinate w q) (centerCoordinate_bijective w h q)

include h in
theorem finrank_completion_eq_two : finrank (w.adicCompletion F) (q.1.adicCompletion E) = 2 := by
  rw [← (centerEquiv w h q).toLinearEquiv.finrank_eq, Module.finrank_baseChange,
    Algebra.IsQuadraticExtension.finrank_eq_two]

@[simp] theorem centerEquiv_apply (z : (w.adicCompletion F) ⊗[F] E) :
    centerEquiv w h q z = centerCoordinate w q z := rfl

/-- `K_w ⊗[F] B` is `E_q ⊗[E] B`. -/
def algebraEquiv : (w.adicCompletion F) ⊗[F] B ≃+* q.1.adicCompletion E ⊗[E] B :=
  RingEquiv.ofBijective (algebraCoordinate (B := B) w q) (algebraCoordinate_bijective w h q)

theorem algebraEquiv_apply (x : (w.adicCompletion F) ⊗[F] B) :
    algebraEquiv (B := B) w h q x = algebraCoordinate w q x := rfl

theorem algebraEquiv_centerMap (z : (w.adicCompletion F) ⊗[F] E) :
    algebraEquiv (B := B) w h q (centerMap w z) =
      algebraMap (q.1.adicCompletion E) _ (centerEquiv w h q z) := by
  rw [algebraEquiv_apply, centerEquiv_apply]
  exact algebraCoordinate_centerMap w q z

theorem algebraEquiv_symm_algebraMap (a : q.1.adicCompletion E) :
    (algebraEquiv (B := B) w h q).symm (algebraMap (q.1.adicCompletion E) _ a) =
      centerMap w ((centerEquiv w h q).symm a) := by
  apply (algebraEquiv (B := B) w h q).injective
  rw [RingEquiv.apply_symm_apply, algebraEquiv_centerMap, AlgEquiv.apply_symm_apply]

theorem algebraEquiv_one_tmul (b : B) :
    algebraEquiv (B := B) w h q (1 ⊗ₜ b) = 1 ⊗ₜ b := by
  rw [algebraEquiv_apply, algebraCoordinate_tmul, map_one]

/-- The conjugation transported to the completion `E_q`. -/
def completedConj : AlgebraInvolution (w.adicCompletion F) (q.1.adicCompletion E) :=
  (localConj F E (w.adicCompletion F)).transport (centerEquiv w h q)

theorem completedConj_centerEquiv (z : (w.adicCompletion F) ⊗[F] E) :
    completedConj w h q (centerEquiv w h q z) =
      centerEquiv w h q (localConj F E (w.adicCompletion F) z) :=
  AlgebraInvolution.transport_equiv _ _ z

theorem completedConj_algebraMap (e : E) :
    completedConj w h q (algebraMap E (q.1.adicCompletion E) e) =
      algebraMap E (q.1.adicCompletion E) (conjugation F E e) := by
  have h1 : centerEquiv w h q (1 ⊗ₜ e) = algebraMap E (q.1.adicCompletion E) e := by
    rw [centerEquiv_apply, centerCoordinate_tmul, map_one, one_mul]
  have h2 : centerEquiv w h q (1 ⊗ₜ conjugation F E e) =
      algebraMap E (q.1.adicCompletion E) (conjugation F E e) := by
    rw [centerEquiv_apply, centerCoordinate_tmul, map_one, one_mul]
  rw [← h1, completedConj_centerEquiv, localConj_tmul, h2]

/-- As the completed center is a field, its transported conjugation is an algebra automorphism. -/
def completedConjEquiv : q.1.adicCompletion E ≃ₐ[w.adicCompletion F] q.1.adicCompletion E where
  toFun := completedConj w h q
  invFun := completedConj w h q
  left_inv := (completedConj w h q).apply_apply
  right_inv := (completedConj w h q).apply_apply
  map_mul' := fun a b => ((completedConj w h q).apply_mul a b).trans (mul_comm _ _)
  map_add' := (completedConj w h q).apply_add
  commutes' := (completedConj w h q).apply_algebraMap

theorem completedConjEquiv_apply (x : q.1.adicCompletion E) :
    completedConjEquiv w h q x = completedConj w h q x := rfl

theorem completedConj_nontrivial : ∃ a : q.1.adicCompletion E, completedConj w h q a ≠ a := by
  by_contra! hfix
  apply conjugation_ne_one F E
  ext e
  apply (algebraMap E (q.1.adicCompletion E)).injective
  rw [← completedConj_algebraMap w h q e, hfix, AlgEquiv.one_apply]

theorem completedConjEquiv_ne_one : completedConjEquiv w h q ≠ 1 := by
  intro he
  obtain ⟨a, ha⟩ := completedConj_nontrivial w h q
  exact ha (congrArg (fun g : q.1.adicCompletion E ≃ₐ[w.adicCompletion F] q.1.adicCompletion E =>
    g a) he)

variable (τ : FirstKindInvolution F B)
  (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))

/-- The involution transported to `E_q ⊗[E] B`. -/
def completedInvolution (x : q.1.adicCompletion E ⊗[E] B) : q.1.adicCompletion E ⊗[E] B :=
  algebraEquiv w h q (τ.baseChange (w.adicCompletion F) ((algebraEquiv w h q).symm x))

theorem completedInvolution_add (x y : q.1.adicCompletion E ⊗[E] B) :
    completedInvolution w h q τ (x + y) =
      completedInvolution w h q τ x + completedInvolution w h q τ y := by
  simp only [completedInvolution, map_add]

theorem completedInvolution_mul (x y : q.1.adicCompletion E ⊗[E] B) :
    completedInvolution w h q τ (x * y) =
      completedInvolution w h q τ y * completedInvolution w h q τ x := by
  simp only [completedInvolution, map_mul, FirstKindInvolution.map_mul]

theorem completedInvolution_involutive (x : q.1.adicCompletion E ⊗[E] B) :
    completedInvolution w h q τ (completedInvolution w h q τ x) = x := by
  simp only [completedInvolution, RingEquiv.symm_apply_apply, FirstKindInvolution.apply_apply,
    RingEquiv.apply_symm_apply]

include hτ in
theorem completedInvolution_algebraMap (a : q.1.adicCompletion E) :
    completedInvolution w h q τ (algebraMap _ _ a) = algebraMap _ _ (completedConj w h q a) := by
  rw [completedInvolution, algebraEquiv_symm_algebraMap, baseChange_centerMap w τ hτ,
    algebraEquiv_centerMap, ← completedConj_centerEquiv, AlgEquiv.apply_symm_apply]

include hτ in
theorem completedInvolution_one_tmul (b : B) :
    completedInvolution w h q τ (1 ⊗ₜ b) = 1 ⊗ₜ τ b := by
  rw [completedInvolution, ← algebraEquiv_one_tmul w h q b, RingEquiv.symm_apply_apply,
    FirstKindInvolution.baseChange_tmul]
  exact algebraEquiv_one_tmul w h q (τ b)

include hτ in
theorem completedInvolution_smul (a : q.1.adicCompletion E) (x : q.1.adicCompletion E ⊗[E] B) :
    completedInvolution w h q τ (a • x) = completedConj w h q a • completedInvolution w h q τ x := by
  rw [Algebra.smul_def, completedInvolution_mul, completedInvolution_algebraMap w h q τ hτ,
    ← Algebra.commutes, ← Algebra.smul_def]

theorem completedInvolution_one : completedInvolution w h q τ 1 = 1 := by
  simp only [completedInvolution, map_one, FirstKindInvolution.map_one]

/-- The signed Gram determinants of the Hermitian charts of the completed involution are norms.
This condition is used in even degree. -/
def ChartNormCondition (d : ℕ) : Prop :=
  ∀ (φ : q.1.adicCompletion E ⊗[E] B ≃ₐ[q.1.adicCompletion E]
      Matrix (Fin d) (Fin d) (q.1.adicCompletion E))
    (H : (Matrix (Fin d) (Fin d) (q.1.adicCompletion E))ˣ)
    (hH : matrixTranspose (completedConj w h q) d
      (H : Matrix (Fin d) (Fin d) (q.1.adicCompletion E)) = H),
    (∀ x, φ (completedInvolution w h q τ x) =
      (matrixTranspose (completedConj w h q) d).adjoint H hH (φ x)) →
    ∃ b, completedConj w h q b * b =
      (-1) ^ (d / 2) * (H : Matrix (Fin d) (Fin d) (q.1.adicCompletion E)).det

private theorem mapMatrix_algebraMap' {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (w.adicCompletion F) R] [Algebra (w.adicCompletion F) S] {d : ℕ}
    (f : R ≃ₐ[w.adicCompletion F] S) (z : R) :
    f.mapMatrix (algebraMap R (Matrix (Fin d) (Fin d) R) z) =
      algebraMap S (Matrix (Fin d) (Fin d) S) (f z) := by
  ext i j
  rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply]
  by_cases hij : i = j <;> simp [hij]

include hτ in
/-- **The nonsplit-place chart.** At a finite place `w` where `K_w ⊗ E` is a field, under the
norm condition in even degree, every Hermitian adjoint involution of `M_d(K_w ⊗ E)` whose
signed determinant is a norm (in even degree) is isomorphic to `(K_w ⊗ B, τ)` by an
isomorphism that is the identity on the center. -/
theorem exists_nonsplitChart (d : ℕ) (hd : finrank E B = d ^ 2)
    (hnorm : Odd d ∨ ChartNormCondition w h q τ d)
    (G : (Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E))ˣ)
    (hG : matrixTranspose (localConj F E (w.adicCompletion F)) d
      (G : Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E)) = G)
    (hdetG : Odd d ∨ ∃ b, localConj F E (w.adicCompletion F) b * b =
      (-1) ^ (d / 2) * (G : Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E)).det) :
    ∃ Ψ : Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E) ≃ₐ[w.adicCompletion F]
        (w.adicCompletion F) ⊗[F] B,
      (∀ X, Ψ ((matrixTranspose (localConj F E (w.adicCompletion F)) d).adjoint G hG X) =
        τ.baseChange (w.adicCompletion F) (Ψ X)) ∧
      ∀ z : (w.adicCompletion F) ⊗[F] E,
        Ψ (algebraMap _ (Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E)) z) =
          centerMap w z := by
  classical
  let : ValuativeRel (w.adicCompletion F) := Langlands.Global.FiniteCompletion.valuativeRel w
  have : IsNonarchimedeanLocalField (w.adicCompletion F) :=
    Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  have : CharZero (w.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective
  have : Module.Finite (w.adicCompletion F) (q.1.adicCompletion E) :=
    FiniteExtension.local_finite w q.1
  have : Algebra.IsQuadraticExtension (w.adicCompletion F) (q.1.adicCompletion E) :=
    ⟨finrank_completion_eq_two w h q⟩
  have : CharZero (q.1.adicCompletion E) :=
    charZero_of_injective_algebraMap
      (algebraMap (w.adicCompletion F) (q.1.adicCompletion E)).injective
  have : Algebra.IsSeparable (w.adicCompletion F) (q.1.adicCompletion E) := inferInstance
  have hc := completedConj_nontrivial w h q
  let σ' := completedConjEquiv w h q
  have hσ1 : σ' ≠ 1 := completedConjEquiv_ne_one w h q
  have : IsSimpleRing ((q.1.adicCompletion E) ⊗[E] B) := (Langlands.Brauer.baseChange (q.1.adicCompletion E) (centralSimple E B)).isSimple
  have : Algebra.IsCentral (q.1.adicCompletion E) ((q.1.adicCompletion E) ⊗[E] B) :=
    (Langlands.Brauer.baseChange (q.1.adicCompletion E) (centralSimple E B)).isCentral
  have : FiniteDimensional (q.1.adicCompletion E) ((q.1.adicCompletion E) ⊗[E] B) :=
    (Langlands.Brauer.baseChange (q.1.adicCompletion E) (centralSimple E B)).fin_dim
  have hu : IsUnitaryInvolution (⇑σ') (completedInvolution w h q τ) :=
    ⟨completedInvolution_add w h q τ, completedInvolution_mul w h q τ,
      completedInvolution_involutive w h q τ, completedInvolution_algebraMap w h q τ hτ⟩
  obtain ⟨m, ⟨φ⟩⟩ := Langlands.Algebra.CentralSimple.unitaryDivisionSplitting (w.adicCompletion F)
    (localUnitaryDivisionCommutative (w.adicCompletion F)) (q.1.adicCompletion E) σ' hσ1 ((q.1.adicCompletion E) ⊗[E] B)
    (completedInvolution w h q τ) hu
  have hmd : m = d := by
    have h1 := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, hd, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, mul_one] at h1
    exact (Nat.pow_left_injective (n := 2) (by norm_num)) (show m ^ 2 = d ^ 2 by
      rw [h1, pow_two])
  subst hmd
  have hm : 0 < m := by
    have hpos : 0 < finrank E B := Module.finrank_pos
    rw [hd] at hpos
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  let ρ : AlgebraInvolution (w.adicCompletion F) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) :=
    { linear :=
        { toFun := fun X => φ ((completedInvolution w h q τ) (φ.symm X))
          map_add' := fun X Y => by
            rw [map_add, completedInvolution_add, map_add]
          map_smul' := fun k X => by
            rw [RingHom.id_apply, ← algebraMap_smul (q.1.adicCompletion E) k X, map_smul,
              completedInvolution_smul w h q τ hτ, map_smul, (completedConj w h q).apply_algebraMap,
              algebraMap_smul] }
      map_one := by
        change φ ((completedInvolution w h q τ) (φ.symm 1)) = 1
        rw [map_one, completedInvolution_one, map_one]
      map_mul := fun X Y => by
        change φ ((completedInvolution w h q τ) (φ.symm (X * Y))) = φ ((completedInvolution w h q τ) (φ.symm Y)) * φ ((completedInvolution w h q τ) (φ.symm X))
        rw [map_mul, completedInvolution_mul, map_mul]
      involutive := fun X => by
        change φ ((completedInvolution w h q τ) (φ.symm (φ ((completedInvolution w h q τ) (φ.symm X))))) = X
        rw [AlgEquiv.symm_apply_apply, completedInvolution_involutive, AlgEquiv.apply_symm_apply] }
  have hρ_apply (X : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))) : ρ X = φ ((completedInvolution w h q τ) (φ.symm X)) := rfl
  have hρ (a : (q.1.adicCompletion E)) : ρ (algebraMap (q.1.adicCompletion E) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) a) = algebraMap (q.1.adicCompletion E) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) ((completedConj w h q) a) := by
    rw [hρ_apply, AlgEquiv.commutes, completedInvolution_algebraMap w h q τ hτ,
      AlgEquiv.commutes]
  obtain ⟨H, hH, hρH⟩ := exists_hermitianGram_of_matrixInvolution (completedConj w h q) hm hc ρ hρ
  -- the Gram matrix `G` transported to `(q.1.adicCompletion E)`
  let πM : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E) ≃ₐ[w.adicCompletion F] (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) :=
    (centerEquiv w h q).mapMatrix
  have hπθ (X : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) :
      πM (matrixTranspose (localConj F E (w.adicCompletion F)) m X) =
        matrixTranspose (completedConj w h q) m (πM X) := by
    apply Matrix.ext
    intro i j
    simp only [πM, AlgEquiv.mapMatrix_apply, Matrix.map_apply, matrixTranspose_apply]
    change centerEquiv w h q (localConj F E (w.adicCompletion F) (X j i)) =
      completedConj w h q (centerEquiv w h q (X j i))
    exact (completedConj_centerEquiv w h q (X j i)).symm
  let G' : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))ˣ := Units.map πM.toMonoidHom G
  have hG'v : (G' : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))) = πM (G : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) := rfl
  have hG' : matrixTranspose (completedConj w h q) m (G' : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))) = G' := by
    rw [hG'v, ← hπθ, hG]
  have hπadj (X : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) :
      πM ((matrixTranspose (localConj F E (w.adicCompletion F)) m).adjoint G hG X) =
        (matrixTranspose (completedConj w h q) m).adjoint G' hG' (πM X) := by
    rw [AlgebraInvolution.adjoint_apply, AlgebraInvolution.adjoint_apply, map_mul, map_mul,
      hπθ]
    rfl
  have hdetG' : Odd m ∨ ∃ b : (q.1.adicCompletion E), (completedConj w h q) b * b = (-1) ^ (m / 2) * (G' : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))).det := by
    refine hdetG.imp id fun ⟨b, hb⟩ => ⟨centerEquiv w h q b, ?_⟩
    rw [hG'v, completedConj_centerEquiv, ← map_mul, hb, map_mul, map_pow, map_neg, map_one]
    congr 1
    exact (centerEquiv w h q).toRingHom.map_det _
  have hdetH : Odd m ∨ ∃ b : (q.1.adicCompletion E), (completedConj w h q) b * b = (-1) ^ (m / 2) * (H : (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))).det :=
    hnorm.imp id fun hN => hN φ H hH fun x => by
      rw [← hρH, hρ_apply, AlgEquiv.symm_apply_apply]
  have hbar (x : (q.1.adicCompletion E)) : (fieldInvolution (w.adicCompletion F) (q.1.adicCompletion E)).bar x = (completedConj w h q) x := by
    rw [fieldInvolution_bar, ← conjugation_unique (w.adicCompletion F) (q.1.adicCompletion E) σ' hσ1]
    rfl
  obtain ⟨Q, hQ⟩ := Langlands.CentralSimple.UnitaryLocalWitt.exists_basisChange_adjoint (completedConj w h q) hbar
    G' H hG' hH hdetG' hdetH
  -- the chart
  let Ψr : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E) ≃+* (w.adicCompletion F) ⊗[F] B :=
    πM.toRingEquiv.trans ((matrixBasisChange (R := w.adicCompletion F) Q).toRingEquiv.trans
      (φ.symm.toRingEquiv.trans (algebraEquiv w h q).symm))
  have hΨr_apply (X : Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) :
      Ψr X = (algebraEquiv w h q).symm (φ.symm (matrixBasisChange (R := w.adicCompletion F) Q
        (πM X))) := rfl
  have hscal (z : (w.adicCompletion F) ⊗[F] E) :
      Ψr (algebraMap _ (Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) z) =
        centerMap w z := by
    rw [hΨr_apply]
    have h1 : πM (algebraMap _ (Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)) z) =
        algebraMap (q.1.adicCompletion E) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) (centerEquiv w h q z) := mapMatrix_algebraMap' w (centerEquiv w h q) z
    have h2 : matrixBasisChange (R := w.adicCompletion F) Q (algebraMap (q.1.adicCompletion E) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E))
        (centerEquiv w h q z)) = algebraMap (q.1.adicCompletion E) (Matrix (Fin m) (Fin m) (q.1.adicCompletion E)) (centerEquiv w h q z) := by
      rw [matrixBasisChange_apply, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
    rw [h1, h2, AlgEquiv.commutes, algebraEquiv_symm_algebraMap, AlgEquiv.symm_apply_apply]
  let Ψ := AlgEquiv.ofRingEquiv (f := Ψr) fun k => by
    rw [IsScalarTower.algebraMap_apply (w.adicCompletion F) ((w.adicCompletion F) ⊗[F] E)
      (Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)), hscal, AlgHom.commutes]
  refine ⟨Ψ, fun X => ?_, hscal⟩
  change Ψr _ = τ.baseChange (w.adicCompletion F) (Ψr X)
  rw [hΨr_apply, hΨr_apply, hπadj, hQ, ← hρH, hρ_apply, AlgEquiv.symm_apply_apply]
  change (algebraEquiv w h q).symm (algebraEquiv w h q (τ.baseChange (w.adicCompletion F)
    ((algebraEquiv w h q).symm _))) = _
  rw [RingEquiv.symm_apply_apply]

end Place

end Langlands.CentralSimple.UnitaryNonsplitPlace

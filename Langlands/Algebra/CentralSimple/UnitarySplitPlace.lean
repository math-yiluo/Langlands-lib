import Langlands.Algebra.CentralSimple.UnitaryLocalQuadratic
import Langlands.Algebra.CentralSimple.UnitarySplitExchange
import Langlands.Algebra.NumberFieldBrauerFiniteSupport
import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.Shimura.Unitary.FiniteModels
import Langlands.Shimura.Unitary.Signature

/-! # Unitary algebras at finite places split in the quadratic center -/

noncomputable section

set_option linter.unusedSectionVars false

open scoped TensorProduct
open Module NumberField IsDedekindDomain

namespace Langlands.CentralSimple.UnitarySplitPlace

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Global.AdelicFunctoriality
open Langlands.CentralSimple.UnitaryLocalQuadratic Langlands.CentralSimple.UnitarySplitExchange
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

/-- An involution of the first kind as an algebra involution. -/
def toAlgebraInvolution {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (σ : FirstKindInvolution K A) : AlgebraInvolution K A where
  linear := σ.toLinearMap
  map_one := σ.map_one'
  map_mul := σ.map_mul'
  involutive := σ.involutive'

@[simp] theorem toAlgebraInvolution_apply {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (σ : FirstKindInvolution K A) (x : A) : toAlgebraInvolution σ x = σ x := rfl

section Matrix

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {d : ℕ}

theorem matrixTranspose_algebraMap (c : AlgebraInvolution K R) (z : R) :
    matrixTranspose c d (algebraMap R (Matrix (Fin d) (Fin d) R) z) =
      algebraMap R (Matrix (Fin d) (Fin d) R) (c z) := by
  ext i j
  rw [matrixTranspose_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem adjoint_algebraMap (c : AlgebraInvolution K R) (G : (Matrix (Fin d) (Fin d) R)ˣ)
    (hG : matrixTranspose c d (G : Matrix (Fin d) (Fin d) R) = G) (z : R) :
    (matrixTranspose c d).adjoint G hG (algebraMap R (Matrix (Fin d) (Fin d) R) z) =
      algebraMap R (Matrix (Fin d) (Fin d) R) (c z) := by
  rw [AlgebraInvolution.adjoint_apply, matrixTranspose_algebraMap, ← Algebra.commutes,
    mul_assoc, Units.inv_mul, mul_one]

end Matrix

variable (F E B : Type u) [Field F] [NumberField F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] [NumberField E]

/-- `B` as a central simple algebra over `E`. -/
def centralSimple : CSA.{u, u} E where
  toAlgCat := AlgCat.of E B

open Classical in
/-- The finite places of `F` below a finite place of `E` where `B` is not split. -/
def splitBadPlaces : Finset (Langlands.Global.FinitePlace F) :=
  (Langlands.Brauer.finite_nonsplitFinitePlaces (centralSimple E B)).toFinset.image
    (HeightOneSpectrum.under (𝓞 F))

variable {F E B}

section Place

variable (w : Langlands.Global.FinitePlace F)

/-- The inclusion of the completed center. -/
def centerMap : (w.adicCompletion F) ⊗[F] E →ₐ[(w.adicCompletion F)] (w.adicCompletion F) ⊗[F] B :=
  Algebra.TensorProduct.map (AlgHom.id (w.adicCompletion F) (w.adicCompletion F)) (IsScalarTower.toAlgHom F E B)

@[simp] theorem centerMap_tmul (k : (w.adicCompletion F)) (y : E) :
    centerMap (B := B) w (k ⊗ₜ y) = k ⊗ₜ algebraMap E B y := rfl

theorem baseChange_centerMap (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (z : (w.adicCompletion F) ⊗[F] E) :
    τ.baseChange (w.adicCompletion F) (centerMap w z) = centerMap w (localConj F E (w.adicCompletion F) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul k y =>
    rw [centerMap_tmul, FirstKindInvolution.baseChange_tmul, hτ, localConj_tmul, centerMap_tmul]
  | add x y hx hy => rw [map_add, FirstKindInvolution.map_add, hx, hy, map_add, map_add]

/-- The coordinate of the completed center at a place above `w`. -/
def centerCoordinate (q : FinitePlacesAbove E w) : (w.adicCompletion F) ⊗[F] E →ₐ[(w.adicCompletion F)] q.1.adicCompletion E :=
  (Pi.evalAlgHom (w.adicCompletion F) (fun q : FinitePlacesAbove E w => q.1.adicCompletion E) q).comp
    (finiteTensorMap (L := E) w)

theorem centerCoordinate_tmul (q : FinitePlacesAbove E w) (k : (w.adicCompletion F)) (y : E) :
    centerCoordinate w q (k ⊗ₜ y) =
      FiniteExtension.completionMap w q.1 k * algebraMap E (q.1.adicCompletion E) y :=
  finiteTensorMap_tmul w k y q

theorem centerCoordinate_surjective (q : FinitePlacesAbove E w) :
    Function.Surjective (centerCoordinate w q) := by
  classical
  intro y
  obtain ⟨x, hx⟩ := ((completedTensorComparison F E).1 w).2 (Pi.single q y)
  refine ⟨x, ?_⟩
  change finiteTensorMap (L := E) w x q = y
  rw [hx, Pi.single_eq_same]

/-- The coordinate at `q` of the decomposition of `(w.adicCompletion F) ⊗[F] B` over the places above `w`. -/
def algebraCoordinate (q : FinitePlacesAbove E w) :
    (w.adicCompletion F) ⊗[F] B →+* q.1.adicCompletion E ⊗[E] B :=
  (Pi.evalRingHom (fun q : FinitePlacesAbove E w => q.1.adicCompletion E ⊗[E] B) q).comp
    (Langlands.Shimura.PlaceTensor.placeTensorEquiv (K := E) w B).toRingHom

theorem algebraCoordinate_tmul (q : FinitePlacesAbove E w) (k : (w.adicCompletion F)) (b : B) :
    algebraCoordinate w q (k ⊗ₜ b) = FiniteExtension.completionMap w q.1 k ⊗ₜ b :=
  Langlands.Shimura.PlaceTensor.placeTensorEquiv_tmul (K := E) w B k b q

theorem algebraCoordinate_surjective (q : FinitePlacesAbove E w) :
    Function.Surjective (algebraCoordinate (B := B) w q) := by
  classical
  intro y
  obtain ⟨x, hx⟩ := (Langlands.Shimura.PlaceTensor.placeTensorEquiv (K := E) w B).surjective
    (Pi.single q y)
  exact ⟨x, by
    change (Langlands.Shimura.PlaceTensor.placeTensorEquiv (K := E) w B) x q = y
    rw [hx, Pi.single_eq_same]⟩

theorem algebraCoordinate_centerMap (q : FinitePlacesAbove E w) (z : (w.adicCompletion F) ⊗[F] E) :
    algebraCoordinate w q (centerMap (B := B) w z) =
      algebraMap (q.1.adicCompletion E) (q.1.adicCompletion E ⊗[E] B)
        (centerCoordinate w q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul k y =>
    rw [centerMap_tmul, algebraCoordinate_tmul, centerCoordinate_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := B),
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def, mul_comm]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {r : (w.adicCompletion F)} (hr : r ^ 2 = algebraMap F (w.adicCompletion F) (skewSq F E))

include hr in
theorem exists_place_idempotent :
    ∃ q : FinitePlacesAbove E w, centerCoordinate w q (splitIdempotent F E r) = 1 := by
  have hne : splitIdempotent F E r ≠ 0 := by
    intro h
    have h1 := localConj_splitIdempotent F E hr
    rw [h, AlgebraInvolution.apply_zero, sub_zero] at h1
    exact zero_ne_one h1
  have hinj := ((completedTensorComparison F E).1 w).1
  by_contra hall
  push Not at hall
  apply hne
  apply hinj
  rw [map_zero]
  funext q
  have hidem : IsIdempotentElem (centerCoordinate w q (splitIdempotent F E r)) :=
    (splitIdempotent_idem F E hr).map _
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hidem with h | h
  · exact h
  · exact absurd h (hall q)

include hr in
theorem finrank_completion_eq_one (q : FinitePlacesAbove E w)
    (hq : centerCoordinate w q (splitIdempotent F E r) = 1) :
    finrank (w.adicCompletion F) (q.1.adicCompletion E) = 1 := by
  have : Module.Finite (w.adicCompletion F) (q.1.adicCompletion E) := FiniteExtension.local_finite w q.1
  refine le_antisymm (finrank_le_one 1 fun y => ?_) Module.finrank_pos
  obtain ⟨x, rfl⟩ := centerCoordinate_surjective w q y
  obtain ⟨s, hs⟩ := splitIdempotent_mul F E hr x
  refine ⟨s, ?_⟩
  have h := congrArg (centerCoordinate w q) hs
  rw [map_mul, map_mul, hq, one_mul, AlgHom.commutes, mul_one] at h
  rw [h, Algebra.smul_def, mul_one]

include hr in
theorem centerMap_splitIdempotent_conj (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e)) :
    toAlgebraInvolution (τ.baseChange (w.adicCompletion F)) (centerMap w (splitIdempotent F E r)) =
      1 - centerMap w (splitIdempotent F E r) := by
  rw [toAlgebraInvolution_apply, baseChange_centerMap w τ hτ, localConj_splitIdempotent F E hr,
    map_sub, map_one]

private theorem mapMatrix_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (w.adicCompletion F) R] [Algebra (w.adicCompletion F) S] {d : ℕ}
    (f : R →ₐ[w.adicCompletion F] S) (z : R) :
    f.mapMatrix (algebraMap R (Matrix (Fin d) (Fin d) R) z) =
      algebraMap S (Matrix (Fin d) (Fin d) S) (f z) := by
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply]
  by_cases h : i = j <;> simp [h]

include hr in
/-- **The split-place chart.** At a finite place `w` split in `E` and outside the places below
the nonsplit places of `B`, every Hermitian adjoint involution on `M_d(K_w ⊗ E)` is
isomorphic to `(K_w ⊗ B, τ)` by an isomorphism that is the identity on the center. -/
theorem exists_splitChart (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (hw : w ∉ splitBadPlaces F E B) (d : ℕ) (hd : finrank E B = d ^ 2)
    (G : (Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E))ˣ)
    (hG : matrixTranspose (localConj F E (w.adicCompletion F)) d
      (G : Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E)) = G) :
    ∃ Ψ : Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E) ≃ₐ[w.adicCompletion F]
        (w.adicCompletion F) ⊗[F] B,
      (∀ X, Ψ ((matrixTranspose (localConj F E (w.adicCompletion F)) d).adjoint G hG X) =
        τ.baseChange (w.adicCompletion F) (Ψ X)) ∧
      ∀ z : (w.adicCompletion F) ⊗[F] E,
        Ψ (algebraMap _ (Matrix (Fin d) (Fin d) ((w.adicCompletion F) ⊗[F] E)) z) =
          centerMap w z := by
  classical
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  have : Module.Finite F B := Module.Finite.trans E B
  obtain ⟨q, hq⟩ := exists_place_idempotent w hr
  have hfin1 := finrank_completion_eq_one w hr q hq
  have : Module.Finite (w.adicCompletion F) (q.1.adicCompletion E) :=
    FiniteExtension.local_finite w q.1
  have hqgood : q.1 ∉ Langlands.Brauer.nonsplitFinitePlaces (centralSimple E B) := by
    intro h
    apply hw
    exact Finset.mem_image.2 ⟨q.1, (Set.Finite.mem_toFinset _).2 h, finitePlacesAbove_under w q⟩
  have hsplit : Langlands.Brauer.IsSplit (Langlands.Brauer.baseChange (q.1.adicCompletion E)
      (centralSimple E B)) := by
    by_contra h
    exact hqgood h
  obtain ⟨m, hm, ⟨φ₀⟩⟩ := hsplit
  let φ : q.1.adicCompletion E ⊗[E] B ≃ₐ[q.1.adicCompletion E]
      Matrix (Fin m) (Fin m) (q.1.adicCompletion E) := φ₀
  have hmd : m = d := by
    have h1 := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, Module.finrank_matrix, Module.finrank_self, hd,
      Fintype.card_fin, mul_one] at h1
    exact (Nat.pow_left_injective (n := 2) (by norm_num)) (show m ^ 2 = d ^ 2 by rw [h1, pow_two])
  subst hmd
  set C := (w.adicCompletion F) ⊗[F] B
  set D := Matrix (Fin m) (Fin m) (q.1.adicCompletion E)
  set C' := Matrix (Fin m) (Fin m) ((w.adicCompletion F) ⊗[F] E)
  let t := toAlgebraInvolution (τ.baseChange (w.adicCompletion F))
  let t' := (matrixTranspose (localConj F E (w.adicCompletion F)) m).adjoint G hG
  let pr : C →+* D := φ.toRingHom.comp (algebraCoordinate w q)
  let p : C →ₐ[w.adicCompletion F] D :=
    { pr with
      commutes' := fun k => by
        change φ (algebraCoordinate w q (algebraMap _ C k)) = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          algebraCoordinate_tmul,
          show (FiniteExtension.completionMap w q.1 k ⊗ₜ[E] (1 : B)) =
            algebraMap (q.1.adicCompletion E) (q.1.adicCompletion E ⊗[E] B)
              (FiniteExtension.completionMap w q.1 k) from rfl, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply (w.adicCompletion F) (q.1.adicCompletion E) D]
        rfl }
  have hp_center (z : (w.adicCompletion F) ⊗[F] E) :
      p (centerMap w z) = algebraMap _ D (centerCoordinate w q z) := by
    change φ (algebraCoordinate w q (centerMap w z)) = _
    rw [algebraCoordinate_centerMap, AlgEquiv.commutes]
  let p' : C' →ₐ[w.adicCompletion F] D := (centerCoordinate w q).mapMatrix
  have hp'_center (z : (w.adicCompletion F) ⊗[F] E) :
      p' (algebraMap _ C' z) = algebraMap _ D (centerCoordinate w q z) :=
    mapMatrix_algebraMap w (centerCoordinate w q) z
  have hdimC : finrank (w.adicCompletion F) C = 2 * finrank (w.adicCompletion F) D := by
    rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank F E B, hd,
      Algebra.IsQuadraticExtension.finrank_eq_two, Module.finrank_matrix, hfin1,
      Fintype.card_fin]
    ring
  have hdimC' : finrank (w.adicCompletion F) C' = 2 * finrank (w.adicCompletion F) D := by
    rw [Module.finrank_matrix, Module.finrank_matrix, Module.finrank_baseChange,
      Algebra.IsQuadraticExtension.finrank_eq_two, hfin1, Fintype.card_fin]
    ring
  have hpsurj : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := algebraCoordinate_surjective (B := B) w q (φ.symm y)
    exact ⟨x, by change φ (algebraCoordinate w q x) = y; rw [hx, AlgEquiv.apply_symm_apply]⟩
  have hp'surj : Function.Surjective p' := by
    intro y
    refine ⟨fun i j => (centerCoordinate_surjective w q (y i j)).choose, ?_⟩
    funext i j
    exact (centerCoordinate_surjective w q (y i j)).choose_spec
  have hbij := splitMap_bijective t p (centerMap w (splitIdempotent F E r))
    (centerMap_splitIdempotent_conj w hr τ hτ) hpsurj
    (by rw [hp_center, hq, map_one]) hdimC
  have hbij' := splitMap_bijective t' p'
    (algebraMap _ C' (splitIdempotent F E r))
    (by
      change (matrixTranspose (localConj F E (w.adicCompletion F)) m).adjoint G hG _ = _
      rw [adjoint_algebraMap, localConj_splitIdempotent F E hr, map_sub, map_one])
    hp'surj (by rw [hp'_center, hq, map_one]) hdimC'
  obtain ⟨Ψ, hΨt, hΨp⟩ := exists_exchange_equiv t t' p p' hbij hbij'
  refine ⟨Ψ, fun X => hΨt X, fun z => hΨp _ _ ?_ ?_⟩
  · rw [hp'_center, hp_center]
  · change p' ((matrixTranspose (localConj F E (w.adicCompletion F)) m).adjoint G hG _) =
      p (toAlgebraInvolution (τ.baseChange (w.adicCompletion F)) (centerMap w z))
    rw [adjoint_algebraMap, hp'_center, toAlgebraInvolution_apply, baseChange_centerMap w τ hτ,
      hp_center]

end Place

end Langlands.CentralSimple.UnitarySplitPlace

import Langlands.Group.MatrixGroupCentralRadical
import Langlands.Group.MatrixTorusFixingInnerStatement
import Langlands.Algebra.HarishChandra.CartanAutomorphismRootCharacter
import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Algebra.HarishChandra.ReductiveCartanRoots
import Langlands.Algebra.HarishChandra.ReductiveCartanWeightTransport
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! # Automorphisms of a complex matrix group fixing a maximal torus are inner: proof -/

open Matrix NormedSpace Langlands.LinearLieGroup LieAlgebra LieModule
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.Group.MatrixTorusFixingInner

open Langlands.Group.MatrixGroupLieAlgebra

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-! ### Conjugation of matrices -/

/-- Conjugation of matrices by an invertible matrix. -/
noncomputable def conj (u : GL (Fin n) ℂ) (X : Mat) : Mat :=
  (u : Mat) * X * ((u⁻¹ : GL (Fin n) ℂ) : Mat)

theorem conj_mul (u : GL (Fin n) ℂ) (X Y : Mat) : conj u (X * Y) = conj u X * conj u Y := by
  simp only [conj, mul_assoc, Units.inv_mul_cancel_left]

theorem conj_add (u : GL (Fin n) ℂ) (X Y : Mat) : conj u (X + Y) = conj u X + conj u Y := by
  simp only [conj, Matrix.mul_add, Matrix.add_mul]

theorem conj_sub (u : GL (Fin n) ℂ) (X Y : Mat) : conj u (X - Y) = conj u X - conj u Y := by
  simp only [conj, Matrix.mul_sub, Matrix.sub_mul]

theorem conj_smul (u : GL (Fin n) ℂ) (c : ℂ) (X : Mat) : conj u (c • X) = c • conj u X := by
  simp only [conj, Matrix.mul_smul, Matrix.smul_mul]

theorem conj_inv_conj (u : GL (Fin n) ℂ) (X : Mat) : conj u⁻¹ (conj u X) = X := by
  simp only [conj, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

theorem conj_conj_inv (u : GL (Fin n) ℂ) (X : Mat) : conj u (conj u⁻¹ X) = X := by
  simpa only [inv_inv] using conj_inv_conj u⁻¹ X

theorem eq_zero_of_conj_eq_zero (u : GL (Fin n) ℂ) {X : Mat} (h : conj u X = 0) : X = 0 := by
  rw [← conj_inv_conj u X, h]
  simp [conj]

theorem conj_commutator (u : GL (Fin n) ℂ) (X Y : Mat) :
    conj u (X * Y - Y * X) = conj u X * conj u Y - conj u Y * conj u X := by
  rw [conj_sub, conj_mul, conj_mul]

theorem conj_eq_self_of_commute {u : GL (Fin n) ℂ} {X : Mat} (h : Commute (u : Mat) X) :
    conj u X = X := by
  rw [conj, h.eq, mul_assoc, Units.mul_inv, mul_one]

/-! ### Diagonal matrices -/

/-- The real subspace of matrices with vanishing off-diagonal entries. -/
def offDiagZero : Submodule ℝ Mat where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  add_mem' {A B} hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM i j hij := by rw [Matrix.smul_apply, hM i j hij, smul_zero]

theorem commutator_apply_of_mem_offDiagZero {A : Mat} (hA : A ∈ offDiagZero) (Z : Mat)
    (i j : Fin n) : (A * Z - Z * A) i j = (A i i - A j j) * Z i j := by
  have hAd : A = diagonal fun k => A k k := by
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp
    · rw [hA k l hkl, diagonal_apply_ne _ hkl]
  conv_lhs => rw [hAd]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- A matrix `X` with `exp (t X) - 1` in a real subspace `W` for all real `t` lies in `W`. -/
theorem mem_of_forall_expUnit_sub_one_mem (W : Submodule ℝ Mat) {X : Mat}
    (h : ∀ t : ℝ, ((expUnit Mat (t • X) : GL (Fin n) ℂ) : Mat) - 1 ∈ W) : X ∈ W := by
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rw [hasDerivAt_iff_tendsto_slope] at hd
  simp only [zero_smul, exp_zero, one_mul] at hd
  refine W.closed_of_finiteDimensional.mem_of_tendsto hd (Filter.Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  simp only [zero_smul, exp_zero, sub_zero]
  refine W.smul_mem _ ?_
  have := h t
  rwa [coe_expUnit] at this

/-- If `A V = V A'`, then `exp A * V = V * exp A'`. -/
theorem exp_mul_of_mul_eq {A A' V : Mat} (h : A * V = V * A') :
    ((expUnit Mat A : GL (Fin n) ℂ) : Mat) * V = V * ((expUnit Mat A' : GL (Fin n) ℂ) : Mat) := by
  rw [coe_expUnit, coe_expUnit]
  have hpow : ∀ k : ℕ, A ^ k * V = V * A' ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right V
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) A').mul_left V
  refine h1.unique ?_
  convert h2 using 1
  · funext k
    rw [smul_mul_assoc, hpow, mul_smul_comm]

/-- If `⁅A, V⁆ = c V`, then conjugation by `exp A` multiplies `V` by `exp c`. -/
theorem conj_expUnit_of_commutator {A V : Mat} {c : ℂ} (h : A * V - V * A = c • V) :
    conj (expUnit Mat A) V = Complex.exp c • V := by
  have h' : A * V = V * (A + c • (1 : Mat)) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← h]
    abel
  have he := exp_mul_of_mul_eq h'
  have hc : Commute A (c • (1 : Mat)) := (Commute.one_right A).smul_right c
  rw [coe_expUnit, coe_expUnit, exp_add_of_commute' hc, ← Algebra.algebraMap_eq_smul_one,
    ← algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul] at he
  rw [conj, coe_expUnit, he, coe_expUnit_inv, Matrix.smul_mul, mul_assoc,
    ← exp_add_of_commute' (Commute.neg_right (Commute.refl A)), add_neg_cancel, exp_zero,
    mul_one]

/-! ### The torus and its Lie algebra -/

section Torus

variable {G S : Subgroup (GL (Fin n) ℂ)} (hGp : IsPolynomiallyDefined G)
  (hSp : IsPolynomiallyDefined S) {p : GL (Fin n) ℂ}
  (hp : ∀ s ∈ S, ∃ d : Fin n → ℂ,
    ((p * s * p⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d)

include hp in
/-- The Lie algebra of the torus is diagonal in the basis given by `p`. -/
theorem conj_mem_offDiagZero {X : Mat} (hX : X ∈ lieAlgebra S hSp) :
    conj p X ∈ offDiagZero := by
  apply mem_of_forall_expUnit_sub_one_mem
  intro t
  have he : t • conj p X = (p : Mat) * (t • X) * ((p⁻¹ : GL (Fin n) ℂ) : Mat) := by
    rw [conj, Matrix.mul_smul, Matrix.smul_mul]
  rw [he, expUnit_conj]
  obtain ⟨d, hd⟩ := hp _ (mem_lieAlgebra_iff.mp hX t)
  rw [hd]
  refine offDiagZero.sub_mem (fun i j hij => diagonal_apply_ne _ hij) (fun i j hij => ?_)
  rw [Matrix.one_apply_ne hij]

include hp in
/-- The Lie algebra of the torus is abelian. -/
theorem commute_of_mem {X Y : Mat} (hX : X ∈ lieAlgebra S hSp) (hY : Y ∈ lieAlgebra S hSp) :
    Commute X Y := by
  have hXd := conj_mem_offDiagZero hSp hp hX
  have hYd := conj_mem_offDiagZero hSp hp hY
  have h0 : conj p (X * Y - Y * X) = 0 := by
    rw [conj_commutator]
    ext i j
    rw [commutator_apply_of_mem_offDiagZero hXd, Matrix.zero_apply]
    by_cases hij : i = j
    · rw [hij, sub_self, zero_mul]
    · rw [hYd i j hij, mul_zero]
  exact sub_eq_zero.mp (eq_zero_of_conj_eq_zero p h0)

include hp in
/-- An element of the torus Lie algebra acts semisimply by commutators. -/
theorem commutator_eq_zero_of_commutator_commutator {X Y : Mat} (hX : X ∈ lieAlgebra S hSp)
    (h : X * (X * Y - Y * X) - (X * Y - Y * X) * X = 0) : X * Y - Y * X = 0 := by
  have hXd := conj_mem_offDiagZero hSp hp hX
  have h2 := congrArg (conj p) h
  rw [conj_commutator, conj_commutator] at h2
  simp only [conj, Matrix.mul_zero, Matrix.zero_mul] at h2
  refine eq_zero_of_conj_eq_zero p ?_
  rw [conj_commutator]
  ext i j
  have hij := congrFun (congrFun h2 i) j
  change (conj p X * (conj p X * conj p Y - conj p Y * conj p X) -
    (conj p X * conj p Y - conj p Y * conj p X) * conj p X) i j = 0 at hij
  rw [commutator_apply_of_mem_offDiagZero hXd, commutator_apply_of_mem_offDiagZero hXd,
    ← mul_assoc, ← sq] at hij
  rw [commutator_apply_of_mem_offDiagZero hXd, Matrix.zero_apply]
  rcases mul_eq_zero.mp hij with h | h
  · rw [pow_eq_zero_iff two_ne_zero] at h
    rw [h, zero_mul]
  · rw [h, mul_zero]

variable {hGp} in
include hp in
/-- An element of the Lie algebra of `G` whose commutators with the torus Lie algebra lie in the
torus Lie algebra belongs to the torus Lie algebra, when the torus is its own centralizer. -/
theorem mem_of_commutator_mem (hSconn : IsConnected (S : Set (GL (Fin n) ℂ)))
    (hcent : G ⊓ Subgroup.centralizer (S : Set (GL (Fin n) ℂ)) = S) {Y : Mat}
    (hY : Y ∈ lieAlgebra G hGp) (h : ∀ X ∈ lieAlgebra S hSp, X * Y - Y * X ∈ lieAlgebra S hSp) :
    Y ∈ lieAlgebra S hSp := by
  have hc : ∀ X ∈ lieAlgebra S hSp, Commute X Y := by
    intro X hX
    have h2 := commute_of_mem hSp hp hX (h X hX)
    exact sub_eq_zero.mp (commutator_eq_zero_of_commutator_commutator hSp hp hX
      (sub_eq_zero.mpr h2.eq))
  rw [mem_lieAlgebra_iff]
  intro t
  rw [← hcent]
  refine ⟨mem_lieAlgebra_iff.mp hY t, Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩
  have := commute_of_forall_commute_expUnit (H := S) (hH := hSp) hSconn
    (B := expUnit Mat (t • Y)) (fun X hX => Units.ext (by
      simp only [Units.val_mul, coe_expUnit]
      exact ((hc X hX).smul_right t).exp.eq)) hs
  exact this.eq

include hp in
/-- The Lie algebra of the torus, viewed inside the Lie algebra of `G`, is a Cartan subalgebra. -/
theorem isCartanSubalgebra_torus (hSconn : IsConnected (S : Set (GL (Fin n) ℂ)))
    (hcent : G ⊓ Subgroup.centralizer (S : Set (GL (Fin n) ℂ)) = S) (hSG : S ≤ G) :
    ((lieAlgebra S hSp).comap (lieAlgebra G hGp).incl).IsCartanSubalgebra := by
  constructor
  · have : IsLieAbelian ((lieAlgebra S hSp).comap (lieAlgebra G hGp).incl) :=
      ⟨fun x y => Subtype.ext (Subtype.ext (sub_eq_zero.mpr (commute_of_mem hSp hp x.2 y.2).eq))⟩
    infer_instance
  · refine le_antisymm (fun Y hY => ?_) (LieSubalgebra.le_normalizer _)
    refine mem_of_commutator_mem hSp hp hSconn hcent Y.2 (fun X hX => ?_)
    exact (LieSubalgebra.mem_normalizer_iff' _ Y).mp hY ⟨X, lieAlgebra_mono (hH := hSp) hGp hSG hX⟩ hX

end Torus

/-! ### Automorphisms of Lie algebras -/

/-- Conjugation of matrices as a linear map. -/
noncomputable def conjLinear (u : GL (Fin n) ℂ) : Mat →ₗ[ℂ] Mat where
  toFun := conj u
  map_add' := conj_add u
  map_smul' := conj_smul u

theorem conj_mul_left (u v : GL (Fin n) ℂ) (X : Mat) : conj (u * v) X = conj u (conj v X) := by
  simp only [conj, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem commute_of_conj_eq {u : GL (Fin n) ℂ} {X : Mat} (h : conj u X = X) :
    Commute (u : Mat) X := by
  have h2 := congrArg (· * (u : Mat)) h
  simp only [conj, mul_assoc, Units.inv_mul, mul_one] at h2
  exact h2

/-- Conjugation by an element normalizing `G`, as an automorphism of the Lie algebra of `G`. -/
noncomputable def conjLieEquiv {G : Subgroup (GL (Fin n) ℂ)} (hGp : IsPolynomiallyDefined G)
    (g : GL (Fin n) ℂ) (hg : ∀ y : GL (Fin n) ℂ, g * y * g⁻¹ ∈ G ↔ y ∈ G) :
    lieAlgebra G hGp ≃ₗ⁅ℂ⁆ lieAlgebra G hGp where
  toFun X := ⟨conj g X, conj_mem_lieAlgebra (fun y hy => (hg y).mpr hy) X.2⟩
  invFun X := ⟨conj g⁻¹ X, conj_mem_lieAlgebra (fun y hy => by
      have e : g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y := by group
      exact (hg _).mp (by rw [e]; exact hy)) X.2⟩
  map_add' X Y := Subtype.ext (conj_add g X Y)
  map_smul' c X := Subtype.ext (conj_smul g c X)
  map_lie' {X Y} := Subtype.ext (conj_commutator g X Y)
  left_inv X := Subtype.ext (conj_inv_conj g X)
  right_inv X := Subtype.ext (conj_conj_inv g X)

section Derived

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem apply_mem_derivedSeries_one (e : L ≃ₗ⁅R⁆ L) {x : L} (hx : x ∈ derivedSeries R L 1) :
    e x ∈ derivedSeries R L 1 :=
  LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1 (LieIdeal.mem_map hx)

/-- The restriction of a Lie algebra automorphism to the derived ideal. -/
def derivedRestrict (e : L ≃ₗ⁅R⁆ L) : derivedSeries R L 1 ≃ₗ⁅R⁆ derivedSeries R L 1 where
  toFun x := ⟨e x, apply_mem_derivedSeries_one e x.2⟩
  invFun x := ⟨e.symm x, apply_mem_derivedSeries_one e.symm x.2⟩
  map_add' x y := Subtype.ext (e.toLieHom.map_add x y)
  map_smul' c x := Subtype.ext (e.toLieHom.map_smul c x)
  map_lie' {x y} := Subtype.ext (e.toLieHom.map_lie x y)
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)

end Derived

/-! ### The main theorem -/

open Langlands.Algebra (isKilling_centerQuotient isKilling_derived_of_radical_eq_center
  isCompl_center_derived_of_radical_eq_center)
open Langlands.Algebra.HarishChandra (derivedCartan derivedCartan_isCartan
  cartanRootDecomposition)

/-- Conrad's Corollary 1.5.3 for complex matrix groups: an element normalizing `G` and
centralizing the maximal torus `S` acts on `G` as conjugation by an element of `S`. -/
theorem exists_mem_conj_eq {G S : Subgroup (GL (Fin n) ℂ)} (hGp : IsPolynomiallyDefined G)
    (hGconn : IsConnected (G : Set (GL (Fin n) ℂ)))
    (hunip : ∀ N : Subgroup G, N.Normal →
      (∀ y ∈ N, IsNilpotent ((y : GL (Fin n) ℂ).val - 1)) → N = ⊥)
    (hSG : S ≤ G) (hSconn : IsConnected (S : Set (GL (Fin n) ℂ))) {p : GL (Fin n) ℂ}
    (hp : ∀ s ∈ S, ∃ d : Fin n → ℂ,
      ((p * s * p⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d)
    (hcent : G ⊓ Subgroup.centralizer (S : Set (GL (Fin n) ℂ)) = S) {g : GL (Fin n) ℂ}
    (hg : ∀ y : GL (Fin n) ℂ, g * y * g⁻¹ ∈ G ↔ y ∈ G) (hgS : ∀ s ∈ S, g * s = s * g) :
    ∃ t ∈ S, ∀ y ∈ G, g * y * g⁻¹ = t * y * t⁻¹ := by
  classical
  have hSp : IsPolynomiallyDefined S := by
    have := isPolynomiallyDefined_inf_centralizer hGp (S : Set (GL (Fin n) ℂ))
    rwa [hcent] at this
  let L := lieAlgebra G hGp
  have : HasCentralRadical ℂ L := MatrixGroupLieAlgebra.hasCentralRadical hGconn hunip
  let H : LieSubalgebra ℂ L := (lieAlgebra S hSp).comap L.incl
  have hHC : H.IsCartanSubalgebra := isCartanSubalgebra_torus hGp hSp hp hSconn hcent hSG
  have hg𝔰 : ∀ X ∈ lieAlgebra S hSp, Commute (g : Mat) X := fun X hX =>
    commute_of_commute_subgroup (fun k hk => by
      have := congrArg Units.val (hgS k hk)
      rwa [Units.val_mul, Units.val_mul] at this) hX
  let A : L ≃ₗ⁅ℂ⁆ L := conjLieEquiv hGp g hg
  have hAH : ∀ h : H, A (h : L) = (h : L) := fun h =>
    Subtype.ext (conj_eq_self_of_commute (hg𝔰 _ h.2))
  have hZH : ∀ {z : L}, z ∈ center ℂ L → z ∈ H := fun {z} hz => by
    rw [← hHC.self_normalizing, H.mem_normalizer_iff']
    exact fun y _ => hz y ▸ H.zero_mem
  -- the derived ideal, its Cartan subalgebra and the root data
  have hr := HasCentralRadical.radical_eq_center (R := ℂ) (L := L)
  have : IsKilling ℂ (L ⧸ center ℂ L) := isKilling_centerQuotient hr
  let D := derivedSeries ℂ L 1
  have : IsKilling ℂ D := isKilling_derived_of_radical_eq_center hr
  let J := derivedCartan H
  have : J.IsCartanSubalgebra := derivedCartan_isCartan H
  have : HasTrivialRadical ℂ D := (hasTrivialRadical_iff_isKilling ℂ D).mpr inferInstance
  have : HasCentralRadical ℂ D := hasCentralRadical_of_radical_le ℂ D (by
    rw [(hasTrivialRadical_iff ℂ D).mp (inferInstance : HasTrivialRadical ℂ D)]
    exact bot_le)
  have hR := cartanRootDecomposition J
  obtain ⟨r, ⟨c⟩⟩ := hR.exists_weightBasis
  obtain ⟨b⟩ := (IsKilling.rootSystem J).nonempty_base
  let AD : D ≃ₗ⁅ℂ⁆ D := derivedRestrict A
  have hAD : ∀ h : J, AD (h : D) = (h : D) := fun h =>
    Subtype.ext (hAH ⟨((h : D) : L), h.2⟩)
  -- the torus element
  let h₀ : J := c.automorphismRootLog AD b
  let H0 : Mat := (((h₀ : D) : L) : Mat)
  have hH0 : H0 ∈ lieAlgebra S hSp := h₀.2
  let t := expUnit Mat H0
  have htS : t ∈ S := expUnit_mem hH0
  have hconj_t : ∀ X ∈ lieAlgebra S hSp, conj t X = X := fun X hX =>
    conj_eq_self_of_commute (by
      rw [coe_expUnit]
      exact (commute_of_mem hSp hp hH0 hX).exp_left)
  -- `g` and `t` act in the same way on the derived ideal
  have hD : ∀ d : D, conj g ((d : L) : Mat) = conj t ((d : L) : Mat) := by
    intro d
    have hd : d ∈ ⨆ χ : Weight ℂ J D, genWeightSpace D χ := by
      rw [iSup_genWeightSpace_eq_top' ℂ J D]
      exact LieSubmodule.mem_top d
    refine LieSubmodule.iSup_induction (fun χ : Weight ℂ J D => genWeightSpace D χ)
      (motive := fun d : D => conj g ((d : L) : Mat) = conj t ((d : L) : Mat)) hd ?_ ?_ ?_
    · intro χ v hv
      show conj g ((v : L) : Mat) = conj t ((v : L) : Mat)
      by_cases hχ : χ.IsZero
      · have hχ0 : (χ : J → ℂ) = 0 := hχ
        have h0 : v ∈ rootSpace J (0 : J → ℂ) := by
          rw [← hχ0]
          exact hv
        rw [rootSpace_zero_eq ℂ D J] at h0
        have hvS : ((v : L) : Mat) ∈ lieAlgebra S hSp := h0
        rw [conj_eq_self_of_commute (hg𝔰 _ hvS), hconj_t _ hvS]
      · let i : J.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
        have h1 : AD v = c.automorphismRootScalar AD i • v :=
          c.apply_rootSpace_of_fixes AD hR hAD i hv
        have h2 : Complex.exp (χ h₀) = c.automorphismRootScalar AD i :=
          c.exp_root_automorphismRootLog AD hR hAD b i
        have h3 : ⁅(h₀ : D), v⁆ = χ h₀ • v := IsKilling.lie_eq_smul_of_mem_rootSpace hv h₀
        have hV : H0 * ((v : L) : Mat) - ((v : L) : Mat) * H0 = χ h₀ • ((v : L) : Mat) :=
          congrArg (fun w : D => ((w : L) : Mat)) h3
        have hgV : conj g ((v : L) : Mat) = c.automorphismRootScalar AD i • ((v : L) : Mat) :=
          congrArg (fun w : D => ((w : L) : Mat)) h1
        rw [hgV, conj_expUnit_of_commutator hV, h2]
    · show conj g ((((0 : D) : L)) : Mat) = conj t ((((0 : D) : L)) : Mat)
      simp [conj]
    · intro v w hv hw
      show conj g (((v : L) : Mat) + ((w : L) : Mat)) = conj t (((v : L) : Mat) + ((w : L) : Mat))
      rw [conj_add, conj_add, hv, hw]
  -- hence on the whole Lie algebra
  have hL : ∀ x : L, conj g (x : Mat) = conj t (x : Mat) := by
    intro x
    have hx : x ∈ (⊤ : Submodule ℂ L) := Submodule.mem_top
    rw [← (isCompl_center_derived_of_radical_eq_center hr).sup_eq_top] at hx
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
    have hzS : (z : Mat) ∈ lieAlgebra S hSp := hZH hz
    show conj g ((z : Mat) + (d : Mat)) = conj t ((z : Mat) + (d : Mat))
    rw [conj_add, conj_add, conj_eq_self_of_commute (hg𝔰 _ hzS), hconj_t _ hzS]
    exact congrArg _ (hD ⟨d, hd⟩)
  -- so `t⁻¹ * g` centralizes `G`
  have hB : ∀ X ∈ lieAlgebra G hGp, Commute (expUnit Mat X) (t⁻¹ * g) := by
    intro X hX
    have hc : Commute ((t⁻¹ * g : GL (Fin n) ℂ) : Mat) X := by
      refine commute_of_conj_eq ?_
      rw [conj_mul_left, show conj g X = conj t X from hL ⟨X, hX⟩, conj_inv_conj]
    refine Units.ext ?_
    simp only [Units.val_mul, coe_expUnit]
    exact hc.symm.exp_left.eq
  refine ⟨t, htS, fun y hy => ?_⟩
  have e := (commute_of_forall_commute_expUnit (H := G) (hH := hGp) hGconn hB hy).eq
  calc g * y * g⁻¹ = t * (t⁻¹ * g * y) * g⁻¹ := by group
    _ = t * (y * (t⁻¹ * g)) * g⁻¹ := by rw [e]
    _ = t * y * t⁻¹ := by group

end MatrixTorusFixingInner

/-- Proof of `MatrixTorusFixingInnerStatement`. -/
theorem matrixTorusFixingInner : MatrixTorusFixingInnerStatement :=
  fun _ _ _ hGp hGconn hunip hSG hSconn ⟨_, hp⟩ hcent _ hg hgS =>
    MatrixTorusFixingInner.exists_mem_conj_eq hGp hGconn hunip hSG hSconn hp hcent hg hgS

end Langlands.Group

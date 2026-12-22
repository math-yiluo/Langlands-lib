import Langlands.Endoscopy.EllipticSL2.RootBoundary
import Langlands.Endoscopy.EllipticSL2.InvariantCoordinates
import Langlands.Endoscopy.TransferFactor.SimplyConnectedInvariant

/-! # The Langlands–Shelstad splitting cocycle in elliptic SL₂ coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus TwistedConjugacy Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  {d : F} [Fact (¬ IsSquare d)]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "S" => SpecialLinear.groupScheme (Fin 2) A
local notation "ch" => ellipticChoice F d
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)
local notation "T" => AlgebraicFundamentalGroup.Choice.scTorus (ch)
local notation "hSL" => SpecialLinear.isSimplyConnected (Fin 2) F
local notation "pushH" => torusH1Map F K (AlgebraicFundamentalGroup.Choice.scToTorus (ch))
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

local instance coverAffine : IsAffineHom (C).X.hom :=
  (ch).isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom

local instance coverSmooth : Smooth (C).X.hom :=
  (ch).isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth

/-- Matrix coordinates on the geometric points of the derived cover. -/
def coverMatrix (D : F) [Fact (¬ IsSquare D)] (L : Type) [Field L] [Algebra F L] :
    affinePoints (ellipticChoice F D).cover (CommAlgCat.of F L) →* SL(2, L) :=
  (SpecialLinear.affinePointsEquiv (Fin 2) A (CommAlgCat.of F L)).toMonoidHom.comp
    (coverPoints F L (ellipticChoice F D))

omit [CharZero F] in
private theorem point_inv {G H : GroupScheme (Spec A)} (e : G ≅ H) (x : affinePoints H R) :
    affinePointsTarget G e.hom R (affinePointsTarget H e.inv R x) = x := by
  change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
  rw [Category.assoc]
  exact (congrArg (fun b : H ⟶ H => x ≫ b.hom.hom) e.inv_hom_id).trans (Category.comp_id x)

omit [CharZero F] in
private theorem target_galois {G H : GroupScheme (Spec A)} (f : G ⟶ H)
    (σ : K ≃ₐ[F] K) (x : affinePoints G R) :
    affinePointsTarget G f R (σ • x) = σ • affinePointsTarget G f R x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

theorem coverMatrix_injective : Function.Injective (coverMatrix d K) := by
  let := isIso_derivedProjection F (ch) (hSL)
  let e := asIso ((ch).covering ≫ (ch).derivedInclusion)
  have hi : Function.Injective (coverPoints F K (ch)) :=
    Function.LeftInverse.injective (g := affinePointsTarget (S) e.inv R)
      (fun x => point_inv e.symm x)
  exact (SpecialLinear.affinePointsEquiv (Fin 2) A R).injective.comp hi

theorem coverMatrix_smul (σ : K ≃ₐ[F] K) (x : affinePoints (C) R) :
    coverMatrix d K (σ • x) = Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom
      (coverMatrix d K x) := by
  unfold coverMatrix coverPoints
  rw [MonoidHom.comp_apply, target_galois]
  exact matrix_smul σ _

variable [CharZero K] [IsSepClosure F K] (τ : Extension d →ₐ[F] K)

/-- Lift the explicit boundary cocycle to the preimage torus, retaining its matrix
at every Galois element and its prescribed cohomology class downstairs. -/
theorem exists_splitting_lift (r : Fˣ) :
    ∃ (w : Cocycle (K ≃ₐ[F] K) (affinePoints (T).toGrp R)) (hw : IsLocallyConstant w.val),
      pushH (lcClass w hw) = splittingBoundaryClass τ r ∧
      ∀ σ, coverMatrix d K (scTorusPoints F K (ch) (w.val σ)) = splittingMatrix τ r σ := by
  let e := scProjectionIso F (ch) (hSL)
  let f := affinePointsTarget (ch).torus.toGrp e.inv R
  let z := splittingBoundaryCocycle τ r
  have hz : IsLocallyConstant z.val :=
    quadraticBoundaryCocycle_lc F (Extension d) K (deg) τ (splittingUnit d r)
  let w := mapCocycle f (target_galois _) z
  let p := affinePointsTarget (T).toGrp (CommGroupScheme.groupHom (ch).scToTorus) R
  have hw (σ : K ≃ₐ[F] K) : p (w.val σ) = z.val σ := point_inv e (z.val σ)
  refine ⟨w, hz.comp f, ?_, fun σ => ?_⟩
  · have he : mapCocycle p (target_galois _) w = z := Subtype.ext (funext hw)
    exact Subtype.ext (congrArg (Quotient.mk _) he)
  · have hm : coverPoints F K (ch) (scTorusPoints F K (ch) (w.val σ)) =
        torusPoints F K (ch) (z.val σ) :=
      (scTorusPoints_square F K (ch) _).symm.trans (congrArg _ (hw σ))
    unfold coverMatrix
    rw [MonoidHom.comp_apply, hm]
    exact splittingBoundaryCocycle_matrix τ r σ

local notation "u" => τ ω
local notation "hu" => eval_omega_ne_zero τ
local notation "g" => eigenbasis (u) (hu)
local notation "Y" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

omit [CharZero F] [IsSepClosure F K] in
private theorem galois_basis (σ : K ≃ₐ[F] K) :
    Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) =
      eigenbasis (σ (u)) ((map_ne_zero_iff _ σ.injective).mpr (hu)) := by
  apply Subtype.ext
  change (g).val.map σ = _
  ext i k
  fin_cases i <;> fin_cases k <;> simp [eigenbasis, map_ofNat]

omit [CharZero F] [IsSepClosure F K] in
private theorem tits_descent (t : Fˣ) (σ : K ≃ₐ[F] K) (hs : σ (u) ≠ u) :
    let ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
    let v := 2 * (u) * algebraMap F K t
    (g)⁻¹ * Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) =
      tits (algebraMap F K t) ht * diag2 v (mul_ne_zero (mul_ne_zero (by norm_num) (hu)) ht) := by
  intro ht v
  have hn : σ (u) = -(u) := by
    have hsq : σ (u) ^ 2 = (u) ^ 2 := by rw [← map_pow, eval_omega_sq, σ.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hs
  have hg : Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) =
      eigenbasis (-(u)) (neg_ne_zero.mpr (hu)) := by
    rw [galois_basis]
    congr 1
  rw [hg, eigenbasis_descent]
  apply Subtype.ext
  rw [coe_mul, diag2_coe']
  ext i k
  fin_cases i <;> fin_cases k <;> simp [v, tits, ht, mul_comm, mul_left_comm]
  rw [Algebra.smul_def]
  field_simp

section Coordinates

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {U : CommGroupScheme (Spec (CommRingCat.of F))} (incl : U.toGrp ⟶ G)
  (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))
  (s t : Fˣ) (pin : GaloisPinningData F K G) (h : affinePoints G (CommAlgCat.of F K))
  (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
  (aSc : splitCharacters F K U → Kˣ)

local notation "b" => basePoints F K G
local notation "j" => affinePointsTarget (CommGroupScheme.toGrp U) incl R

/-- Coordinates of a pinning with diagonal torus and upper root vector of scale `t`.
The conjugating isomorphism uses the ordered eigenbasis of the multiplication torus. -/
structure IsUpperPinning : Prop where
  conjugating : IsConjugatingIso pin incl h e
  basis : M h = g
  diagonal : ∀ v : Kˣ, ∃ y : Y ⟶ pin.toSplitPinning.torus.toGrp.X,
    M (b (y ≫ pin.toSplitPinning.inclusion.hom.hom)) = diag2 (v : K) v.ne_zero
  reflection : ∃ (w : pin.toSplitPinning.rootDatum.weylGroup)
      (n : Y ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X),
    IsTitsElement pin.toSplitPinning w n ∧ M (b n) = tits (algebraMap F K t)
      ((map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero)

/-- The inversion-set product in the eigenbasis for the positive datum `2s√d`. -/
def HasSplittingCoordinates : Prop :=
  ∀ σ : K ≃ₐ[F] K, M (j (splittingTorusPart («T» := U) pin aSc e σ)) * (g) =
    (g) * if σ (u) = u then 1 else diag2 (2 * u * algebraMap F K s)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hu))
        ((map_ne_zero_iff _ (algebraMap F K).injective).mpr s.ne_zero))

omit [CharZero F] [IsSepClosure F K] in
/-- The two descent cosets and the inversion-set product recover the full
Langlands–Shelstad splitting cocycle. -/
theorem isSplittingCocycle_of_coordinates (hi : Function.Injective M)
    (hM : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints G R),
      M (σ • x) = Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (M x))
    (hp : IsUpperPinning τ incl M t pin h e) (ha : HasSplittingCoordinates τ incl M s pin e aSc)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp R))
    (hm : ∀ σ, M (j (z.val σ)) = splittingMatrix τ (s * t) σ) :
    IsSplittingCocycle pin incl aSc z := by
  refine ⟨h, e, hp.conjugating, fun σ => ?_⟩
  have ha' := ha σ
  have hm' := hm σ
  unfold splittingMatrix at hm'
  dsimp only at hm'
  by_cases hs : σ (u) = u
  · obtain ⟨y, hy⟩ := hp.diagonal 1
    have hy' : M (b (y ≫ pin.toSplitPinning.inclusion.hom.hom)) = 1 := by
      rw [hy]
      apply Subtype.ext
      rw [diag2_coe']
      ext i k
      fin_cases i <;> fin_cases k <;> simp
    refine ⟨1, 1, y, ⟨[], [], rfl, fun _ _ => Nat.zero_le _, .nil, rfl⟩, hi ?_, hi ?_⟩
    · have hg : Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) = g := by
        rw [galois_basis]
        congr 1
      rw [map_mul, map_inv, hM, hp.basis, hg, inv_mul_cancel, map_mul,
        map_one, map_one, hy', one_mul]
    · rw [map_mul, map_mul, map_mul, map_inv, hM, hp.basis, map_one, map_one,
        mul_one, ha', ite_eq_left hs, hm', ite_eq_left hs]
  · obtain ⟨w, n, hn, hn'⟩ := hp.reflection
    have ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
    let v := Units.mk0 (2 * u * algebraMap F K t)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hu)) ht)
    obtain ⟨y, hy⟩ := hp.diagonal v
    refine ⟨w, n, y, hn, hi ?_, hi ?_⟩
    · rw [map_mul, map_inv, hM, hp.basis, map_mul, hn', hy]
      exact tits_descent τ t σ hs
    · rw [map_mul, map_mul, map_mul, map_inv, hM, hp.basis, hn', ha',
        ite_eq_right hs, hm', ite_eq_right hs, mul_assoc (g) (diag2 _ _) (tits _ _),
        diag2_mul_tits_scale (2 * u) (algebraMap F K s) (algebraMap F K t)
          (mul_ne_zero (by norm_num) (hu))
          ((map_ne_zero_iff _ (algebraMap F K).injective).mpr s.ne_zero) ht]
      congr 4
      rw [Units.val_mul, map_mul]

end Coordinates

/-- The splitting invariant on the preimage torus projects to the norm boundary of `4dst`
for the ordered eigenbasis, diagonal torus and scaled upper pinning. -/
theorem exists_splittingInvariant_of_coordinates (s t : Fˣ)
    (pin : GaloisPinningData F K (C)) (h : affinePoints (C) R)
    (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj (T))
    (aSc : splitCharacters F K (T) → Kˣ)
    (hp : IsUpperPinning τ (ch).scInclusion (coverMatrix d K) t pin h e)
    (ha : HasSplittingCoordinates τ (ch).scInclusion (coverMatrix d K) s pin e aSc) :
    ∃ x : TorusH1 F K (T), IsSplittingInvariant pin (ch).scInclusion aSc x ∧
      pushH x = splittingBoundaryClass τ (s * t) := by
  obtain ⟨z, hz, hx, hm⟩ := exists_splitting_lift τ (s * t)
  exact ⟨_, ⟨z, hz, isSplittingCocycle_of_coordinates τ _ _ s t pin h e aSc
    coverMatrix_injective coverMatrix_smul hp ha z hm, rfl⟩, hx⟩

end Langlands.Endoscopy.EllipticSL2

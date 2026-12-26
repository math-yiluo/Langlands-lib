import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.Endoscopy.Weighted.FacetFrobeniusConjugate
import Langlands.Endoscopy.Weighted.FacetTwistPeriod
import Langlands.Endoscopy.Weighted.FacetFrobeniusPoints
import Langlands.Endoscopy.Weighted.FacetFrobeniusFinitePoints
import Langlands.Endoscopy.Weighted.FacetTwistedGaloisDescent
import Langlands.Endoscopy.Weighted.FacetFrobeniusFormLie
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Proof of the existence of Frobenius forms of geometric cyclic gradings -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {k : Type r} [Field k] [Finite k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

section Frobenius

/-- The arithmetic Frobenius acting on points with values in the algebraic closure. -/
abbrev frobAut (G : GroupScheme (Spec (CommRingCat.of k))) :
    MulAut (G.affinePoints (CommAlgCat.of k kbar)) :=
  MulDistribMulAction.toMulAut (kbar ≃ₐ[k] kbar) _ (arithmeticFrobenius k)

theorem frobAut_apply (G : GroupScheme (Spec (CommRingCat.of k)))
    (y : G.affinePoints (CommAlgCat.of k kbar)) :
    frobAut G y = GaloisPoint.conjugate k kbar G (arithmeticFrobenius k) y := rfl

theorem frobAut_inv_apply (G : GroupScheme (Spec (CommRingCat.of k)))
    (y : G.affinePoints (CommAlgCat.of k kbar)) :
    (frobAut G)⁻¹ y = GaloisPoint.conjugate k kbar G (arithmeticFrobenius k)⁻¹ y := rfl

theorem frobAut_pow_apply (G : GroupScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (y : G.affinePoints (CommAlgCat.of k kbar)) :
    (frobAut G ^ m) y = (arithmeticFrobenius k ^ m) • y := by
  rw [← map_pow]
  rfl

theorem frobAut_pow_inv_apply (G : GroupScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (y : G.affinePoints (CommAlgCat.of k kbar)) :
    (frobAut G ^ m)⁻¹ y = (arithmeticFrobenius k ^ m)⁻¹ • y := by
  rw [← map_pow, ← map_inv]
  rfl

/-- A positive power of the arithmetic Frobenius fixes a finite intermediate field. -/
theorem mem_of_frobenius_pow {K : IntermediateField k kbar} [FiniteDimensional k K] {r : kbar}
    (hr : (arithmeticFrobenius k ^ Module.finrank k K) r = r) : r ∈ K := by
  classical
  let := Fintype.ofFinite k
  have : Finite K := Module.finite_of_finite k
  let := Fintype.ofFinite K
  have hr' : r ^ Fintype.card K = r := by
    rw [Module.card_eq_pow_finrank (K := k), ← Nat.card_eq_fintype_card,
      ← arithmeticFrobenius_pow_apply]
    exact hr
  by_contra hn
  let Z : Finset kbar := insert r (Finset.univ.image (algebraMap K kbar))
  have hcard : Z.card = Fintype.card K + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (algebraMap K kbar).injective,
      Finset.card_univ]
    intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
    exact hn (ha ▸ a.property)
  have hp : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial kbar) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero kbar Fintype.one_lt_card
  have hdeg : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial kbar).natDegree =
      Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq kbar Fintype.one_lt_card
  have hZ : Z.val ⊆ (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial kbar).roots := by
    intro z hz
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hr'
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, FiniteField.pow_card]
  have := Polynomial.card_le_degree_of_subset_roots hZ
  omega

/-- Every degree is the degree of an intermediate field of the algebraic closure. -/
theorem exists_intermediateField_finrank {N : ℕ} (hN : 0 < N) :
    ∃ K : IntermediateField k kbar, FiniteDimensional k K ∧ Module.finrank k K = N := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : CharP k p := hp
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero N := ⟨hN.ne'⟩
  let := Fintype.ofFinite k
  let X := FiniteField.Extension k p N
  let f : X →ₐ[k] kbar := IsAlgClosed.lift
  have hX : Module.finrank k X = N := FiniteField.finrank_extension k p N
  refine ⟨f.fieldRange, ?_, ?_⟩
  · have : FiniteDimensional k X := Module.finite_of_finrank_pos (by rw [hX]; exact hN)
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField f).toLinearEquiv
  · exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm.trans hX

/-- An intermediate field of degree divisible by that of a finite intermediate field contains it. -/
theorem le_of_finrank_dvd {E K : IntermediateField k kbar} [FiniteDimensional k E]
    [FiniteDimensional k K] (h : Module.finrank k E ∣ Module.finrank k K) : E ≤ K := by
  intro r hr
  apply mem_of_frobenius_pow
  obtain ⟨m, hm⟩ := h
  have hE := arithmeticFrobenius_pow_finrank_mem_fixingSubgroup E
  rw [hm, pow_mul]
  have h1 : (arithmeticFrobenius k ^ Module.finrank k E) r = r :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hE r hr
  clear hm
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, h1, ih]

/-- The Frobenius of a finite extension of `k`. -/
def levelFrobenius (K : Type r) [Field K] [Algebra k K] [FiniteDimensional k K] : K ≃ₐ[k] K :=
  let := Fintype.ofFinite k
  have : Finite K := Module.finite_of_finite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k K

theorem levelFrobenius_pow_apply (K : Type r) [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra K (AlgebraicClosure k)]
    [IsScalarTower k K (AlgebraicClosure k)] (m : ℕ) (x : K) :
    (arithmeticFrobenius k ^ m) (algebraMap K (AlgebraicClosure k) x) =
      algebraMap K (AlgebraicClosure k) ((levelFrobenius (k := k) K ^ m) x) := by
  let := Fintype.ofFinite k
  have : Finite K := Module.finite_of_finite k
  rw [arithmeticFrobenius_pow_apply, AlgEquiv.coe_pow]
  change _ = algebraMap K (AlgebraicClosure k)
    ((((FiniteField.frobeniusAlgEquivOfAlgebraic k K) : K → K)^[m] x : K))
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card, map_pow]

theorem levelFrobenius_generates (K : Type r) [Field K] [Algebra k K] [FiniteDimensional k K] (σ : K ≃ₐ[k] K) : σ ∈ Subgroup.zpowers (levelFrobenius (k := k) K) := by
  let := Fintype.ofFinite k
  have : Finite K := Module.finite_of_finite k
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).surjective σ
  exact Subgroup.mem_zpowers_iff.mpr ⟨(n.val : ℤ), by rw [zpow_natCast]; exact hn⟩

theorem orderOf_levelFrobenius (K : Type r) [Field K] [Algebra k K] [FiniteDimensional k K] : orderOf (levelFrobenius (k := k) K) = Module.finrank k K := by
  let := Fintype.ofFinite k
  have : Finite K := Module.finite_of_finite k
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k K

end Frobenius

section BaseChangeInstances

variable {k : Type r} [Field k] {L : Type r} [Field L] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))}

local instance formAffineBaseChange [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

theorem baseChange_smooth [Smooth G.X.hom] :
    Smooth ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

theorem baseChange_locallyOfFiniteType [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

theorem baseChange_isReduced [Smooth G.X.hom] :
    IsReduced ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.left := by
  have := baseChange_smooth (L := L) (G := G)
  exact Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field L _
    ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom

theorem baseChange_isSeparated [IsAffineHom G.X.hom] :
    IsSeparated ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := inferInstance

/-- An automorphism over `L` acting trivially on points with values in an algebraically closed
extension is trivial. -/
theorem levelPointsAut_eq_one {Ω : Type r} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra L Ω]
    [IsScalarTower k L Ω] [IsAffineHom G.X.hom] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
    {f : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k L)).obj G)}
    (hf : levelPointsAut Ω f = 1) : f = 1 := by
  have := baseChange_isReduced (L := L) (G := G)
  have := baseChange_locallyOfFiniteType (L := L) (G := G)
  have := baseChange_isSeparated (L := L) (G := G)
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  apply levelPoints_injective Ω
  intro y
  rw [← levelPointsAut_apply, hf]
  exact (levelPoints_id Ω y).symm

end BaseChangeInstances

namespace GeometricGrading

variable {k : Type r} [Field k] [Finite k]
  {D : BasedDatum.{i,x,y}} {W R : Set D.I} {t : Transport R k} {v : ToralPoint D ℚ}
  {w : Words W} (Γ : GeometricGrading t v w)

/-- The twist `x ↦ ϑ (c x c⁻¹)` as an automorphism of the geometric points. -/
def twistMul : MulAut (Γ.S.G.affinePoints (CommAlgCat.of k (AlgebraicClosure k))) :=
  levelPointsAut (AlgebraicClosure k) (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist) * MulAut.conj Γ.conj

theorem twistMul_apply (y : Γ.S.G.affinePoints (CommAlgCat.of k (AlgebraicClosure k))) :
    Γ.twistMul y = Γ.twistPoints y := by
  rw [twistMul, MulAut.mul_apply, MulAut.conj_apply, levelPointsAut_apply]
  rfl

/-- Frobenius conjugates the pinned twist into itself up to an inner automorphism. -/
theorem frobAut_conj : ∃ z : Γ.S.G.affinePoints (CommAlgCat.of k (AlgebraicClosure k)),
    frobAut Γ.S.G * levelPointsAut (AlgebraicClosure k) (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist) * (frobAut Γ.S.G)⁻¹ =
      levelPointsAut (AlgebraicClosure k) (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist) * MulAut.conj z := by
  obtain ⟨z₀, hz₀⟩ := Γ.S.p.exists_descentConjugate_basedRootDatumAutLift (arithmeticFrobenius k)
    (Γ.S.split _) Γ.twist
  refine ⟨pointValue (AlgebraicClosure k) z₀, MulEquiv.ext fun y => ?_⟩
  have h := levelPoints_descentConjugate (AlgebraicClosure k) (L := AlgebraicClosure k)
    (arithmeticFrobenius k) (arithmeticFrobenius k) (fun _ => rfl) (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist).asIso.hom y
  rw [hz₀, levelPoints_comp, levelPoints_innerIso] at h
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply,
    levelPointsAut_apply, levelPointsAut_apply, frobAut_apply, frobAut_inv_apply, h]

/-- The twisted Frobenius agrees with a power of Frobenius after finitely many steps. -/
theorem exists_twist_period : ∃ n : ℕ, 0 < n ∧
    (Γ.twistMul * frobAut Γ.S.G) ^ n = frobAut Γ.S.G ^ n := by
  obtain ⟨z, hz⟩ := Γ.frobAut_conj
  have hϑ : IsOfFinOrder (levelPointsAut (AlgebraicClosure k)
      (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist)) :=
    (levelPointsAut (AlgebraicClosure k)).isOfFinOrder
      (Γ.S.p.toSplitPinning.basedRootDatumAutLift.isOfFinOrder Γ.twistOrder)
  exact TwistPeriod.exists_pow_eq_pow (frobAut Γ.S.G)
    (levelPointsAut (AlgebraicClosure k) (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist)) Γ.conj z hϑ hz
    (fun x => by
      obtain ⟨m, hm, h⟩ := exists_frobenius_pow_smul_eq Γ.S.G x
      exact ⟨m, hm, by rw [frobAut_pow_apply]; exact h⟩)
    (fun m hm => (finite_setOf_frobenius_pow_smul_eq Γ.S.G hm).subset fun x hx => by
      change (frobAut Γ.S.G ^ m) x = x at hx
      rw [frobAut_pow_apply] at hx
      exact hx)

/-- The twist is defined over a finite intermediate field. -/
theorem exists_level_twist : ∃ (E : IntermediateField k (AlgebraicClosure k))
    (_ : FiniteDimensional k E)
    (φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj Γ.S.G ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj Γ.S.G),
    ∀ y, levelPoints (AlgebraicClosure k) φ.hom y = Γ.twistMul y := by
  obtain ⟨c₀, hc₀⟩ := exists_pointValue_eq (AlgebraicClosure k) Γ.conj
  obtain ⟨Dm⟩ := Descent.FiniteStage.nonempty_isoModel k (AlgebraicClosure k)
    (((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G).innerIso c₀ ≪≫
      (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist).asIso)
  refine ⟨Dm.fieldOfDefinition.1, Dm.fieldOfDefinition.2, Dm.iso, fun y => ?_⟩
  rw [levelPoints_isoModel Dm y, Iso.trans_hom, levelPoints_comp, levelPoints_innerIso, hc₀,
    twistMul, MulAut.mul_apply, MulAut.conj_apply, levelPointsAut_apply]

theorem frobAut_pow_apply' (G : GroupScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (y : G.affinePoints (CommAlgCat.of k (AlgebraicClosure k))) :
    (frobAut G ^ m) y = GaloisPoint.conjugate k (AlgebraicClosure k) G (arithmeticFrobenius k ^ m) y := by
  rw [frobAut_pow_apply]
  rfl

theorem frobAut_pow_inv_apply' (G : GroupScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (y : G.affinePoints (CommAlgCat.of k (AlgebraicClosure k))) :
    (frobAut G ^ m)⁻¹ y =
      GaloisPoint.conjugate k (AlgebraicClosure k) G (arithmeticFrobenius k ^ m)⁻¹ y := by
  rw [frobAut_pow_inv_apply]
  rfl

set_option maxHeartbeats 100000 in
theorem levelPointsAut_galoisAutAction (K : Type r) [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    [FiniteDimensional k K]
    (α : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G))
    (hα : ∀ y, levelPoints (AlgebraicClosure k) α.asIso.hom y = Γ.twistMul y) (m : ℕ) :
    levelPointsAut (AlgebraicClosure k) (galoisAutAction (levelFrobenius (k := k) K ^ m) α) =
      frobAut Γ.S.G ^ m * Γ.twistMul * (frobAut Γ.S.G ^ m)⁻¹ := MulEquiv.ext fun y => by
  rw [levelPointsAut_apply, galoisAutAction_hom,
    levelPoints_descentConjugate (AlgebraicClosure k) (levelFrobenius (k := k) K ^ m)
      (arithmeticFrobenius k ^ m) (levelFrobenius_pow_apply (k := k) K m),
    MulAut.mul_apply, MulAut.mul_apply, frobAut_pow_apply', frobAut_pow_inv_apply', hα]

/-- Points of a power of the pair `(α, γ)` in the semidirect product. -/
theorem levelPointsAut_semidirect_pow (K : Type r) [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    [FiniteDimensional k K]
    (α : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G))
    (hα : ∀ y, levelPoints (AlgebraicClosure k) α.asIso.hom y = Γ.twistMul y) (m : ℕ) :
    levelPointsAut (AlgebraicClosure k)
        ((SemidirectProduct.mk α (levelFrobenius (k := k) K) :
          CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G)
            ⋊[galoisAutAction] (K ≃ₐ[k] K)) ^ m).left =
      (Γ.twistMul * frobAut Γ.S.G) ^ m * (frobAut Γ.S.G ^ m)⁻¹ := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, inv_one, mul_one, SemidirectProduct.one_left, map_one]
  | succ m ih =>
    rw [semidirect_pow_succ_left, map_mul, ih, Γ.levelPointsAut_galoisAutAction K α hα m, pow_succ (Γ.twistMul * frobAut Γ.S.G) m,
      pow_succ (frobAut Γ.S.G) m]
    generalize (Γ.twistMul * frobAut Γ.S.G) ^ m = A
    group

/-- The frobenius clause of a form, for an isomorphism of base changes. -/
def FrobeniusClause {G : GroupScheme (Spec (CommRingCat.of k))}
    (ψ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G) : Prop :=
  ∀ x : GeometricLie.Points (AlgebraicClosure k) G,
    Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
        ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)).symm
          (arithmeticFrobenius k • x) ≫ ψ.hom.hom.hom) =
      Γ.twistPoints (arithmeticFrobenius k •
        Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)).symm x ≫
            ψ.hom.hom.hom))

/-- A finite level carrying the twist, of degree divisible by a period of the twisted
Frobenius, yields a form with the twisted Frobenius. -/
theorem exists_frobeniusIso_of_level (K : Type r) [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    [FiniteDimensional k K] {n : ℕ}
    (hT : (Γ.twistMul * frobAut Γ.S.G) ^ n = frobAut Γ.S.G ^ n)
    (hdvd : n ∣ Module.finrank k K)
    (φK : (GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G)
    (hφK : ∀ y, levelPoints (AlgebraicClosure k) φK.hom y = Γ.twistMul y) :
    ∃ (G : GroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom G.X.hom)
      (ψ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G ≅
        (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G),
      Γ.FrobeniusClause ψ := by
  have : Finite K := Module.finite_of_finite k
  let := Fintype.ofFinite k
  let α : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G) :=
    CategoryTheory.Aut.of φK
  have hN : (SemidirectProduct.mk α (levelFrobenius (k := k) K) :
      CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj Γ.S.G)
        ⋊[galoisAutAction] (K ≃ₐ[k] K)) ^ Module.finrank k K = 1 := by
    apply SemidirectProduct.ext
    · have h := Γ.levelPointsAut_semidirect_pow K α hφK (Module.finrank k K)
      obtain ⟨e, he⟩ := hdvd
      have hR : (Γ.twistMul * frobAut Γ.S.G) ^ Module.finrank k K *
          (frobAut Γ.S.G ^ Module.finrank k K)⁻¹ = 1 := by
        rw [he, pow_mul, hT, ← pow_mul, mul_inv_cancel]
      rw [hR] at h
      rw [SemidirectProduct.one_left]
      exact levelPointsAut_eq_one h
    · rw [SemidirectProduct.one_right, ← SemidirectProduct.rightHom_eq_right, map_pow,
        SemidirectProduct.rightHom_eq_right, ← orderOf_levelFrobenius (k := k) K, pow_orderOf_eq_one]
  obtain ⟨G, hG, s, hs⟩ := exists_twistedForm Γ.S.G (levelFrobenius (k := k) K)
    (levelFrobenius_generates (k := k) K) α
    (orderOf_dvd_of_pow_eq_one (by rw [orderOf_levelFrobenius]; exact hN))
  obtain ⟨ψ, hψ⟩ := exists_levelPoints_extend (Ω := AlgebraicClosure k) K s
  refine ⟨G, hG, ψ, fun x => ?_⟩
  rw [← levelPoints_apply, ← levelPoints_apply, hψ, hψ, ← twistMul_apply]
  have h1 := congrArg (fun f => levelPoints (AlgebraicClosure k) f (arithmeticFrobenius k • x)) hs
  rw [levelPoints_comp, levelPoints_descentConjugate (AlgebraicClosure k) (levelFrobenius (k := k) K)
    (arithmeticFrobenius k) (fun x => by simpa only [pow_one] using levelFrobenius_pow_apply (k := k) K 1 x),
    hφK] at h1
  have hx : GaloisPoint.conjugate k (AlgebraicClosure k) G (arithmeticFrobenius k)⁻¹
      (arithmeticFrobenius k • x) = x := by
    change GaloisPoint.conjugate k (AlgebraicClosure k) G (arithmeticFrobenius k)⁻¹
      (GaloisPoint.conjugate k (AlgebraicClosure k) G (arithmeticFrobenius k) x) = x
    rw [← GaloisPoint.conjugate_mul, inv_mul_cancel, GaloisPoint.conjugate_one]
  rw [hx] at h1
  rw [← h1]
  rfl

/-- A form of the split group whose Frobenius on geometric points is the twisted Frobenius. -/
theorem exists_frobeniusIso : ∃ (G : GroupScheme (Spec (CommRingCat.of k)))
    (_ : IsAffineHom G.X.hom)
    (ψ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G),
    Γ.FrobeniusClause ψ := by
  obtain ⟨n, hn, hT⟩ := Γ.exists_twist_period
  obtain ⟨E, hE, φE, hφE⟩ := Γ.exists_level_twist
  obtain ⟨K, hK, hKdeg⟩ := exists_intermediateField_finrank (k := k)
    (Nat.mul_pos hn (Module.finrank_pos (R := k) (M := E)))
  have hEK : E ≤ K := le_of_finrank_dvd (by rw [hKdeg]; exact Dvd.intro_left n rfl)
  obtain ⟨φK, hφK⟩ := exists_levelPoints_of_le hEK φE
  exact Γ.exists_frobeniusIso_of_level K hT (by rw [hKdeg]; exact Dvd.intro _ rfl) φK
    (fun y => (hφK y).trans (hφE y))

end GeometricGrading

/-- Every geometric cyclic grading has a Frobenius form over the residue field. -/
theorem frobeniusForm : FrobeniusFormStatement.{i,x,y,r} := by
  intro D W R k _ _ t v w Γ
  obtain ⟨G, hG, ψ, h⟩ := Γ.exists_frobeniusIso
  exact ⟨GeometricGrading.Form.ofFrobenius Γ G ψ h⟩

end Langlands.Endoscopy.Weighted.Facet

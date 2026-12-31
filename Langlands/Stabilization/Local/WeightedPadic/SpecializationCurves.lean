import Langlands.Stabilization.Local.WeightedPadic.SpecializationTriple
import Langlands.Endoscopy.Weighted.RaoExponentialProof
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Lie.AdjointTangentBracket

/-! # Exponentiating the two nilpotent directions of a rational triple -/

noncomputable section
open CategoryTheory AlgebraicGeometry Module LieAlgebra
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization
open GroupScheme GroupScheme.Unipotent Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.Unramified.RaoExponentialProof
open scoped Endoscopy.Weighted.RationalLie Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [CharZero F]

private theorem nilpotent_of_weight {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {H Y : A} (he : H * Y - Y * H = (2 : F) • Y) : IsNilpotent Y := by
  let B := LieAlgebra.ad F A H
  have hw (n : ℕ) : B (Y ^ n) = ((n : F) * 2) • (Y ^ n) := by
    change H * Y ^ n - Y ^ n * H = _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_assoc (Y^n) Y H,
        ← sub_add_sub_cancel (H*Y^n*Y) (Y^n*H*Y) (Y^n*(Y*H)), ← sub_mul,
        mul_assoc (Y^n) H Y, ← mul_sub, ih, he, smul_mul_assoc, mul_smul_comm,
        Nat.cast_succ, add_mul, one_mul, add_smul]
  have hi : Function.Injective (fun n : ℕ => (n : F) * 2) := by
    intro n m hm
    exact Nat.cast_injective (R := F) (mul_right_cancel₀ two_ne_zero hm)
  obtain ⟨n, hn⟩ := (B.finite_hasEigenvalue.preimage hi.injOn).exists_notMem
  refine ⟨n, ?_⟩
  by_contra hnz
  exact hn (End.hasEigenvalue_of_hasEigenvector (x := Y^n)
    ⟨End.mem_eigenspace_iff.mpr (hw n), hnz⟩)

section Triple
variable {L : Type*} [LieRing L] [LieAlgebra F L] {h e f : L}

private theorem uexp_cube {a : End F L} {x : L} {d : ℕ} (hd : a ^ d = 0)
    (hx : a (a (a x)) = 0) : uexp F d a x = x + a x + (2 : F)⁻¹ • a (a x) := by
  rw [← uexp_extend hd (le_max_left d 3), uexp, LinearMap.sum_apply]
  have hs : (∑ i ∈ Finset.range 3, ((i.factorial : F)⁻¹ • (a ^ i)) x) =
      ∑ i ∈ Finset.range (max d 3), ((i.factorial : F)⁻¹ • (a ^ i)) x := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right d 3)) fun i _ hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    rw [add_comm, pow_add, LinearMap.smul_apply, End.mul_apply, show (a ^ 3) x = 0 by
      rw [pow_succ', pow_two, End.mul_apply, End.mul_apply, hx], map_zero, smul_zero]
  rw [← hs]
  norm_num [Finset.sum_range_succ, Nat.factorial, pow_two, End.mul_apply]

private theorem exp_triple (ht : IsSl2Triple h e f) (t : F) {d : ℕ}
    (hd : (ad F L (t • e)) ^ d = 0) :
    let a := uexp F d (ad F L (t • e))
    a e = e ∧ a h = h - (2 * t) • e ∧ a f = f + t • h - t ^ 2 • e := by
  let b := ad F L (t • e)
  have he : b e = 0 := by change ⁅t • e, e⁆ = _; rw [smul_lie, lie_self, smul_zero]
  have hh : b h = -(2 * t) • e := by
    change ⁅t • e, h⁆ = _
    rw [smul_lie, ← lie_skew e h, ht.lie_h_e_smul F, smul_neg, smul_smul, mul_comm, neg_smul]
  have hf : b f = t • h := by change ⁅t • e, f⁆ = _; rw [smul_lie, ht.lie_e_f]
  change b ^ d = 0 at hd
  change uexp F d b e = _ ∧ uexp F d b h = _ ∧ uexp F d b f = _
  refine ⟨?_, ?_, ?_⟩
  · rw [uexp_cube hd (by rw [he, map_zero, map_zero]), he, map_zero, smul_zero, add_zero, add_zero]
  · rw [uexp_cube hd (by rw [hh, map_smul, he, smul_zero, map_zero]), hh, map_smul, he,
      smul_zero, smul_zero, add_zero, neg_smul, sub_eq_add_neg]
  · rw [uexp_cube hd (by rw [hf, map_smul, hh, map_smul, map_smul, he, smul_zero, smul_zero]),
      hf, map_smul, hh, smul_smul, smul_smul, show (2 : F)⁻¹ * t * -(2 * t) = -(t^2) by
        field_simp, neg_smul, sub_eq_add_neg]

end Triple

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
local notation "L" => Additive (lieKernel G F)

omit [CharZero F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem inner_action (g : rationalPoints G) (x : L) :
    Lie.targetMapLinear (G.innerIso g).hom F x = g • x := by
  rw [Lie.targetMapLinear_innerIso]
  change adjoint G F _ _ = adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x
  congr 2
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, constantPoint, Over.comp_left]
  change Spec.map (𝟙 (CommRingCat.of F)) ≫ g.left = g.left
  simp

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem tangent_pow {h e f : L} (ht : IsSl2Triple h e f) (t : F)
    (n : ℕ) (ρ : MatrixRepresentation G (Fin n)) : (ρ.kernelDifferential F (t • e)) ^ n = 0 := by
  have hn : IsNilpotent (ρ.kernelDifferential F e) := by
    apply nilpotent_of_weight (F := F) (H := ρ.kernelDifferential F h)
    rw [← ρ.kernelDifferential_commutator, ht.lie_h_e_smul F, map_smul]
  have hp := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  rw [sub_eq_zero, Fintype.card_fin] at hp
  have hc := Matrix.aeval_self_charpoly (ρ.kernelDifferential F e)
  rw [hp, map_pow, Polynomial.aeval_X] at hc
  rw [map_smul, smul_pow, hc, smul_zero]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem exponential_curve {h e f : L} (ht : IsSl2Triple h e f) :
    ∃ E : F → rationalPoints G, Continuous E ∧ E 0 = 1 ∧
      ∀ t g, IsLieExponential G (t • e) g ↔ E t = g := by
  have : T2Space F := BruhatTits.localField_t2Space F
  choose E hE using fun t => existsUnique_of_nilpotent (t • e) (tangent_pow ht t)
  have hiff : ∀ t g, IsLieExponential G (t • e) g ↔ E t = g := fun t g =>
    ⟨fun h => ((hE t).2 g h).symm, fun h => h ▸ (hE t).1⟩
  refine ⟨E, ?_, (hiff 0 1).mp (by rw [zero_smul]; exact isLieExponential_zero G), hiff⟩
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have hmat (t : F) : (ρ.rationalMatrix (E t) : Matrix (Fin n) (Fin n) F) =
      uexp F n (ρ.kernelDifferential F (t • e)) :=
    ((hE t).1 n ρ).unique (hasSum_uexp (tangent_pow ht t n ρ))
  have hneg (t : F) : E (-t) = (E t)⁻¹ := by
    apply (ρ.isClosedEmbedding_rationalMatrix hρ).injective
    rw [map_inv]
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    rw [Units.val_mul, Units.val_one, hmat, hmat, neg_smul, map_neg]
    exact uexp_neg_mul_uexp (tangent_pow ht t n ρ)
  have hc : Continuous (Units.val ∘ ρ.rationalMatrix ∘ E) := by
    have h : Units.val ∘ ρ.rationalMatrix ∘ E = fun t : F => uexp F n (t • ρ.kernelDifferential F e) :=
      funext fun t => by rw [Function.comp_apply, Function.comp_apply, hmat, map_smul]
    rw [h]
    exact continuous_uexp.comp (continuous_id.smul continuous_const)
  refine (ρ.isClosedEmbedding_rationalMatrix hρ).isInducing.continuous_iff.2
    (Units.continuous_iff.2 ⟨hc, ?_⟩)
  simpa only [Function.comp_def, hneg, map_inv] using hc.comp continuous_neg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem exponential_ad {h e f : L} (ht : IsSl2Triple h e f) {t : F} {g : rationalPoints G}
    (hg : IsLieExponential G (t • e) g) {d : ℕ} (hd : (ad F L (t • e)) ^ d = 0) (x : L) :
    g • x = uexp F d (ad F L (t • e)) x := by
  have : T2Space F := BruhatTits.localField_t2Space F
  let c := Lie.finiteCoordinates G
  let ρ := Lie.adjointRepresentation c
  let n := finrank F L
  let v := Lie.coordinateEquiv c F
  have hm (i : ℕ) : ((ρ.kernelDifferential F (t • e)) ^ i) *ᵥ v x = v ((ad F L (t • e) ^ i) x) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, End.one_apply]
    | succ i ih =>
      rw [pow_succ', pow_succ' (ad F L _), ← Matrix.mulVec_mulVec, ih, End.mul_apply]
      exact Lie.adjointKernelDifferential_mulVec c F _ _
  have hcoord : (ρ.rationalMatrix g : Matrix (Fin n) (Fin n) F) *ᵥ v x = v (g • x) := by
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (AffineWeil.sectionsCoeffEquiv F G g) x
  apply v.injective
  have hN := tangent_pow ht t n ρ
  rw [← hcoord, (hg n ρ).unique (hasSum_uexp hN), ← uexp_extend hN (le_max_left n d),
    ← uexp_extend hd (le_max_right n d)]
  simp only [map_smul] at hm
  simp only [uexp, Matrix.sum_mulVec, Matrix.smul_mulVec, hm, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]

set_option maxHeartbeats 800000 in
private theorem action_triple {h e f : L} (ht : IsSl2Triple h e f) {t : F}
    {g : rationalPoints G} (hg : IsLieExponential G (t • e) g) :
    g • e = e ∧ g • h = h - (2 * t) • e ∧ g • f = f + t • h - t ^ 2 • e := by
  have hn : IsNilpotent (ad F L (t • e)) := by
    apply nilpotent_of_weight (F := F) (H := ad F L h)
    change ⁅ad F L h, ad F L (t • e)⁆ = _
    rw [← (ad F L).map_lie, lie_smul, ht.lie_h_e_smul F, smul_comm, map_smul]
  obtain ⟨d, hd⟩ := hn
  simp only [exponential_ad ht hg hd]
  exact exp_triple ht t hd

set_option maxHeartbeats 800000 in
private theorem exchange {h e f : L} (ht : IsSl2Triple h e f) {t : F} (ht0 : t ≠ 0)
    {g k : rationalPoints G} (hg : IsLieExponential G (t • e) g)
    (hk : IsLieExponential G (-t⁻¹ • f) k) :
    (g * k) • e = -(t⁻¹ ^ 2) • f := by
  rw [mul_smul, (action_triple ht.symm hk).2.2]
  change RationalLie.conjugation G g _ = _
  rw [map_sub, map_add, map_smul, map_smul, map_neg]
  obtain ⟨he, hh, hf⟩ := action_triple ht hg
  change RationalLie.conjugation G g e = _ at he
  change RationalLie.conjugation G g h = _ at hh
  change RationalLie.conjugation G g f = _ at hf
  rw [he, hh, hf]
  match_scalars <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem scale {h e f : L} (ht : IsSl2Triple h e f) (β : G ≅ G)
    (he : Lie.targetMapLinear β.hom F e = e) (hf : Lie.targetMapLinear β.hom F f = f)
    {t : F} (ht0 : t ≠ 0) :
    ∃ x : rationalPoints G, rationalPoints.map β.hom x = x ∧ x • e = t ^ 2 • e := by
  obtain ⟨E, _, _, hE⟩ := exponential_curve ht
  obtain ⟨U, _, _, hU⟩ := exponential_curve ht.symm
  have h1 (r : F) := (hE r (E r)).mpr rfl
  have h2 (r : F) := (hU r (U r)).mpr rfl
  have h3 (r : F) : rationalPoints.map β.hom (E r) = E r := by
    have ha := (h1 r).map β.hom
    rw [map_smul, he] at ha
    exact ((hE r _).mp ha).symm
  have h4 (r : F) : rationalPoints.map β.hom (U r) = U r := by
    have ha := (h2 r).map β.hom
    rw [map_smul, hf] at ha
    exact ((hU r _).mp ha).symm
  refine ⟨U t⁻¹ * E (-(t⁻¹)⁻¹) * (E 1 * U (-(1:F)⁻¹)), by simp only [map_mul, h3, h4], ?_⟩
  rw [mul_smul, exchange ht one_ne_zero (h1 1) (h2 _), inv_one, one_pow, neg_one_smul]
  have h5 := exchange ht.symm (inv_ne_zero ht0) (h2 _) (h1 _)
  change RationalLie.conjugation G _ (-f) = _
  rw [map_neg]
  change -((U t⁻¹ * E (-(t⁻¹)⁻¹)) • f) = _
  rw [h5, inv_inv, neg_smul, neg_neg]

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization

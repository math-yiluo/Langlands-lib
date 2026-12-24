import Langlands.Stabilization.Elliptic.LocalTorusTransport
import Langlands.Stabilization.Elliptic.RealSignClass
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.TransferFactor.TorusLocalization
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof

/-! # Tate–Nakayama pairing over a field isomorphic to the reals -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.Stabilization.Elliptic.RealSign

open GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy Endoscopy.LocalDuality
open TransferFactor.Global ClassFieldTheory.Local Tate groupCohomology
open Representation LocalTorusComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (K : Type) [Field K]
  (T : CommGroupScheme (Spec (CommRingCat.of K)))
local notation "M" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "A" => unitsRepresentation K M
local notation "D" => latticeRepresentation K M T
local notation "X" => cocharacterLattice (baseChanged K M T)
local notation "ρ" => torusAction K M T

/-- The point cocycle obtained by evaluating a cocharacter at the sign. -/
def Represents (x : X) (y : TorusH1 K M T) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle Γ (Lie.AffinePoints T.toGrp M))
    (hz : IsLocallyConstant z.val), lcClass z hz = y ∧
      ∀ σ, z.val σ = if σ = 1 then 1 else
        WeilGm.cocharacterValue K M T (CommGroupScheme.groupHom x) M (-1)

theorem represents_unique {x : X} {y y' : TorusH1 K M T}
    (h : Represents K T x y) (h' : Represents K T x y') : y = y' := by
  obtain ⟨z, hz, rfl, he⟩ := h
  obtain ⟨z', hz', rfl, he'⟩ := h'
  exact Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
    (he σ).trans (he' σ).symm)))

private theorem extend_self (p : Lie.AffinePoints T.toGrp M) :
    GaloisPoint.relativeExtend K M M T.toGrp p = p := by
  change GaloisCocycle.coverMap K M M ≫ p = p
  have he : GaloisCocycle.coverMap K M M = 𝟙 _ := by
    unfold GaloisCocycle.coverMap
    rw [show IsScalarTower.toAlgHom K M M = AlgHom.id K M from AlgHom.ext fun _ => rfl]
    exact CategoryTheory.Functor.map_id _ _
  rw [he, Category.id_comp]

private theorem sign_eval [Fintype Γ] (hc : Nat.card Γ = 2) (x : X) (σ : Γ) :
    (coefficientEvaluation K M T (normZeroCochain A D (signCocycle K hc) x σ)).toMul =
      if σ = 1 then 1 else WeilGm.cocharacterValue K M T (CommGroupScheme.groupHom x) M (-1) := by
  unfold normZeroCochain
  by_cases hσ : σ = 1
  · rw [ite_eq_left hσ, Finset.sum_eq_zero, map_zero]
    · rfl
    intro t _
    rw [show signCocycle K hc (σ, t) = 0 by simp [signCocycle, hσ], TensorProduct.zero_tmul]
  rw [ite_eq_right hσ, Finset.sum_eq_single σ]
  · obtain ⟨s, hs, h⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp hc
    have hσσ : σ * σ = 1 := by
      by_contra hn
      exact hσ (mul_left_cancel (((h _ hn).trans (h σ hσ).symm).trans (mul_one σ).symm))
    rw [hσσ, map_one, Module.End.one_apply,
      show signCocycle K hc (σ, σ) = Additive.ofMul (-1 : Mˣ) by
        simp [signCocycle, hσ]
        rfl,
      ← TransferFactor.Splitting.eval_eq]
    apply Over.OverMorphism.ext
    rw [coefficientEvaluation_tmul_left, TransferFactor.Splitting.eval_left]
  · intro t _ ht
    obtain ⟨s, _, h⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp hc
    have ht1 : t = 1 := Classical.byContradiction fun hn => ht ((h t hn).trans (h σ hσ).symm)
    rw [show signCocycle K hc (σ, t) = 0 by simp [signCocycle, ht1], TensorProduct.zero_tmul]
  · simp

variable [CharZero K] (e : K ≃+* ℝ)

include e in
private theorem class_map [Fintype Γ] (hT : IsTorus T.toGrp) :
    ∃ d : TorusClasses K M T ≃* TorusH1 K M T,
      ∀ (ξ : TorusClasses K M T) (x : X), Coinvariants.mk ρ x = ξ.toAdd.val →
        (∑ σ : Γ, ρ σ x) = 0 ∧ Represents K T x (d ξ) := by
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by
    rw [FieldTheory.finrank_algebraicClosure_of_equiv_real e]; decide)
  have hs := split_closure T hT
  have : Module.Free IntegralScalar D := latticeRepresentation_free K M T hs
  have : Module.Finite IntegralScalar D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite K M T hs
  obtain ⟨_, b, hb, _⟩ := finiteTensor freeTensorCup normZeroCocycle Γ A D _ (isTateClass K e)
  obtain ⟨s, hs', _⟩ := torusSplitting K M M T hT hs
  refine ⟨b.toMultiplicative.trans s, ?_⟩
  intro ξ x hx
  obtain ⟨hn, z, hz, he⟩ := hb _ rfl ξ.toAdd x hx
  obtain ⟨c, hc, hσ, hy⟩ := hs' z
  refine ⟨hn, c, hc, ?_, ?_⟩
  · rw [he] at hy
    exact hy.symm
  intro σ
  have hr : σ.restrictNormal M = σ := AlgEquiv.ext fun a => σ.restrictNormal_commutes M a
  rw [hσ, extend_self, hr, show z σ = _ from congrFun hz σ]
  exact sign_eval K T _ x σ

omit [CharZero K] in
private theorem torsion_of_norm [Fintype Γ] (x : X) (hx : (∑ σ : Γ, ρ σ x) = 0) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ := by
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(Fintype.card Γ : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card Γ : ℤ) • Coinvariants.mk ρ x = 0
  have h := congrArg (Coinvariants.mk ρ) hx
  simpa only [map_sum, Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
    map_zero, natCast_zsmul] using h

include e in
/-- A perfect pairing characterized by the archimedean representative formula. -/
theorem pairing_exists (hT : IsTorus T.toGrp) :
    ∃ d : TorusH1 K M T ≃* (Components ρ →* ℂˣ),
      ∀ (κ : fixedDual ρ) (y : TorusH1 K M T) (v : ℂˣ),
        HasInfiniteTorusValue K T κ y v ↔ d y (component ρ κ) = v := by
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by
    rw [FieldTheory.finrank_algebraicClosure_of_equiv_real e]; decide)
  let : Fintype Γ := Fintype.ofFinite _
  have := (split_closure T hT).finite_cocharacterLattice
  obtain ⟨d, hd⟩ := class_map K T e hT
  obtain ⟨ht, _, r, hr⟩ := componentDuality ρ
  refine ⟨d.symm.trans (transpose r), ?_⟩
  intro κ y v
  change _ ↔ r (component ρ κ) (d.symm y) = v
  rw [hr]
  change _ ↔ onCoinvariants ρ κ (ofAdd (d.symm y).toAdd.val) = v
  constructor
  · rintro ⟨i, x, hn, hv, hz⟩
    have hn' : (∑ σ : Γ, ρ σ x) = 0 := by
      have hi : i = (inferInstance : Fintype Γ) := Subsingleton.elim _ _
      cases hi
      exact hn
    let ξ : TorusClasses K M T := ofAdd ⟨Coinvariants.mk ρ x, torsion_of_norm K T x hn'⟩
    have hy := represents_unique K T (hd ξ x rfl).2 hz
    rw [← hy, d.symm_apply_apply]
    exact hv
  · obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ (d.symm y).toAdd.val
    obtain ⟨hn, hz⟩ := hd _ x hx
    rw [d.apply_symm_apply] at hz
    rw [← hx]
    exact fun hv => ⟨inferInstance, x, hn, hv, hz⟩

/-- The perfect pairing for real tori, with cohomology in its first variable. -/
def pairing (e : K ≃+* ℝ) (hT : IsTorus T.toGrp) :
    TorusH1 K M T ≃* (Components ρ →* ℂˣ) :=
  (pairing_exists K T e hT).choose

theorem pairing_spec (hT : IsTorus T.toGrp) (κ : fixedDual ρ)
    (y : TorusH1 K M T) (v : ℂˣ) :
    HasInfiniteTorusValue K T κ y v ↔ pairing K T e hT y (component ρ κ) = v :=
  (pairing_exists K T e hT).choose_spec κ y v

/-- Postcomposition transports the norm-zero lift and its sign cocycle. -/
theorem pairing_natural (U : CommGroupScheme (Spec (CommRingCat.of K))) (f : T ⟶ U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (κ : fixedDual ρ) (ξ : fixedDual (torusAction K M U))
    (hp : IsDualPullback K M f κ ξ) (y : TorusH1 K M T) :
    pairing K U e hU (torusH1Map K M f y) (component _ ξ) =
      pairing K T e hT y (component _ κ) := by
  apply (pairing_spec K U e hU ξ _ _).mp
  obtain ⟨i, x, hx, hv, z, hz, hy, he⟩ := (pairing_spec K T e hT κ y _).mpr rfl
  let g := CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap K M)).map f)
    (Gm (Spec (CommRingCat.of M)))
  let a := affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of K M)
  have ha (σ : Γ) (p : Lie.AffinePoints T.toGrp M) : a (σ • p) = σ • a p := by
    change (_ ≫ p) ≫ (CommGroupScheme.groupHom f).hom.hom =
      _ ≫ p ≫ (CommGroupScheme.groupHom f).hom.hom
    rw [Category.assoc]
  refine ⟨i, g x, ?_, (hp x).symm.trans hv, mapCocycle a ha z, hz.comp a, ?_, ?_⟩
  · have hg (σ : Γ) : torusAction K M U σ (g x) = g (ρ σ x) :=
      cocharacterLattice.galoisRepresentation_postcompose K M f σ x
    simp only [hg, ← map_sum, hx, map_zero]
  · rw [← hy]
    rfl
  intro σ
  change a (z.val σ) = _
  rw [he]
  split
  · exact map_one _
  exact (TransferFactor.cocharacterValue_comp_baseChange f x (-1)).symm

end Langlands.Stabilization.Elliptic.RealSign

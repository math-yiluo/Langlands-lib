import Langlands.Endoscopy.GeometricTransfer.KCentralH1
import Langlands.Endoscopy.SimultaneousTransfer.RowKernel

/-! # Finiteness of rational orbits for strongly regular real K-space points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW SimultaneousTransfer LocalDuality GaloisPointComparison IdentityComponent

local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)
local notation "B" => CommAlgCat.of ℝ (AlgebraicClosure ℝ)

private theorem pow_unit (d : ℕ) (hd : 0 < d) (x : Lˣ) : ∃ y : Lˣ, y ^ d = x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : L) hd
  have h : a ≠ 0 := fun he => x.ne_zero (ha.symm.trans (by rw [he, zero_pow hd.ne']))
  exact ⟨Units.mk0 a h, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha)⟩

private theorem power_data {A T : Type} [CommGroup A] [Group T]
    {I D : Type} [Finite I] [Finite D] (e : T ≃* (I → Lˣ))
    (j : T →* A) (hj : Function.Injective j) (r : D → A)
    (cover : ∀ x : A, ∃ i t, x = j t * r i) {d : ℕ} (hd : 0 < d) :
    (∃ S : Set A, S.Finite ∧ ∀ x, ∃ p ∈ S, ∃ a : A, x = a ^ d * p) ∧
      ∀ y : A, {x : A | x ^ d = y}.Finite := by
  constructor
  · refine ⟨Set.range r, Set.finite_range _, fun x => ?_⟩
    obtain ⟨i, t, rfl⟩ := cover x
    choose a ha using fun k => pow_unit d hd (e t k)
    have h : (e.symm a) ^ d = t := e.injective (by
      rw [map_pow, MulEquiv.apply_symm_apply]
      exact funext ha)
    exact ⟨r i, Set.mem_range_self _, j (e.symm a), by rw [← map_pow, h]⟩
  · intro y
    let R (i : D) := {t : T | j (t ^ d) * r i ^ d = y}
    have hf (i : D) : (R i).Finite := by
      rcases (R i).eq_empty_or_nonempty with h | ⟨a, ha⟩
      · rw [h]; exact Set.finite_empty
      · exact (TorusH1.finite_roots e hd (a ^ d)).subset fun t ht =>
          hj (mul_right_cancel ((show j (t ^ d) * r i ^ d = y from ht).trans
            (show j (a ^ d) * r i ^ d = y from ha).symm))
    apply (Set.finite_iUnion fun i => (hf i).image (fun t => j t * r i)).subset
    intro x hx
    obtain ⟨i, t, rfl⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, t, by simpa only [R, Set.mem_ofPred_eq, mul_pow, map_pow] using hx, rfl⟩

variable (Z : GroupScheme (Spec (CommRingCat.of ℝ))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]
  [IsCommMonObj Z.X]
local notation "ZL" => baseChanged ℝ (AlgebraicClosure ℝ) Z
local notation "T" => identityComponent Z

/-- Finiteness with a possibly disconnected commutative centralizer. -/
theorem finite_toric_h1 (hT : IsTorus T) : Finite (SchemeH1 ℝ L Z) := by
  classical
  let f : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let : FiniteDimensional ℝ L := FiniteDimensional.of_injective f.toLinearMap f.injective
  let := Fintype.ofFinite Γ
  have hs : IsSplitTorus (baseChanged ℝ L T) := by
    obtain ⟨E, hE, hA, hfin, _, hsplit⟩ := torusFiniteGaloisSplitting ℝ T hT
    let b : E →ₐ[ℝ] L := IsAlgClosed.lift
    let : Algebra E L := b.toRingHom.toAlgebra
    let : IsScalarTower ℝ E L := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
    exact hsplit.baseChange_fieldTower ℝ E L T
  obtain ⟨I, hI, e, _⟩ := TorusH1.split_coordinates _ hs L
  let b := (rationalCoeffEquiv L (baseChanged ℝ L T)).trans e
  let i := (GroupScheme.baseChange (baseMap ℝ L)).map (identityComponentι Z)
  let j := rationalPoints.map i
  have hj : Function.Injective j := by
    have : Mono i.hom.hom.left := inferInstanceAs
      (Mono ((GroupScheme.baseChange (baseMap ℝ L)).map (identityComponentι Z)).hom.hom.left)
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono i.hom.hom).mp h
  let π := rationalComponentProjection ZL
  choose lift hlift using rationalComponentProjection_surjective ZL
  let r := fun a => (show rationalPoints ZL from lift a)
  have hr : ∀ a, rationalComponentProjection ZL (r a) = a := hlift
  have cover (x : rationalPoints ZL) : ∃ a t, x = j t * r a := by
    obtain ⟨t, ht⟩ := ToricComponentH1.exists_neutral_of_component_one ℝ L Z (x / r (π x))
      (by rw [map_div, hr, div_self'])
    exact ⟨π x, t, div_eq_iff_eq_mul.mp ht.symm⟩
  have := (inferInstance : IsCommMonObj (ZL).X)
  obtain ⟨hpow, hroot⟩ := power_data b j hj r cover (Fintype.card_pos (α := Γ))
  obtain ⟨n, c, hc, hcover⟩ := TorusH1.finite_representatives (rationalConjugate ℝ L Z)
    (rationalConjugate_mul ℝ L Z) hpow hroot
  let C := baseChangeCoeffEquiv ℝ L Z
  let z (a : Fin n) : TwistedConjugacy.Cocycle Γ (Z.affinePoints B) :=
    ⟨fun σ => C (c a σ), fun σ τ => by
      dsimp only [C]
      rw [hc a σ τ, map_mul, baseChangeCoeffEquiv_rationalConjugate]; rfl⟩
  apply Finite.of_surjective (fun a => lcClass (z a) (IsLocallyConstant.of_discrete _))
  rintro ⟨_, d, hd, rfl⟩
  obtain ⟨a, t, ht⟩ := hcover (fun σ => C.symm (d.val σ))
    (((continuousFiniteRecovery ℝ L Z d).1.mp hd).1)
  refine ⟨a, Subtype.ext (Quotient.sound ⟨C t, fun σ => ?_⟩)⟩
  have h := congrArg C (ht σ)
  simp only [C, MulEquiv.apply_symm_apply, map_mul, map_inv,
    baseChangeCoeffEquiv_rationalConjugate] at h
  exact h

section Regular
variable {K : KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)

theorem regular_h1_finite : Finite (TorusH1 ℝ L m.full) := by
  have := m.commutative
  exact finite_toric_h1 m.Z m.torus

/-- A finite indexing type of rational classes across all components. -/
@[instance_reducible] def regularClassFintype : Fintype (Quotient (rationalClasses K p)) := by
  have := regular_h1_finite m
  have : Finite (SchemeH1 ℝ L m.Z) := this
  let := Fintype.ofFinite (classFiber m.toSemisimpleModel)
  exact Fintype.ofEquiv _ (rationalClassEquiv m.toSemisimpleModel).symm

include m in
theorem finite_transversal : ∃ s : Finset (GeometricOrbit K p),
    ∀ q : GeometricOrbit K p, ∃! x : ↥s, Rational K x.val.val q.val := by
  classical
  let := regularClassFintype m
  let Q := Quotient (rationalClasses K p)
  let rep : Q → GeometricOrbit K p := Quotient.out
  refine ⟨Finset.univ.image rep, fun q => ?_⟩
  let a : Q := Quotient.mk _ q
  refine ⟨⟨rep a, Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩,
    Quotient.exact (Quotient.out_eq a), ?_⟩
  rintro ⟨x, hx⟩ he
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
  have hb : b = a := (Quotient.out_eq b).symm.trans (Quotient.sound he)
  exact Subtype.ext (congrArg rep hb)

end Regular
end Langlands.Endoscopy.GeometricTransfer.KFrame

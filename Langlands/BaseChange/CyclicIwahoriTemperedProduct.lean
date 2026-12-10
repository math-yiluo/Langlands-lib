import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.BaseChange.UnramifiedSteinbergParameterOrbits
import Langlands.BaseChange.UnramifiedSteinbergProductMatching
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-! # Cyclic regrouping of tempered Iwahori representations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Classification GeneralLinear Geometric Unramified
open CyclicSteinbergRotationTrace _root_.CategoryTheory

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "Tw" => fun n (z : ℂˣ) =>
  SmoothRep.twist ((T).determinantUnramifiedCharacter n z)
    ((T).isOpen_ker_determinantUnramifiedCharacter n z)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
private def uniformCyclicProductIso {N d r : ℕ} (h : N = r * (d + 1)) (hr : 0 < r)
    (ζ : ℂˣ) :
    unramifiedSteinbergProduct.{u,v} F
      ((BlockShape.uniform r (d + 1) (Nat.succ_pos d)).rankCast h.symm) (fun j => ζ ^ j.val) ≅
    centeredSteinbergProductObj.{u,v} F h (Nat.succ_pos d) hr ζ := by
  cases N with
  | zero => exact (Nat.not_lt_zero 0 (h.symm ▸ Nat.mul_pos hr (Nat.succ_pos d))).elim
  | succ N =>
    let B := CyclicPrincipalSeriesRowFactorization.rowShape h
    let factors (j : Fin B.length) :=
      unramifiedSteinbergFactor.{u,v} F (ζ ^ j.val) (B.size j) (B.positive j)
    let A := SmoothRep.of (CyclicSteinbergColumnTrace.inducedSteinberg.{u,v} F h ζ)
      ((T).isSmooth_normalizedProductInduced B _)
    have hcenter : centeredSteinbergProductObj.{u,v} F h (Nat.succ_pos d) hr ζ = A := rfl
    rw [hcenter]
    refine SmoothRep.mkIso (((T).normalizedProductInductionObjEquiv B factors).trans ?_)
    refine (T).normalizedProductInducedEquiv B (fun i => ?_)
    exact Representation.Equiv.refl _

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
private theorem regroupSteinbergProduct {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    (z : Fin B.length → ℂˣ) (hz : ∀ i, ‖(z i : ℂ)‖ = 1)
    (ζ : ℂˣ) (hζ : ‖(ζ : ℂ)‖ = 1) (r : ℕ) (hr : 0 < r) (ho : orderOf ζ = r)
    (hstable : Nonempty (Tw n ζ (unramifiedSteinbergProduct.{u,v} F B z) ≅
      unramifiedSteinbergProduct.{u,v} F B z)) :
    ∃ (C : BlockShape n) (d : Fin C.length → ℕ) (hC : ∀ i, C.size i = r * (d i + 1))
      (w : Fin C.length → ℂˣ), (∀ i, ‖(w i : ℂ)‖ = 1) ∧
      Nonempty (unramifiedSteinbergProduct.{u,v} F B z ≅
        ((T).normalizedProductInductionFunctor C).obj (fun i =>
          Tw (C.size i) (w i) (centeredSteinbergProductObj.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ))) := by
  obtain ⟨e, he, hez⟩ :=
    (unramifiedSteinbergProductMatching.{u,v} F hn B z ζ hz hζ).mp hstable
  obtain ⟨s, b, f, hf⟩ := unramifiedSteinbergParameterOrbits ζ r hr ho
    (fun i => (B.size i, z i)) e (fun i => ⟨(he i).symm, (hez i).symm⟩)
  let j₀ : Fin r := ⟨0, hr⟩
  have hrank (i : Fin s) (j : Fin r) : B.size (f.symm (i, j)) = (b i).1 := by
    simpa only [Equiv.apply_symm_apply] using (hf (f.symm (i, j))).1
  have hparam (i : Fin s) (j : Fin r) : z (f.symm (i, j)) = ζ ^ j.val * (b i).2 := by
    simpa only [Equiv.apply_symm_apply] using (hf (f.symm (i, j))).2
  have hpos (i : Fin s) : 0 < (b i).1 := hrank i j₀ ▸ B.positive (f.symm (i, j₀))
  let d (i : Fin s) := (b i).1 - 1
  have hd (i : Fin s) : d i + 1 = (b i).1 := Nat.sub_add_cancel (hpos i)
  have hsum : ∑ i, r * (d i + 1) = n := calc
    ∑ i, r * (d i + 1) = ∑ i : Fin s, ∑ _j : Fin r, (b i).1 := by
      simp [hd]
    _ = ∑ q : Fin s × Fin r, (b q.1).1 :=
      (Fintype.sum_prod_type (fun q : Fin s × Fin r => (b q.1).1)).symm
    _ = ∑ i, B.size i := Fintype.sum_equiv f.symm _ _ fun q => (hrank q.1 q.2).symm
    _ = n := B.sum_eq
  let C : BlockShape n := ⟨s, fun i => r * (d i + 1),
    fun i => Nat.mul_pos hr (Nat.succ_pos (d i)), hsum⟩
  let S : BlockRefinement C := fun i => BlockShape.uniform r (d i + 1) (Nat.succ_pos (d i))
  let w (i : Fin C.length) := (b i).2
  have hw (i : Fin C.length) : ‖(w i : ℂ)‖ = 1 := by
    rw [show w i = z (f.symm (i, j₀)) by simpa [j₀, w] using (hparam i j₀).symm]
    exact hz _
  let eflat : Fin B.length ≃ Fin (C.flatten S).length :=
    f.trans ((Equiv.sigmaEquivProd (Fin s) (Fin r)).symm.trans (C.flattenBlockEquiv S))
  let zflat (k : Fin (C.flatten S).length) :=
    let q := (C.flattenBlockEquiv S).symm k
    w q.1 * ζ ^ q.2.val
  have hzflat (k : Fin (C.flatten S).length) : ‖(zflat k : ℂ)‖ = 1 := by
    simp [zflat, Units.val_mul, Units.val_pow_eq_pow_val, norm_pow, hζ, hw]
  have hflatRank (i : Fin B.length) : B.size i = (C.flatten S).size (eflat i) := by
    rw [show eflat i = C.flattenBlockEquiv S ⟨(f i).1, (f i).2⟩ from rfl,
      C.flatten_size_flattenBlockEquiv]
    exact (hf i).1.trans (hd (f i).1).symm
  have hflatParam (i : Fin B.length) : z i = zflat (eflat i) := by
    change z i = w ((C.flattenBlockEquiv S).symm (C.flattenBlockEquiv S ⟨(f i).1, (f i).2⟩)).1 *
      ζ ^ ((C.flattenBlockEquiv S).symm (C.flattenBlockEquiv S ⟨(f i).1, (f i).2⟩)).2.val
    rw [Equiv.symm_apply_apply]
    exact (hf i).2.trans (mul_comm _ _)
  obtain ⟨ef⟩ := (unramifiedSteinbergProduct_iso_iff.{u,v} F hn B (C.flatten S)
    z zflat hz hzflat).mpr ⟨eflat, hflatRank, hflatParam⟩
  let factors (i : Fin C.length) (j : Fin (S i).length) :=
    unramifiedSteinbergFactor.{u,v} F (w i * ζ ^ j.val) ((S i).size j) ((S i).positive j)
  let flat := Parabolic.flattenedSmoothFamily F T C S factors
  let innerIso (i : Fin C.length) := (T).normalizedProductInductionObjEquiv (S i) (factors i)
  let stages : ((T).normalizedProductInductionFunctor (C.flatten S)).obj flat ≅
      ((T).normalizedProductInductionFunctor C).obj
        (fun i => ((T).normalizedProductInductionFunctor (S i)).obj (factors i)) :=
    SmoothRep.mkIso (((T).normalizedProductInductionObjEquiv (C.flatten S) flat).trans
      ((Parabolic.flattenedProductInducedEquiv F T C S factors).trans
        (((T).normalizedProductInducedEquiv C (fun i => (innerIso i).symm)).trans
          ((T).normalizedProductInductionObjEquiv C
            (fun i => ((T).normalizedProductInductionFunctor (S i)).obj (factors i))).symm)))
  let inner (i : Fin C.length) :
      unramifiedSteinbergProduct.{u,v} F (S i) (fun j => w i * ζ ^ j.val) ≅
        Tw (C.size i) (w i) (centeredSteinbergProductObj.{u,v} F rfl (Nat.succ_pos (d i)) hr ζ) :=
    (unramifiedSteinbergProductTwistIso F (S i) (fun j => ζ ^ j.val) (w i)).symm ≪≫
      SmoothRep.twistIso _ _ (uniformCyclicProductIso F rfl hr ζ)
  exact ⟨C, d, fun _ => rfl, w, hw,
    ⟨ef ≪≫ stages ≪≫ ((T).normalizedProductInductionFunctor C).mapIso (Pi.isoMk inner)⟩⟩

/-- A twist-stable irreducible tempered representation with standard Iwahori
fixed vectors is a normalized product of unitary twists of full cyclic
Steinberg products. -/
def CyclicIwahoriTemperedProductStatement : Prop :=
  ∀ (m : ℕ) (P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m + 1) F.Carrier))
    (ζ : ℂˣ) (r : ℕ) (hr : 0 < r), ‖(ζ : ℂ)‖ = 1 → orderOf ζ = r →
    P.representation.IsIrreducible → (T).IsTempered P.representation →
    fixedVectors P.representation (J0 F.Carrier (blkOf (BlockShape.singletons (m + 1)))) ≠ ⊥ →
    Nonempty (Tw (m + 1) ζ P ≅ P) →
    ∃ (C : BlockShape (m + 1)) (d : Fin C.length → ℕ)
      (hC : ∀ i, C.size i = r * (d i + 1)) (w : Fin C.length → ℂˣ),
      (∀ i, ‖(w i : ℂ)‖ = 1) ∧
      Nonempty (P ≅ ((T).normalizedProductInductionFunctor C).obj (fun i =>
        Tw (C.size i) (w i) (centeredSteinbergProductObj.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ)))

theorem cyclicIwahoriTemperedProduct : CyclicIwahoriTemperedProductStatement.{u,v} F := by
  intro m P ζ r hr hζ ho hi ht hfix hstable
  obtain ⟨B, z, hz, ⟨e⟩⟩ := standardIwahoriTemperedSteinbergProduct.{u,v} F m P hi ht hfix
  obtain ⟨a⟩ := hstable
  have ha : Nonempty (Tw (m + 1) ζ (unramifiedSteinbergProduct.{u,v} F B z) ≅
      unramifiedSteinbergProduct.{u,v} F B z) :=
    ⟨(SmoothRep.twistIso _ _ e).symm ≪≫ a ≪≫ e⟩
  obtain ⟨C, d, hC, w, hw, ⟨b⟩⟩ :=
    regroupSteinbergProduct F (Nat.succ_pos m) B z hz ζ hζ r hr ho ha
  exact ⟨C, d, hC, w, hw, ⟨e ≪≫ b⟩⟩

end Langlands.BaseChange

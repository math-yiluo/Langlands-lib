import Langlands.Endoscopy.TwistedTransferFactor.Raw
import Langlands.Endoscopy.TwistedTransferFactor.AbsoluteProof

/-! # Restoring the discriminant on the matching locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Transfer

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
  (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)

include hG hα in
private theorem delta_ne (δ : Regular φ) (p : Regular α) : deltaIV α E δ p ≠ 0 :=
  div_ne_zero (p.property.some.semisimple.sqrtDiscriminant_ne_zero hG hα)
    (E.discriminant_ne_zero δ)

private theorem on_locus (b : N.Pairs E → ℂˣ) (e : ℂˣ) (x : N.Pairs E) :
    coefficient N E b e x.val.1 (sourcePoint N E x) =
    (↑(e * (b x * discriminant N E hG hα x)) : ℂ) := by
  classical
  rw [coefficient, NormData.extend,
    dite_eq_left (show (sourcePoint N E x).val ∈ N.locus E x.val.1 from x.property),
    mul_assoc]
  rfl

include hG hα in
private theorem support_coeff (b : N.Pairs E → ℂˣ) (e : ℂˣ) (δ : Regular φ) (p : Regular α) :
    coefficient N E b e δ p ≠ 0 ↔ p.val ∈ N.locus E δ := by
  classical
  by_cases h : p.val ∈ N.locus E δ
  · exact iff_of_true (by
      rw [coefficient, NormData.extend, dite_eq_left h]
      exact mul_ne_zero (mul_ne_zero e.ne_zero (Units.ne_zero _)) (delta_ne E hG hα δ p)) h
  · simp [coefficient, NormData.extend, h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem raw_ext {Δ Δ' : Regular φ → Regular α → ℂ}
    (h : ∀ δ p, Δ δ p ≠ 0 ↔ p.val ∈ N.locus E δ)
    (h' : ∀ δ p, Δ' δ p ≠ 0 ↔ p.val ∈ N.locus E δ)
    (he : ∀ x : N.Pairs E, Δ x.val.1 (sourcePoint N E x) = Δ' x.val.1 (sourcePoint N E x)) :
    Δ = Δ' := by
  funext δ p
  by_cases hm : p.val ∈ N.locus E δ
  · exact he ⟨(δ, p.val), hm⟩
  · exact (not_ne_iff.mp (mt (h δ p).mp hm)).trans (not_ne_iff.mp (mt (h' δ p).mp hm)).symm

variable (R : RelativeTerms F (N.Pairs E)) (n : Convention)

private theorem raw_coeff (b : N.Pairs E → ℂˣ) (e : ℂˣ) :
    IsRaw N E hG hα R n (coefficient N E b e) ↔ IsAbsolute R n b := by
  rw [IsRaw, and_iff_right (support_coeff N E hG hα b e),
    (absolute R).2.2.2.1 n b (discriminant N E hG hα)]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [on_locus N E hG hα, on_locus N E hG hα, ← Units.val_div_eq_div_val,
    mul_div_mul_left_eq_div]
  exact Units.val_injective.eq_iff

private theorem raw_equiv (Δ : Regular φ → Regular α → ℂ) :
    IsRaw N E hG hα R n Δ ↔ ∃! b, IsAbsolute R n b ∧ Δ = coefficient N E b 1 := by
  constructor
  · intro hd
    let d := discriminant N E hG hα
    let b := fun x : N.Pairs E => Units.mk0 (Δ x.val.1 (sourcePoint N E x))
      ((hd.1 _ _).mpr x.property) / d x
    have he : Δ = coefficient N E b 1 := by
      refine raw_ext N E hd.1 (support_coeff N E hG hα b 1) (fun x => ?_)
      rw [on_locus N E hG hα, one_mul]
      dsimp only [b, d]
      rw [div_mul_cancel, Units.val_mk0]
    refine ⟨b, ⟨(raw_coeff N E hG hα R n b 1).mp (he ▸ hd), he⟩, ?_⟩
    rintro f ⟨_, hf⟩
    funext x
    have h := congrFun (congrFun (hf.symm.trans he) x.val.1) (sourcePoint N E x)
    rw [on_locus N E hG hα, on_locus N E hG hα, one_mul, one_mul] at h
    exact mul_right_cancel (Units.ext h)
  · rintro ⟨b, ⟨hb, rfl⟩, _⟩
    exact (raw_coeff N E hG hα R n b 1).mpr hb

private theorem raw_scalar (ht : R.data.Transitive) (o : N.Pairs E)
    (Δ : Regular φ → Regular α → ℂ) : IsRaw N E hG hα R n Δ ↔
      ∃! e, Δ = coefficient N E (n.product (R.atReference o)) e := by
  let b := n.product (R.atReference o)
  obtain ⟨hb, he, _⟩ := (absolute R).2.2.2.2 ht n o
  constructor
  · intro h
    obtain ⟨f, ⟨hf, rfl⟩, _⟩ := (raw_equiv N E hG hα R n Δ).mp h
    obtain ⟨e, hef, hu⟩ := (he f).mp hf
    refine ⟨e, raw_ext N E (support_coeff N E hG hα f 1)
      (support_coeff N E hG hα b e) (fun x => ?_), ?_⟩
    · rw [on_locus N E hG hα, on_locus N E hG hα, one_mul, hef x, mul_assoc]
    · intro a ha
      refine hu a (fun x => ?_)
      have h' := congrFun (congrFun ha x.val.1) (sourcePoint N E x)
      rw [on_locus N E hG hα, on_locus N E hG hα, one_mul, ← mul_assoc] at h'
      exact mul_right_cancel (Units.ext h')
  · rintro ⟨e, rfl, _⟩
    exact (raw_coeff N E hG hα R n b e).mpr hb

private theorem raw_prescribe (ht : R.data.Transitive) (o : N.Pairs E) (c : ℂˣ) :
    ∃! Δ, IsRaw N E hG hα R n Δ ∧ Δ o.val.1 (sourcePoint N E o) = c.val := by
  let b := n.product (R.atReference o)
  let e := c / (b o * discriminant N E hG hα o)
  have hb : IsAbsolute R n b := ((absolute R).2.2.2.2 ht n o).1
  refine ⟨coefficient N E b e, ⟨(raw_coeff N E hG hα R n b e).mpr hb, ?_⟩, ?_⟩
  · rw [on_locus N E hG hα]
    exact congrArg Units.val (div_mul_cancel c _)
  · rintro Δ ⟨h, hc⟩
    obtain ⟨a, rfl, _⟩ := (raw_scalar N E hG hα R n ht o Δ).mp h
    rw [on_locus N E hG hα] at hc
    have hae : a = e := (div_eq_iff_eq_mul.mpr (Units.ext hc).symm).symm
    rw [hae]

/-- Raw factors, including the prescribed value and empty locus cases. -/
theorem raw : RawStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ α θ φ N E hG hα R n
  refine ⟨delta_ne E hG hα, raw_coeff N E hG hα R n, raw_equiv N E hG hα R n,
    ?_, fun ht o => ⟨raw_prescribe N E hG hα R n ht o, raw_scalar N E hG hα R n ht o⟩,
    fun hem Δ => ?_⟩
  · rw [(absolute R).2.2.1 n]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨_, (raw_coeff N E hG hα R n b 1).mpr hb⟩
    · rintro ⟨Δ, hd⟩
      obtain ⟨b, ⟨hb, _⟩, _⟩ := (raw_equiv N E hG hα R n Δ).mp hd
      exact ⟨b, hb⟩
  · have hz : IsRaw N E hG hα R n 0 := by
      refine ⟨fun δ p => iff_of_false (not_not.mpr rfl) (fun hm => ?_), fun x => isEmptyElim x⟩
      exact hem.false ⟨(δ, p.val), hm⟩
    exact ⟨fun hd => raw_ext N E hd.1 hz.1 (fun x => isEmptyElim x), fun h => h.symm ▸ hz⟩

end Langlands.Endoscopy.TwistedTransferFactor

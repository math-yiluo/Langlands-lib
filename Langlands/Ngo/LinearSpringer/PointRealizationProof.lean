import Langlands.Ngo.LinearSpringer.PointRealization
import Langlands.Ngo.LinearSpringer.SpringerPicardProof

/-! # Cyclic representatives and the action on spectral lattices -/

noncomputable section
universe u

open Polynomial Matrix

namespace Langlands.Ngo.LinearSpringer
namespace PointRealization
open SpringerLattice SpringerPicard

variable {k : Type u} [Field k] {P : Polynomial (PowerSeries k)}
local notation "O" => PowerSeries k
local notation "F" => LaurentSeries k

private theorem exists_matrix (hP : P.Monic) :
    ∃ (n : ℕ) (γ : Matrix (Fin n) (Fin n) O),
      n = P.natDegree ∧ γ.charpoly = P ∧ IsRegularMatrix (reduction γ) := by
  let b : Module.Basis (Fin P.natDegree) O (B P) := (AdjoinRoot.powerBasis' hP).basis
  let x := AdjoinRoot.root P
  let γ := Algebra.leftMulMatrix b x
  refine ⟨P.natDegree, γ, rfl, eq_of_monic_of_dvd_of_natDegree_le hP (charpoly_monic γ) ?_ ?_, ?_⟩
  · apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq]
    exact Algebra.aeval_charpoly_leftMulMatrix b x
  · rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  · apply isRegularMatrix_reduction_of_cyclic (b.repr 1)
    intro w
    obtain ⟨z, rfl⟩ := b.equivFun.surjective w
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨q, ?_⟩
    unfold γ x
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, Algebra.leftMulMatrix_mulVec_repr, mul_one]
    rfl

private abbrev Lattices (P : Polynomial O) :=
  {L : Submodule O (E P) // IsBLattice P L}

private theorem rank_one_iff (hP : P.Monic) (L : Lattices P) :
    (∃ e : (E P)ˣ, L.val = orderMultiple P e) ↔
      ∃ f : B P ≃ₗ[O] ↥L.val, ∀ a b : B P, (f (a * b)).val = orderMap P a * (f b).val := by
  constructor
  · rintro ⟨e, he⟩
    let m : B P →ₗ[O] E P := (LinearMap.mulRight O (e : E P)).comp (orderMap P).toLinearMap
    have hi : Function.Injective m := fun _ _ h =>
      orderMap_injective hP (e.isUnit.mul_left_inj.mp h)
    have hr : LinearMap.range m = L.val := by
      rw [he]
      ext x
      rw [mem_orderMultiple_iff]
      rfl
    refine ⟨(LinearEquiv.ofInjective m hi).trans (LinearEquiv.ofEq _ _ hr), ?_⟩
    intro a b
    change orderMap P (a * b) * e.val = orderMap P a * (orderMap P b * e.val)
    rw [map_mul, mul_assoc]
  · rintro ⟨f, hf⟩
    let y := (f 1).val
    have hy (a : B P) : (f a).val = orderMap P a * y := by
      simpa only [mul_one] using hf a 1
    have hL : L.val = orderMultiple P y := by
      ext x
      rw [mem_orderMultiple_iff]
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := f.surjective ⟨x, hx⟩
        exact ⟨a, (hy a).symm.trans (congrArg Subtype.val ha)⟩
      · rintro ⟨a, rfl⟩
        rw [← hy]
        exact (f a).property
    have hle : Submodule.span F (L.val : Set (E P)) ≤
        LinearMap.range (LinearMap.mulRight F y) := by
      rw [Submodule.span_le, hL]
      intro x hx
      obtain ⟨a, rfl⟩ := (mem_orderMultiple_iff _ _).mp hx
      exact ⟨orderMap P a, rfl⟩
    rw [L.property.1.span_eq_top] at hle
    obtain ⟨z, hz⟩ := hle (Submodule.mem_top (x := 1))
    have hu : IsUnit y := IsUnit.of_mul_eq_one_right z hz
    exact ⟨hu.unit, by rw [hu.unit_spec, hL]⟩

private def scale (e : (E P)ˣ) (L : Lattices P) : Lattices P := by
  refine ⟨mulSubmodule P e L.val, ?_, ?_⟩
  · exact isLattice_map_equiv (Units.mulLeftLinearEquiv F (E P) e) L.val L.property.1
  · intro a x hx
    obtain ⟨y, hy, rfl⟩ := (mem_mulSubmodule_iff _ _ _).mp hx
    exact (mem_mulSubmodule_iff _ _ _).mpr
      ⟨_, L.property.2 a y hy, mul_left_comm _ _ _⟩

private theorem scale_one (L : Lattices P) : scale 1 L = L := by
  apply Subtype.ext
  ext x
  change x ∈ mulSubmodule P (↑(1 : (E P)ˣ)) L.val ↔ _
  simp [mem_mulSubmodule_iff]

private theorem scale_mul (a b : (E P)ˣ) (L : Lattices P) :
    scale (a * b) L = scale a (scale b L) := by
  apply Subtype.ext
  ext x
  change x ∈ mulSubmodule P (↑(a * b)) L.val ↔
    x ∈ mulSubmodule P a (mulSubmodule P b L.val)
  simp only [mem_mulSubmodule_iff, Units.val_mul, mul_assoc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

private def action (P : Polynomial O) : (E P)ˣ →* Equiv.Perm (Lattices P) where
  toFun e :=
    { toFun := scale e
      invFun := scale e⁻¹
      left_inv := fun L => by rw [← scale_mul, inv_mul_cancel, scale_one]
      right_inv := fun L => by rw [← scale_mul, mul_inv_cancel, scale_one] }
  map_one' := Equiv.ext scale_one
  map_mul' a b := Equiv.ext (scale_mul a b)

private theorem integral_trivial (P : Polynomial O) : orderUnits P ≤ (action P).ker := by
  rintro _ ⟨a, rfl⟩
  apply Equiv.ext
  intro L
  apply Subtype.ext
  ext x
  change x ∈ mulSubmodule P (orderMap P a) L.val ↔ x ∈ L.val
  rw [mem_mulSubmodule_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact L.property.2 _ y hy
  · intro hx
    refine ⟨_, L.property.2 (↑a⁻¹) x hx, ?_⟩
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

private theorem points {n : ℕ} {γ : Matrix (Fin n) (Fin n) O}
    (φ : (Fin n → F) ≃ₗ[F] E P)
    (hm : ∀ g : GL (Fin n) F, (g : Grassmannian k n) ∈ springerPoints γ ↔
      IsBLattice P (transportLattice P φ g))
    (hs : ∀ L : Submodule O (E P), IsBLattice P L → ∃ g, transportLattice P φ g = L) :
    ∃ A : ↥(springerPoints γ) ≃ Lattices P,
      ∀ (g : GL (Fin n) F) (hg : (g : Grassmannian k n) ∈ springerPoints γ),
        (A ⟨g, hg⟩).val = transportLattice P φ g := by
  obtain ⟨s, h⟩ := (QuotientGroup.mk_surjective (s := integralGL k n)).hasRightInverse
  let a : ↥(springerPoints γ) → Lattices P := fun x =>
    ⟨transportLattice P φ (s x.val), (hm _).mp (by rw [h x.val]; exact x.property)⟩
  have ha (g : GL (Fin n) F) (hg : (g : Grassmannian k n) ∈ springerPoints γ) :
      (a ⟨g, hg⟩).val = transportLattice P φ g :=
    (transportLattice_eq_iff φ _ _).mpr ((latticeOf_eq_iff _ _).mpr (h _))
  refine ⟨Equiv.ofBijective a ⟨?_, ?_⟩, ha⟩
  · intro x y he
    apply Subtype.ext
    exact (h x.val).symm.trans (((latticeOf_eq_iff _ _).mp
      ((transportLattice_eq_iff φ _ _).mp (congrArg Subtype.val he))).trans (h y.val))
  · intro L
    obtain ⟨g, hg⟩ := hs L.val L.property
    have hmem := (hm g).mpr (hg.symm ▸ L.property)
    exact ⟨⟨g, hmem⟩, Subtype.ext ((ha g hmem).trans hg)⟩

end PointRealization

open PointRealization

/-- Realize the affine Springer fibre of a monic polynomial with its regular
locus and the action of generic units modulo integral units. -/
theorem pointRealization : PointRealizationStatement.{u} := by
  intro k _ P hP
  obtain ⟨n, γ, hn, hγ, hr⟩ := exists_matrix hP
  refine ⟨n, γ, hn, hγ, hr, ?_⟩
  subst P
  obtain ⟨⟨φ, hφ⟩, h⟩ := springerLattice k n γ hr
  obtain ⟨hm, hs, hreg⟩ := h φ hφ
  obtain ⟨A, ha⟩ := points φ hm hs
  obtain ⟨Ψ, _, _, hmul, Θ, hΘ⟩ := springerPicard k n γ hr φ hφ
  let μ := QuotientGroup.lift (orderUnits γ.charpoly) (action γ.charpoly)
    (integral_trivial γ.charpoly)
  refine ⟨φ, A, Ψ, Θ, μ, hφ, ha, ?_, hΘ, fun _ _ => rfl, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← rank_one_iff hP, ha]
    exact hreg g
  · intro e g hg
    let y := μ (QuotientGroup.mk e) (A ⟨g, hg⟩)
    let t := (Ψ e : GL (Fin n) (LaurentSeries k)) * g
    have hy : y.val = transportLattice γ.charpoly φ t := by
      change mulSubmodule γ.charpoly e (A ⟨g, hg⟩).val = _
      rw [ha, ← hmul]
    have ht := (hm t).mpr (hy ▸ y.property)
    have heq : y = A ⟨t, ht⟩ := Subtype.ext (hy.trans (ha t ht).symm)
    exact congrArg Subtype.val (A.symm_apply_eq.mpr heq)

end Langlands.Ngo.LinearSpringer

import Langlands.GroupScheme.Rational.TorusOrderStatement
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # The determinant formula for the order of a torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
namespace TorusOrder

section Lattice

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {F : Module.End ℤ X} {q : ℕ}

theorem iterated (φ : X →+ Y) (h : ∀ x, φ (F x) = q • φ x) (m : ℕ) (x : X) :
    φ ((F ^ m) x) = q ^ m • φ x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, h, ih, smul_smul, pow_succ']

theorem injective [Module.Free ℤ X] {m : ℕ} (hF : F ^ m = 1) (h : 1 < q ^ m) :
    Function.Injective (q • LinearMap.id - F : Module.End ℤ X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change q • x - F x = 0 at hx
  have hp : ∀ i : ℕ, (F ^ i) x = q ^ i • x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, map_nsmul,
        ← sub_eq_zero.mp hx, smul_smul, pow_succ]
  by_contra hn
  have he : (1 : ℤ) • x = (↑(q ^ m) : ℤ) • x := by
    rw [one_smul, Nat.cast_smul_eq_nsmul]
    simpa [hF] using hp m
  have := smul_left_injective ℤ hn he
  exact (ne_of_lt h) (by exact_mod_cast this)

theorem card_dual {K : Type*} [Field K] [Finite K] (A : Type*) [AddCommGroup A] [Finite A]
    (h : ∀ x : A, Nat.card Kˣ • x = 0) :
    Nat.card (A →+ Additive Kˣ) = Nat.card A := by
  have : NeZero (Nat.card Kˣ) := ⟨Nat.card_pos.ne'⟩
  have : HasEnoughRootsOfUnity K (Nat.card Kˣ) := by
    apply HasEnoughRootsOfUnity.of_card_le
    exact Nat.card_le_card_of_injective
      (fun x : Kˣ => (⟨x, pow_card_eq_one'⟩ : rootsOfUnity (Nat.card Kˣ) K))
      (fun _ _ he => congrArg Subtype.val he)
  have hd : Monoid.exponent (Multiplicative A) ∣ Nat.card Kˣ :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => congrArg Multiplicative.ofAdd (h x.toAdd)
  have := HasEnoughRootsOfUnity.of_dvd K hd
  exact (Nat.card_congr AddMonoidHom.toMultiplicativeLeft).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) K)

theorem card_equivariant [Module.Free ℤ X] [Module.Finite ℤ X]
    {K : Type*} [Field K] [Finite K] {m : ℕ} (hF : F ^ m = 1) (hK : q ^ m = Nat.card K) :
    Nat.card {φ : X →+ Additive Kˣ // ∀ x, φ (F x) = q • φ x} =
      (LinearMap.det (q • LinearMap.id - F)).natAbs := by
  let D := q • LinearMap.id - F
  let N := LinearMap.range D
  have hq : 1 < q ^ m := hK.symm ▸ Finite.one_lt_card
  let e : X ≃ₗ[ℤ] N := LinearEquiv.ofInjective D (injective hF hq)
  have : Finite (X ⧸ N) := (Submodule.finiteQuotient_iff N).mpr e.finrank_eq.symm
  have hN : ∀ x : X, N.mkQ (F x) = q • N.mkQ x := by
    intro x
    rw [← map_nsmul]
    exact ((Submodule.Quotient.eq N).mpr ⟨x, rfl⟩).symm
  have hkill : ∀ y : X ⧸ N, Nat.card Kˣ • y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    have hh := iterated N.mkQ.toAddMonoidHom hN m x
    rw [hF, hK] at hh
    change N.mkQ x = Nat.card K • N.mkQ x at hh
    rw [Nat.card_units, ← add_left_inj (N.mkQ x), ← succ_nsmul,
      Nat.sub_add_cancel (Nat.card_pos (α := K)), ← hh, zero_add]
  let p : ((X ⧸ N) →+ Additive Kˣ) → {φ : X →+ Additive Kˣ // ∀ x, φ (F x) = q • φ x} :=
    fun ψ => ⟨ψ.comp N.mkQ.toAddMonoidHom, fun x => by
      change ψ (N.mkQ (F x)) = q • ψ (N.mkQ x)
      rw [hN, map_nsmul]⟩
  have hp : Function.Bijective p := by
    constructor
    · intro φ ψ h
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · rintro ⟨φ, hφ⟩
      have hle : N ≤ LinearMap.ker φ.toIntLinearMap := by
        rintro _ ⟨x, rfl⟩
        change φ (q • x - F x) = 0
        rw [map_sub, map_nsmul, hφ, sub_self]
      exact ⟨(N.liftQ _ hle).toAddMonoidHom, Subtype.ext (AddMonoidHom.ext fun _ => rfl)⟩
  exact (Nat.card_congr (Equiv.ofBijective p hp).symm).trans
    ((card_dual (K := K) _ hkill).trans (Submodule.natAbs_det_equiv N e).symm)

end Lattice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "X" => characterLattice T_K
local notation "F" => characterLattice.galoisRepresentation k K T
  (FiniteField.frobeniusAlgEquivOfAlgebraic k K)

open EquivariantCharacterValueDescent

/-- Evaluation identifies ground field points with homomorphisms satisfying
one equation for the generator of the Galois group. -/
theorem card_points (hT : IsSplitTorus (T_K).toGrp) :
    Nat.card (rationalPoints T.toGrp) =
      Nat.card {φ : X →+ Additive Kˣ // ∀ x, φ (F x) = Fintype.card k • φ x} := by
  have : Finite K := Module.finite_of_finite k
  have : IsAffine T.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus T.toGrp ⟨K, inferInstance, inferInstance, hT⟩
  let eval (t : Lie.AffinePoints T.toGrp k) : X →+ Additive Kˣ :=
    MonoidHom.toAdditiveRight
      ((Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
        (characterLattice.pointCharacters T_K _ (rationalBaseChangePoint k K T t)))
  have hval (t : Lie.AffinePoints T.toGrp k) (x : X) :
      (eval t x).toMul = Lie.characterValue x (rationalBaseChangePoint k K T t) := rfl
  have hF (t : Lie.AffinePoints T.toGrp k) (x : X) :
      eval t (F x) = Fintype.card k • eval t x := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [hval, characterValue_galoisRepresentation_rationalBaseChangePoint,
      toMul_nsmul, hval, Units.val_pow_eq_pow_val]
    rfl
  let p : Lie.AffinePoints T.toGrp k → {φ : X →+ Additive Kˣ //
      ∀ x, φ (F x) = Fintype.card k • φ x} := fun t => ⟨eval t, hF t⟩
  have hp : Function.Bijective p := by
    constructor
    · intro t u he
      have he' : eval t = eval u := congrArg Subtype.val he
      have hpt : rationalBaseChangePoint k K T t = rationalBaseChangePoint k K T u := by
        apply eq_of_characterValue_eq hT
        intro x
        rw [← hval, ← hval, he']
      apply GaloisPoint.extend_injective k K T.toGrp
      have hh := congrArg (Lie.affineBaseChangeEquiv k K T.toGrp K) hpt
      rw [affineBaseChangeEquiv_rationalBaseChangePoint,
        affineBaseChangeEquiv_rationalBaseChangePoint] at hh
      exact hh
    · rintro ⟨φ, hφ⟩
      have hg (σ : K ≃ₐ[k] K) (x : X) :
          ((φ (characterLattice.galoisRepresentation k K T σ x)).toMul : K) =
            σ ((φ x).toMul : K) := by
        obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).surjective σ
        rw [map_pow, iterated φ hφ, toMul_nsmul, Units.val_pow_eq_pow_val,
          AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      obtain ⟨t, ht⟩ := exists_rationalPoint_characterValue_eq_of_equivariant k K T hT φ hg
      exact ⟨t, Subtype.ext (AddMonoidHom.ext fun x => Additive.toMul.injective (ht x))⟩
  exact (Nat.card_congr (GaloisPointComparison.rationalCoeffEquiv k T.toGrp).toEquiv).trans
    (Nat.card_congr (Equiv.ofBijective p hp))

end TorusOrder

set_option backward.isDefEq.respectTransparency false in
/-- The order of a torus over a finite field from arithmetic Frobenius. -/
theorem torusOrder : TorusOrderStatement.{u} := by
  intro k K _ _ _ _ _ _ T hT
  have : Finite K := Module.finite_of_finite k
  let T' := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite
    (T := T') hT
  rw [TorusOrder.card_points k K T hT]
  apply TorusOrder.card_equivariant (m := Module.finrank k K)
  · rw [← map_pow, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, pow_orderOf_eq_one,
      map_one]
  · rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k) (V := K)]

end Langlands.GroupScheme

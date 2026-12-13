import Langlands.AbelianScheme.CMType.Ranks
import Langlands.AbelianScheme.CMTypeIntegralModelStatement

/-! # Lie ranks from integral characteristic polynomials -/

noncomputable section
open NumberField Module IsLocalRing Polynomial CategoryTheory AlgebraicGeometry
namespace Langlands.AbelianScheme.CM

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {O : Type} [Ring O]

/-- The action of an order on the Lie module over the original field. -/
def fieldAction (A : AbelianScheme (Spec (.of k))) (α : O →+* End A) :
    O →+* Module.End k (moduleSpecΓFunctor.obj A.Lie) where
  toFun x := (moduleSpecΓFunctor.map (lieOrderAction A α x).asHom).hom
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' x y := by rw [map_add]; rfl
  map_mul' x y := by rw [map_mul]; rfl

theorem range_rank (A : AbelianScheme (Spec (.of k))) (α : O →+* End A) (x : O) :
    finrank Γ(Spec (.of k), ⊤)
      (LinearMap.range (lieSectionOrderAction A α (Over.mk (𝟙 ⊤)) x)) =
    finrank k (LinearMap.range (fieldAction A α x)) := by
  let j : LinearMap.range (fieldAction A α x) ≃+
      LinearMap.range (lieSectionOrderAction A α (Over.mk (𝟙 ⊤)) x) := AddEquiv.refl _
  symm
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (Scheme.ΓSpecIso (.of k)).inv.hom j
    (ConcreteCategory.bijective_of_isIso _) (fun _ _ => rfl))

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The rank on the actual Lie sections of a special fibre is the number of
selected embeddings at which the idempotent is one, provided the generic and
special characteristic polynomials come from the same integral polynomial. -/
theorem special_rank (θ : ℂ →+* PadicAlgCl p) (Φ : Global.CMType L)
    (ρ : R →+* PadicAlgCl p) (hρ : ∀ a, (PadicAlgCl.valued p).v (ρ a) ≤ 1)
    (A : AbelianScheme (Spec (.of (ResidueField R)))) (α : 𝓞 L →+* End A)
    [Module.Finite (ResidueField R) (moduleSpecΓFunctor.obj A.Lie)]
    (x : 𝓞 L) (hx : (p : 𝓞 L) ∣ x ^ 2 - x) (P : R[X])
    (hP : P.map ρ = ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (θ (σ.val x))))
    (hs : P.map (residue R) = (fieldAction A α x).charpoly) :
    finrank Γ(Spec (.of (ResidueField R)), ⊤)
      (LinearMap.range (lieSectionOrderAction A α (Over.mk (𝟙 ⊤)) x)) =
    Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ x - 1 ∈ (Shimura.harrisPrime p θ σ).asIdeal} := by
  have hid : IsIdempotentElem (fieldAction A α x) := by
    obtain ⟨y, hy⟩ := hx
    have he := congrArg (fieldAction A α) hy
    rw [map_sub, map_pow, sq, map_mul, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul (ResidueField R), CharP.cast_eq_zero (ResidueField R) p,
      zero_smul] at he
    exact sub_eq_zero.mp he
  rw [range_rank, rank_idempotent _ hid, ← hs]
  exact residue_multiplicity θ Φ x ρ hρ P hP

end Langlands.AbelianScheme.CM

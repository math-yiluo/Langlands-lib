import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupScheme.Rational.UnipotentPointPowers
import Langlands.GroupTheory.NilpotentPowerSection

/-! # Conjugation of unipotent lifts

The uniqueness of homomorphic lifts on the adelic image of a unipotent group
forces the lifts to commute with conjugation by points of the covering. -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}

/-- Homomorphic lifts are unique on a group where the power by the order of the
finite central kernel is surjective. -/
theorem IsFiniteCentralCovering.eq_of_comp_eq_of_power_surjective (hπ : IsFiniteCentralCovering π)
    {H : Type w} [Group H] {j₁ j₂ : H →* E}
    (hpow : Function.Surjective fun x : H => x ^ Nat.card π.ker)
    (h : π.comp j₁ = π.comp j₂) : j₁ = j₂ := by
  let n := Nat.card π.ker
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hker (z : E) (hz : z ∈ π.ker) : z ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (π.ker.orderOf_dvd_natCard hz)
  ext x
  obtain ⟨y, rfl⟩ := hpow x
  rw [map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n π hπ.ker_le_center hker (DFunLike.congr_fun h y)

/-- Positive powers are surjective on the adelic image of an affine, locally finite type
unipotent group. -/
theorem pow_surjective_adelicImage_of_isUnipotent [IsAffine U.X.left] (i : U ⟶ G)
    (hU : IsUnipotent U) (hft : LocallyOfFiniteType U.X.hom) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : (AdelicGroupPoints.map F U G i).toMonoidHom.range => x ^ n) := by
  obtain ⟨q, hq⟩ := unipotentPointPowers F U hU (isAffineHom_of_isAffine _) hft n hn
  let m := (AdelicGroupPoints.map F U G i).toMonoidHom
  rintro ⟨_, y, rfl⟩
  let root : AdelicGroupPoints F U := y ≫ q
  have hroot : root ^ n = y :=
    (hq (CommAlgCat.of F (AdeleRing (𝓞 F) F)) y).1
  refine ⟨⟨m root, root, rfl⟩, Subtype.ext ?_⟩
  change m root ^ n = m y
  rw [← map_pow, hroot]

/-- If the projection of a covering element conjugates an adelic unipotent image into a
subgroup with a homomorphic lift, then conjugation by that element transports the source
lift to the target lift on the conjugated image. -/
def CoverUnipotentConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G U : GroupScheme (Spec (CommRingCat.of F))) [IsAffine U.X.left] (i : U ⟶ G),
    IsUnipotent U → LocallyOfFiniteType U.X.hom →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] (π : E →* AdelicGroupPoints F G),
      IsFiniteCentralCovering π →
    let N := (AdelicGroupPoints.map F U G i).toMonoidHom.range
    ∀ (N' : Subgroup (AdelicGroupPoints F G))
      (j : N →* E) (j' : N' →* E),
      (∀ x, π (j x) = x.val) → (∀ x, π (j' x) = x.val) →
    ∀ (g : E),
      let conjugate := (MulAut.conj (π g)).toMonoidHom
      ∀ (hc : ∀ x : N, conjugate x.val ∈ N') (x : N),
        g * j x * g⁻¹ = j' (⟨conjugate x.val, hc x⟩ : N')

theorem coverUnipotentConjugation : CoverUnipotentConjugationStatement.{u, v} := by
  intro F _ _ G U _ i hU hft E _ _ π hπ N N' j j' hj hj' g conjugate hc x
  let c : N →* N' := (conjugate.comp N.subtype).codRestrict N' hc
  let j₁ := (MulAut.conj g).toMonoidHom.comp j
  let j₂ := j'.comp c
  have heq : π.comp j₁ = π.comp j₂ := by
    apply MonoidHom.ext
    intro y
    change π (g * j y * g⁻¹) = π (j' (c y))
    rw [map_mul, map_mul, map_inv, hj, hj']
    rfl
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hpow := pow_surjective_adelicImage_of_isUnipotent i hU hft (Nat.card π.ker) Nat.card_pos
  exact DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hpow heq) x

end Langlands.Covering.CentralCover

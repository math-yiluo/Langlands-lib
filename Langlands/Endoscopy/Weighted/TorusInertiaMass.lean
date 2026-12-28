import Langlands.Endoscopy.Weighted.TorusArithmeticOrder
import Langlands.Endoscopy.Weighted.TorusInertiaProduct
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # The torsion contribution to the comparison of compact torus orders -/

noncomputable section
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme Langlands.Ngo.Nonstandard
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.Henniart.Laumon
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.TorusIndex
open CentralProjection LieSumData

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
local notation "Ω" => SeparableClosure F
local notation "ρ" => characterLattice.galoisRepresentation F Ω T
local notation "I" => separableInertia F

abbrev arithmeticMap (φ : Gal(Ω/F)) := difference ρ I φ (Nat.card 𝓀[F])

/-- Order of the subgroup of inertia coinvariants on which `φ` acts by `q`. -/
def torsionOrder (φ : Gal(Ω/F)) : ℕ := Nat.card (LinearMap.ker (arithmeticMap T φ))

include hT in
theorem torsionOrder_pos (φ : Gal(Ω/F)) : 0 < torsionOrder T φ := by
  have : Module.Finite ℤ (geometricCharacters T) :=
    (GaloisPinningData.isSplitTorus_separableClosure T hT).finite_characterLattice
  obtain ⟨m,hm,h⟩ := character_period T hT φ
  have : Finite (LinearMap.ker (arithmeticMap T φ)) :=
    finite_kernel ρ I φ (Nat.card 𝓀[F]) hm (one_lt_natCard 𝓀[F]) h
  exact Nat.card_pos

include hT in
theorem torsionOrder_one (φ : Gal(Ω/F))
    (hi : ∀ i : I, ∀ x, ρ i.val x = x) : torsionOrder T φ = 1 := by
  have : Module.Free ℤ (geometricCharacters T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite
      (GaloisPinningData.isSplitTorus_separableClosure T hT)).1
  have : HasUniqueDiv (geometricCharacters T) := .of_isTorsionFree ℤ _
  let s : Coinvariants (restriction ρ I) →ₗ[ℤ] geometricCharacters T :=
    Coinvariants.lift _ LinearMap.id (fun i => LinearMap.ext (hi i))
  obtain ⟨m,hm,h⟩ := character_period T hT φ
  have hq := one_lt_natCard 𝓀[F]
  have hz (z : LinearMap.ker (arithmeticMap T φ)) : z = 0 := by
    have hk := kernel_killed ρ I φ (Nat.card 𝓀[F]) hm hq h z
    have he : (Nat.card 𝓀[F] ^ m - 1) • z.val = 0 := congrArg Subtype.val hk
    apply Subtype.ext
    change z.val = 0
    obtain ⟨x,hx⟩ := Coinvariants.mk_surjective (restriction ρ I) z.val
    rw [← hx] at he ⊢
    have hx0 := congrArg s he
    rw [map_nsmul, map_zero] at hx0
    have hx' : x = 0 := (nsmul_eq_zero_iff_right (Nat.sub_pos_of_lt
      (Nat.one_lt_pow hm.ne' hq)).ne').mp hx0
    rw [hx', map_zero]
  have : Subsingleton (LinearMap.ker (arithmeticMap T φ)) :=
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact Nat.card_unique

variable [IsAffine T.X.left] {φ : Gal(SeparableClosure F/F)}

theorem arithmetic_ratio
    (hφ : SepClosed.absoluteResidueHom F Ω φ = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    linearRatio (arithmeticMap T φ) = (torsionOrder T φ : ℝ≥0) / compactOrder T hT := by
  unfold linearRatio
  rw [compactOrder_eq T hT hφ, Nat.card_congr (cokernelEquiv ρ I φ (Nat.card 𝓀[F])).toEquiv]
  rfl

variable {T} {Z W : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine Z.X.left] [IsAffine W.X.left] (hZ : IsTorus Z.toGrp) (hW : IsTorus W.toGrp)
  (e : ProductIsogeny (characterLattice.galoisRepresentation F (SeparableClosure F) T)
    (characterLattice.galoisRepresentation F (SeparableClosure F) Z)
    (characterLattice.galoisRepresentation F (SeparableClosure F) W))

include e in
theorem ProductIsogeny.order_identity
    (hφ : SepClosed.absoluteResidueHom F Ω φ = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    compactOrder T hT * (torsionOrder Z φ * torsionOrder W φ) =
      torsionOrder T φ * (compactOrder Z hZ * compactOrder W hW) := by
  have : Module.Finite ℤ (geometricCharacters T) :=
    (GaloisPinningData.isSplitTorus_separableClosure T hT).finite_characterLattice
  have : Module.Finite ℤ (geometricCharacters Z) :=
    (GaloisPinningData.isSplitTorus_separableClosure Z hZ).finite_characterLattice
  have : Module.Finite ℤ (geometricCharacters W) :=
    (GaloisPinningData.isSplitTorus_separableClosure W hW).finite_characterLattice
  have hr := e.ratio I φ (Nat.card 𝓀[F])
  change linearRatio (arithmeticMap T φ) = linearRatio (arithmeticMap Z φ) *
    linearRatio (arithmeticMap W φ) at hr
  rw [arithmetic_ratio T hT hφ, arithmetic_ratio Z hZ hφ, arithmetic_ratio W hW hφ,
    div_mul_div_comm, div_eq_div_iff (Nat.cast_ne_zero.mpr (compactOrder_pos hT).ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr (compactOrder_pos hZ).ne')
        (Nat.cast_ne_zero.mpr (compactOrder_pos hW).ne'))] at hr
  rw [mul_comm (compactOrder T hT)]
  exact_mod_cast hr.symm

include e in
theorem ProductIsogeny.order_ratio
    (hφ : SepClosed.absoluteResidueHom F Ω φ = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    (compactOrder T hT : ℂ) / ((compactOrder Z hZ : ℂ) * compactOrder W hW) =
      (torsionOrder T φ : ℂ) / ((torsionOrder Z φ : ℂ) * torsionOrder W φ) := by
  rw [div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (compactOrder_pos hZ).ne')
      (Nat.cast_ne_zero.mpr (compactOrder_pos hW).ne'))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (torsionOrder_pos Z hZ φ).ne')
      (Nat.cast_ne_zero.mpr (torsionOrder_pos W hW φ).ne'))]
  exact_mod_cast e.order_identity hT hZ hW hφ

end Langlands.Endoscopy.Weighted.TorusIndex

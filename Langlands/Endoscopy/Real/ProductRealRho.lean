import Langlands.Endoscopy.Real.ProductRealScalar
import Langlands.Representation.RealReductive.CartanOccurrenceCentralCharacter

/-! # Central values of genuine elliptic Cartan characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization

open RealReductive RealReductive.RealReductiveGroup

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {η : R.rhoCover 𝔥 P →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}

/-- A genuine character on any lift of a central point differs from its
canonical central value by exactly the second coordinate of the lift. -/
theorem centralLift_value (hc : R.IsConnectedRealPoints)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P η) (z : R.cartanCentralSubgroup 𝔥)
    (x : R.rhoCover 𝔥 P) (hx : x.val.1 = z.val) :
    (η x : ℂ) = (rhoCoverCentralCharacter hc η z : ℂ) * (x.val.2 : ℂ) := by
  let hI := connectedRealPointsInnerType A G R hc
  let y := rhoCoverCentralLift hI P z
  change (η x : ℂ) = (η y : ℂ) * (x.val.2 : ℂ)
  have hs := (R.mem_rhoCover 𝔥).mp x.property
  rw [hx, rhoSquareCharacter_eq_one_of_mem_cartanCentralSubgroup hI z] at hs
  have he : (x.val.2 : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hs]; rfl
  rcases sq_eq_one_iff.mp he with he | he
  · rw [he, mul_one, show x = y from Subtype.ext (Prod.ext hx (Units.ext he))]
  · have hn : η x = -η y := hg.2 y x hx (Units.ext he)
    rw [hn, he, mul_neg_one]; rfl

/-- Evaluate the central character at an exponential by subtracting the
half sum of positive roots from the differential on the cover. -/
theorem centralCharacter_exp (hc : R.IsConnectedRealPoints)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P η) (hd : R.IsRhoCoverDifferential 𝔥 P η lam)
    (z : R.cartanCentralSubgroup 𝔥) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : R.cartanZeroExp 𝔥 Y = (z.val : R.zeroGroup)) :
    (rhoCoverCentralCharacter hc η z : ℂ) = Complex.exp
      (lam (R.cartanZeroToCartan 𝔥 Y) - R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y)) := by
  have h := hd 1 Y
  unfold rhoCoverExtend rhoCoverCurve at h
  rw [map_one, Units.val_one, one_mul] at h
  rw [Complex.exp_sub, eq_div_iff (Complex.exp_ne_zero _)]
  split at h
  · next hp =>
      have h₁ : (hp.choose.val.1 : R.zeroGroup) = 1 * R.cartanZeroExp 𝔥 Y :=
        congrArg Prod.fst hp.choose_spec
      have h₂ : (hp.choose.val.2 : ℂ) =
          1 * Complex.exp (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y)) :=
        congrArg Prod.snd hp.choose_spec
      rw [one_mul] at h₁
      rw [one_mul] at h₂
      exact (congrArg ((rhoCoverCentralCharacter hc η z : ℂ) * ·) h₂.symm).trans
        ((centralLift_value hc hg z hp.choose (Subtype.ext (h₁.trans hY))).symm.trans h)
  · exact (Complex.exp_ne_zero _ h.symm).elim

open CM
open scoped Classical
variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

/-- Infinitesimal coordinates at a logarithm of a scalar. Each plane may
occur with either orientation, and the shift is in increasing root order. -/
structure ScalarLog (s : Shape) (k : s.I → ℕ) (a : ℂˣ) (l r : ℂ) where
  coord : Fin (s.NO / 2) → ℂ
  scalar : ∀ j, Complex.exp (coord j) = a
  place : Orthogonal s ↪ Fin (s.NO / 2)
  flip : Orthogonal s → Bool
  parameter : l = ∑ i : Orthogonal s, ((k i.val / 2 : ℕ) : ℂ) *
    (if flip i then -coord (place i) else coord (place i))
  shift : r = ∑ j : Fin (s.NO / 2), ((j.val + s.NO % 2 : ℕ) : ℂ) * coord j

private theorem exp_coordinates {ι : Type*} [Fintype ι] (m : ι → ℕ) (c : ι → ℂ)
    (a : ℂˣ) (he : ∀ j, Complex.exp (c j) = a) :
    Complex.exp (∑ j, (m j : ℂ) * c j) = (a : ℂ) ^ (∑ j, m j) := by
  rw [Complex.exp_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [Complex.exp_nat_mul, he]

theorem ScalarLog.value (hx : Discrete D x k) {a : ℂˣ} {l r : ℂ}
    (L : ScalarLog s k a l r) (ha : a ^ 2 = 1) :
    Complex.exp (l - r) = ((a ^ scalarHalf x / a ^ s.rhoSum : ℂˣ) : ℂ) := by
  have hi : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  rw [Complex.exp_sub, hx.scalarHalf_eq, Shape.rhoSum,
    Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  congr 1
  · rw [L.parameter]
    refine exp_coordinates (fun i : Orthogonal s => k i.val / 2)
      (fun i => if L.flip i then -L.coord (L.place i) else L.coord (L.place i)) a ?_
    intro i
    split
    · rw [Complex.exp_neg, L.scalar, ← Units.val_inv_eq_inv_val, hi]
    · exact L.scalar _
  · rw [L.shift]
    exact exp_coordinates (fun j : Fin (s.NO / 2) => j.val + s.NO % 2) L.coord a L.scalar

/-- The actual central character of the cover gives the scalar test on every
central Cartan element admitting such a logarithm. -/
theorem centralCharacter_scalar (hx : Discrete D x k) (hc : R.IsConnectedRealPoints)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P η) (hd : R.IsRhoCoverDifferential 𝔥 P η lam)
    (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1) (t : D.Z)
    (z : R.cartanCentralSubgroup 𝔥) (Y : R.cartanZeroLieAlgebra 𝔥)
    (hY : R.cartanZeroExp 𝔥 Y = (z.val : R.zeroGroup))
    (L : ScalarLog s k (a t) (lam (R.cartanZeroToCartan 𝔥 Y))
      (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y))) :
    rhoCoverCentralCharacter hc η z = scalarCentre s a x t := by
  apply Units.ext
  rw [centralCharacter_exp hc hg hd z Y hY, L.value hx (by
    rw [← MonoidHom.pow_apply, ha, MonoidHom.one_apply])]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization

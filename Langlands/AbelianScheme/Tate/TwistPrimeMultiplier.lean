import Langlands.AbelianScheme.Tate.AdelicPrimeScalars
import Langlands.AbelianScheme.Tate.TwistPrimeAwaySplit
import Langlands.AbelianScheme.Tate.TwistRationalPrimeMonodromy
import Langlands.AbelianScheme.Tate.TwistSectionTransport
import Langlands.AbelianScheme.Tate.PrimeTwistNormalization
import Langlands.AbelianScheme.Tate.TwistRankProof

/-! # Local multiplier of the full Tate twist -/

noncomputable section
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.TateTwist.Geometry

open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme (mu)
open Langlands.GroupScheme.Tate (Index)

universe u
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (p : ℕ) [Fact p.Prime]

/-- The action raises roots of unity of every prime power order to the
specified power, in additive notation for the twist. -/
def HasTwistExponent (g : FundamentalGroup s hs) (q : ℕ) : Prop :=
  ∀ (n : ℕ) [IsFinite (mu S (p ^ n)).X.hom] [Etale (mu S (p ^ n)).X.hom]
    (x : Level Ω (p ^ n)), levelMonodromy s hs (p ^ n) g x = q • x

private theorem rationalPrimeMonodromy_eq_nsmul
    [hμfin : ∀ n : ℕ, IsFinite (mu S (p ^ n)).X.hom]
    [hμet : ∀ n : ℕ, Etale (mu S (p ^ n)).X.hom]
    (g : FundamentalGroup s hs) (q : ℕ) (h : HasTwistExponent s hs p g q)
    (x : Rational Ω p) :
    rationalPrimeMonodromy s hs p (hμfin := hμfin) (hμet := hμet) g x = q • x := by
  have hi (y : Integral Ω p) :
      primeMonodromyHom s hs p (hμfin := hμfin) (hμet := hμet) g y = q • y := by
    apply Subtype.ext
    funext n
    change levelMonodromy s hs (p ^ n) g (evaluation Ω p n y) = evaluation Ω p n (q • y)
    rw [h n, map_nsmul]
  induction x using TensorProduct.inductionOn with
  | tmul t y =>
    change t ⊗ₜ[ℤ_[p]] primeMonodromyHom s hs p (hμfin := hμfin) (hμet := hμet) g y = _
    rw [hi]
    exact map_nsmul (TensorProduct.mk ℤ_[p] ℚ_[p] (Integral Ω p) t) q y
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

private local instance (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

variable (v : Global.FinitePlace ℚ)
  [hμfin : ∀ n : Index (fun _ => True), IsFinite (mu S n.val).X.hom]
  [hμet : ∀ n : Index (fun _ => True), Etale (mu S n.val).X.hom]

local notation "ℓ" => (Rat.HeightOneSpectrum.primesEquiv v).val
local notation "Af" => Global.FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)
local notation "R" => Γ((Over.mk s).left, ⊤)

set_option maxHeartbeats 800000 in
/-- The local component of an adelic scalar acting as twist monodromy is
determined by the common exponent at the corresponding prime powers. -/
theorem local_multiplier_of_twistExponent [IsAlgClosed Ω] [CharZero Ω]
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    (g : FundamentalGroup s hs) (q : ℕ) (hg : HasTwistExponent s hs ℓ g q)
    (a : Af) (ha : letI := Divisibility.finiteAdeleModule R P h
      ∀ x : Divisibility.Rational R P,
        sectionFiniteAdeleRepresentation P (hμfin := hμfin) (hμet := hμet) h g x = a • x) :
    a v = q := by
  let := Divisibility.finiteAdeleModule R P h
  let := Divisibility.finiteAdeleModule Ω P h
  let E := sectionFiniteAdeleEquiv s P h
  have hfull (x : Divisibility.RationalFull Ω) :
      rationalFullMonodromy s hs hμfin hμet g x = a • x := by
    obtain ⟨y, rfl⟩ := E.surjective x
    have hy := ha y
    change E.symm (rationalFullMonodromy s hs hμfin hμet g (E y)) = a • y at hy
    rw [← E.map_smul, ← hy, E.apply_symm_apply]
  let b := Classical.choice (integralRankOne Ω ℓ inferInstance (by exact_mod_cast
    (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero))
  let e := primeTwistTrivialization ℓ b
  let split := Divisibility.rationalPrimeAwayEquiv Ω ℓ
  let x := split.symm (e 1, 0)
  let y := Divisibility.rationalFullToPrime Ω ℓ x
  have hy : y ≠ 0 := by
    have hxy : y = e 1 := congrArg Prod.fst (split.apply_symm_apply (e 1, 0))
    rw [hxy]
    exact (map_ne_zero_iff e e.injective).mpr one_ne_zero
  have he := rationalFullToPrime_monodromy s hs ℓ hμfin hμet g x
  rw [hfull, rationalPrimeMonodromy_eq_nsmul s hs ℓ
    (hμfin := fun n => hμfin (Divisibility.primePowerIndex P ℓ (fun _ => trivial) n))
    (hμet := fun n => hμet (Divisibility.primePowerIndex P ℓ (fun _ => trivial) n)) g q hg] at he
  change Divisibility.rationalFullToPrime Ω ℓ (Divisibility.rationalScalarAction Ω P
    ((Global.RationalProfiniteIntegerAdeleComparison.rationalEquiv h).symm a) x) = q • y at he
  rw [Divisibility.rationalFullToPrime_scalarAction,
    Global.RationalProfiniteIntegerAdeleComparison.rationalEquiv_symm_toPadic,
    ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at he
  apply (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective
  rw [map_natCast]
  exact smul_left_injective ℚ_[ℓ] hy he

end Langlands.TateTwist.Geometry

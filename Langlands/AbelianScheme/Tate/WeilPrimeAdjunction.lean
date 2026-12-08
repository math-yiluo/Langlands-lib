import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AbelianScheme.Tate.WeilPrimeAwaySplit
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof

/-!
# Adjunction for prime-adic rational Weil pairings
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open Langlands.Rationalization

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

universe u

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S]
  {X : AbelianScheme S} (W : DualWitness X)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)
  (p : ℕ) [Fact p.Prime]

local notation "DX" => W.dual P
local notation "dual₀" => dualHom0 P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.hasDual (W.additivity P W)
  W.inverseBundle W.evaluation W.inverseBundle W.evaluation W.geometry W.geometry
local notation "primeForm" => primeRationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T p
local notation "fullForm" => rationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T
local notation "fullPair" => rationalWeilBilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.inverseBundle W.evaluation compatibility T (fun _ => True)

/-- A rational compatibility equation with the dual induces the corresponding
adjunction for the prime component of the Weil pairing. -/
theorem primeWeilAlongHom0_adjoint
    (lam : Hom0 X DX) (f g : Hom0 X X)
    (h : Rationalization.comp X DX DX lam ((dual₀) f) =
      Rationalization.comp X X DX g lam)
    (x y : Tate.PrimeAdic.Rational X T p) :
    primeForm lam (Tate.PrimeAdic.rationalHomMap T p f x) y =
      primeForm lam x (Tate.PrimeAdic.rationalHomMap T p g y) := by
  obtain ⟨x, rfl⟩ := Tate.PrimeComparison.rationalFullToPrime_surjective T p X x
  obtain ⟨y, rfl⟩ := Tate.PrimeComparison.rationalFullToPrime_surjective T p X y
  let R : Hom0 X X →ₗ[ℚ] (Tate.RationalFull X T →ₗ[ℚ] Tate.RationalFull X T) :=
    Tate.rationalHomMap T (fun _ => True)
  let R' : Hom0 X DX →ₗ[ℚ] (Tate.RationalFull X T →ₗ[ℚ] Tate.RationalFull DX T) :=
    Tate.rationalHomMap T (fun _ => True)
  let Rdual : Hom0 DX DX →ₗ[ℚ] (Tate.RationalFull DX T →ₗ[ℚ] Tate.RationalFull DX T) :=
    Tate.rationalHomMap T (fun _ => True)
  have hmap : Rdual ((dual₀) f) (R' lam y) = R' lam (R g y) := by
    have h' := congrArg (fun z : Hom0 X DX => R' z y) h
    have hf := LinearMap.congr_fun
      (Tate.rationalHomMap_comp T (fun _ => True) lam ((dual₀) f)) y
    have hg := LinearMap.congr_fun (Tate.rationalHomMap_comp T (fun _ => True) g lam) y
    exact hf.symm.trans (h'.trans hg)
  have hfull : fullForm lam (fun _ => True) (R f x) y =
      fullForm lam (fun _ => True) x (R g y) := by
    change fullPair (R f x) (R' lam y) = fullPair x (R' lam (R g y))
    have hnat : fullPair (R f x) (R' lam y) = fullPair x (Rdual ((dual₀) f) (R' lam y)) :=
      rationalWeilBilinearMap_rationalHomMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.hasDual
        W.inverseBundle W.evaluation W.inverseBundle W.evaluation compatibility T
        (fun _ => True) W.geometry W.geometry (W.additivity P W) f x (R' lam y)
    exact hnat.trans (congrArg (fullPair x) hmap)
  have hp := congrArg (TateTwist.Divisibility.rationalFullToPrime Γ(T.left, ⊤) p) hfull
  have hsplit (a b : Tate.RationalFull X T) :
      TateTwist.Divisibility.rationalFullToPrime Γ(T.left, ⊤) p (fullForm lam (fun _ => True) a b) =
        primeForm lam (Tate.PrimeComparison.rationalFullToPrime X T p a)
          (Tate.PrimeComparison.rationalFullToPrime X T p b) :=
    rationalFullToPrime_rationalWeilAlongHom0BilinearMap P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
      W.inverseBundle W.evaluation compatibility T p lam a b
  rw [hsplit (R f x) y, hsplit x (R g y)] at hp
  dsimp only [R] at hp
  rw [Tate.PrimeComparison.rationalFullToPrime_homMap,
    Tate.PrimeComparison.rationalFullToPrime_homMap] at hp
  exact hp

/-- Express the prime-adic Weil form as a scalar-valued form by choosing a
trivialization of its target twist. -/
def primeScalarWeilForm (lam : Hom0 X DX) (t : ℚ_[p] ≃ₗ[ℚ_[p]] TateTwist.Rational Γ(T.left, ⊤) p) :
    LinearMap.BilinForm ℚ_[p] (Tate.PrimeAdic.Rational X T p) :=
  LinearMap.compr₂ (primeForm lam) t.symm.toLinearMap

theorem primeScalarWeilForm_apply
    (lam : Hom0 X DX) (t : ℚ_[p] ≃ₗ[ℚ_[p]] TateTwist.Rational Γ(T.left, ⊤) p)
    (x y : Tate.PrimeAdic.Rational X T p) :
    primeScalarWeilForm P W compatibility T p lam t x y = t.symm (primeForm lam x y) :=
  rfl

end Langlands.AbelianScheme.PolarizedFiniteLevel

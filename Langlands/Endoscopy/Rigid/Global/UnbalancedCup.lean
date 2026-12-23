import Langlands.GroupTheory.CocycleExtension
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Topology.LocallyConstant.Basic

/-! # The unbalanced cup product in degrees three and minus one

Kaletha, *Rigid inner forms of real and p-adic groups*, §4.3,
specialized to the degrees used for finite band classes in
*Global rigid inner forms*, §3.2. We use multiplicative notation.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Filter Topology

variable {G Q : Type*} [Group G] [Group Q] [Fintype Q]
    (π : G →* Q) (A B : Type*) [CommGroup A] [CommGroup B]
    [MulDistribMulAction G A] [MulDistribMulAction G B]

/-- The translates of a degree minus one cycle, paired against the left
coefficient module. The norm of the cycle acts trivially. -/
structure CupPairing where
  pair : Q → A →* B
  equivariant : ∀ (σ : G) q x, pair (π σ * q) (σ • x) = σ • pair q x
  norm : ∀ x, ∏ q, pair q x = 1

variable {π A B}

namespace CupPairing

variable (P : CupPairing π A B)

/-- Contract a family indexed by the last variable with the translated cycle. -/
def contract (q : Q) (f : Q → A) : B := ∏ r, P.pair (q * r) (f r)

theorem contract_mul (q : Q) (f g : Q → A) :
    P.contract q (fun r => f r * g r) = P.contract q f * P.contract q g := by
  simp only [contract, map_mul, Finset.prod_mul_distrib]

theorem contract_const (q : Q) (x : A) : P.contract q (fun _ => x) = 1 := by
  rw [← P.norm x]
  exact Fintype.prod_equiv (Equiv.mulLeft q) _ _ (fun _ => rfl)

theorem contract_shift (q t : Q) (f : Q → A) :
    P.contract (q * t) (fun r => f (t * r)) = P.contract q f := by
  unfold contract
  apply Fintype.prod_equiv (Equiv.mulLeft t)
  intro r
  rw [mul_assoc]
  rfl

theorem contract_smul (σ : G) (q : Q) (f : Q → A) :
    P.contract (π σ * q) (fun r => σ • f r) = σ • P.contract q f := by
  simp only [contract, mul_assoc, P.equivariant, Finset.smul_prod']

/-- Inhomogeneous cup product with the degree minus one cycle. The last two
arguments of the degree three cochain factor through the finite group. -/
def cup (f : G → Q → Q → A) (g : G × G) : B :=
  P.contract (π g.1 * π g.2) (f g.1 (π g.2))

/-- The differential identity for a three-cocycle. -/
theorem cup_cocycle (f : G → Q → Q → A)
    (hf : ∀ (σ τ : G) q r, σ • f τ q r * f σ (π τ * q) r * f σ (π τ) q =
      f (σ * τ) q r * f σ (π τ) (q * r)) : groupCohomology.IsMulCocycle₂ (P.cup f) := by
  intro σ τ υ
  have h := congrArg (P.contract (π σ * π τ * π υ)) (funext (hf σ τ (π υ)))
  simp only [contract_mul, contract_const, mul_one, contract_shift] at h
  rw [mul_assoc (π σ), contract_smul] at h
  simpa only [cup, map_mul, mul_assoc] using h.symm

/-- The continuous cochain comparison will use this lower-degree contraction. -/
def oneCochain (k : Q → Q → A) (σ : G) : B := P.contract (π σ) (k (π σ))

theorem cup_change {f f' : G → Q → Q → A} (k : Q → Q → A)
    (hk : ∀ (σ : G) q r, f σ q r * k (π σ * q) r * k (π σ) q =
      k (π σ) (q * r) * (σ • k q r) * f' σ q r) (σ τ : G) :
    P.cup f (σ, τ) * P.oneCochain k (σ * τ) =
      P.oneCochain k σ * (σ • P.oneCochain k τ) * P.cup f' (σ, τ) := by
  have h := congrArg (P.contract (π σ * π τ)) (funext (hk σ (π τ)))
  simpa only [contract_mul, contract_const, mul_one, contract_shift, contract_smul,
    cup, oneCochain, map_mul] using h

/-- Normalized cocycle of the unbalanced cup product. -/
def cocycle (f : G → Q → Q → A)
    (hf : ∀ (σ τ : G) q r, σ • f τ q r * f σ (π τ * q) r * f σ (π τ) q =
      f (σ * τ) q r * f σ (π τ) (q * r)) (h1 : ∀ r, f 1 1 r = 1) :
    NormalizedTwoCocycle G B where
  toFun := P.cup f
  cocycle := P.cup_cocycle f hf
  normalized := by simp only [cup, map_one, funext h1, contract_const]

variable [TopologicalSpace G] [TopologicalSpace B]

theorem continuous_cup (hπ : IsLocallyConstant π) (f : G → Q → Q → A)
    (hf : ∀ q r, IsLocallyConstant fun σ => f σ q r) : Continuous (P.cup f) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hh : ∀ᶠ y : G × G in 𝓝 g, ∀ r, f y.1 (π g.2) r = f g.1 (π g.2) r :=
    eventually_all.mpr fun r => (continuous_fst.tendsto g).eventually
      ((hf (π g.2) r).eventually_eq g.1)
  filter_upwards [(continuous_fst.tendsto g).eventually (hπ.eventually_eq g.1),
    (continuous_snd.tendsto g).eventually (hπ.eventually_eq g.2), hh] with y h₁ h₂ h₃
  simp only [cup, h₁, h₂, funext h₃]

theorem continuous_oneCochain (hπ : IsLocallyConstant π) (k : Q → Q → A) :
    Continuous (P.oneCochain k) :=
  (hπ.comp (fun q => P.contract q (k q))).continuous

end CupPairing

end Langlands.Endoscopy.Rigid.Global

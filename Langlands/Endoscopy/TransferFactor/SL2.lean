import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.Endoscopy.Data.SL2EllipticTorus
import Langlands.Endoscopy.EllipticSL2.Classical
import Langlands.Endoscopy.EllipticSL2.LabesseLanglands

/-! # The ordinary factor on the elliptic torus of SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Matrix.SpecialLinearGroup Langlands.LocalClassField
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.EllipticSL2

namespace Langlands.Endoscopy.TransferFactor
namespace SL2

abbrev Dual := Multiplicative ℤ →* ℂˣ

/-- The dual coordinate is evaluation at the generating cocharacter. -/
def j : Dual →* ComplexGL 3 :=
  torus.comp (MonoidHom.eval (Multiplicative.ofAdd 1))

def roots : Finset ℤ := {2, -2}

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]

/-- Choices in the eigenvalue coordinate for the embedding of the norm-one torus. -/
structure Choice (d : F) [Fact (¬ IsSquare d)] (W : Type)
    [Group W] [TopologicalSpace W] where
  q : W →* (Extension d ≃ₐ[F] Extension d)
  index : q.ker.index = 2
  isOpen : IsOpen (q.ker : Set W)
  lift : (Extension d)ˣ → W
  ρ : Representation ℤ (Extension d ≃ₐ[F] Extension d) ℤ
  P : RootPairing Bool ℤ ℤ ℤ
  b : P.Base
  PH : RootPairing Empty ℤ ℤ ℤ
  bH : PH.Base
  x : Bool → Multiplicative ℂ →* ComplexGL 3
  a : ℤ → (Extension d)ˣ
  chi : ℤ → (Extension d)ˣ → ℂˣ
  weilChi : ℤ → W → ℂˣ
  pair : (W → Dual) → Torus d →* ℂˣ

variable (C : Choice d W)

def point (z : Torus d) : Multiplicative ℤ →* (Extension d)ˣ :=
  zpowersHom (Extension d)ˣ z.val

abbrev xH : Empty → Multiplicative ℂ →* ComplexGL 3 := Empty.elim

abbrev D := datum C.q.ker C.index C.isOpen

abbrev sectionH : W → ComplexGL 3 := weylHom C.q.ker C.index

def HasValue (z : Torus d) (v : ℂˣ) : Prop :=
  IsDeltaIIITwoValue (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.pair z C.weilChi j C.x xH
    1 (sectionH C) v

def torusTerm (z : Torus d) : ℂˣ :=
  deltaIIITwo (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.pair z C.weilChi j C.x xH
    1 (sectionH C)

/-- The cocycle assertion of LS §3.5 for the embeddings of §2.6. -/
def CocycleLaw : Prop :=
  ∀ c, IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
    1 (sectionH C) c → IsDualCocycle C.q C.ρ c

/-- Base change for the pairing on the norm-one torus, for the comparison cocycles. -/
def BaseChange : Prop :=
  ∀ c, IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
    1 (sectionH C) c → IsDualCocycle C.q C.ρ c → ∀ u,
    C.pair c (hilbertMap d u) = c (C.lift u) (Multiplicative.ofAdd 1)

/-- Rank one, with orbit representative 2, a-datum `2ωs` and compatible χ-data. -/
structure IsChoice (χ : (Extension d)ˣ →* ℂˣ) (s : Fˣ) : Prop where
  roots_eq : pairingRootFinset C.P = roots
  rank_one : Subsingleton C.b.support
  pairing : C.P.toLinearMap 2 1 = 2
  symmetric : IsSymmetric C.ρ 2
  sign : ∀ σ, C.ρ σ 2 = 2 ∨ C.ρ σ 2 = -2
  rational : ∀ z : Torus d, IsRationalPoint C.ρ (point z)
  aData : IsADatum C.ρ roots C.a
  a_eq : (C.a 2 : Extension d) = 2 * ω * algebraMap F (Extension d) (s : F)
  chiData : IsChiDatum C.ρ roots C.chi
  chi_eq : ∀ u, C.chi 2 u = χ u
  lift_mem : ∀ u, C.lift u ∈ C.q.ker
  weil_eq : ∀ u, C.weilChi 2 (C.lift u) = χ u
  exists_value : ∃ v, HasValue C 1 v

variable [CharZero F]

/-- Pair the splitting matrix in eigenvalue coordinates with the nontrivial dual sign. -/
def splittingSign (t : Fˣ) : ℂ :=
  let u := (ω : Extension d)
  let hu : u ≠ 0 := eval_omega_ne_zero (AlgHom.id F (Extension d))
  let ht := (map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr t.ne_zero
  let M := splittingTerm u (C.a 2) (algebraMap F (Extension d) (t : F)) hu (C.a 2).ne_zero ht
  normWeight d (descend (F := F) (M.val 0 0))

open Classical in
/-- The LS §1.1 product in the eigenvalue coordinate, with the norm-pairing signs
for the splitting and relative invariant and with zero extension. -/
def deltaZero (v : AbsoluteValue F ℝ) (t : Fˣ) (z : Torus d) (δ : SL(2, F)) : ℂ :=
  if Matches z δ then
    splittingSign C t * deltaII C.ρ roots ∅ C.a C.chi (point z) *
      classSign z δ * (torusTerm C z : ℂ) * deltaIV v roots ∅ (point z)
  else 0

/-- Comparison with the pinned coordinate formula, and with the weighted
Labesse–Langlands factor for an arbitrary reference element. -/
def Agrees (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (z : Torus d) (δ : SL(2, F)) : Prop :=
  L⁻¹ * deltaZero C v t z δ = normWeight d (t : F) * factor v L z δ ∧
  (Matches z δ → deltaZero C v t z δ =
    normWeight d (-1) * normWeight d (t : F) * normWeight d z.val.val.im *
      classSign z δ * rootFactor v δ) ∧
  (Matches z δ → ∃ g : GL (Fin 2) F, g⁻¹ * toGL (llEmbed z) * g = toGL δ ∧
    ∀ r : (Extension d)ˣ, r.val.im ≠ 0 →
      normWeight d (t : F) * (llFactor v L r z * normSign (Extension d)
        (Matrix.GeneralLinearGroup.det g)) =
        normWeight d (-r.val.im) * (L⁻¹ * deltaZero C v t z δ))

end SL2

open SL2 in
/-- Computation for the elliptic datum of SL₂, using the base change identity
and the cocycle law for the χ-embeddings. -/
def SL2TransferStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (C : Choice d W) (χ : (Extension d)ˣ →* ℂˣ) (s : Fˣ),
    LocalClasses d → IsChi d χ → IsChoice C χ s → CocycleLaw C → BaseChange C →
    (∀ z : Torus d, HasValue C z (inverseRestriction χ z) ∧
      torusTerm C z = inverseRestriction χ z) ∧
    ∀ (v : AbsoluteValue F ℝ) (L : ℂ), L ^ 2 = normWeight d (-1) →
    ∀ (t : Fˣ), splittingSign C t = normWeight d (4 * d * ((s : F) * t)) ∧
    ∀ (z : Torus d) (δ : SL(2, F)),
      (∀ h : Matches z δ,
        deltaII C.ρ roots ∅ C.a C.chi (point z) = (EllipticSL2.deltaII χ s z h.1 : ℂ) ∧
        (deltaIV v roots ∅ (point z) : ℂ) = rootFactor v δ) ∧
      Agrees C v L t z δ

end Langlands.Endoscopy.TransferFactor

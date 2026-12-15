import Langlands.Shimura.PEL.HarrisKottwitzPeriodGenerator
import Langlands.Shimura.PEL.HarrisKottwitzDualPeriodLattice

/-! # Isometric period frames from geometric cyclicity -/
noncomputable section
open scoped TensorProduct Matrix
open IsLocalRing
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open NumberField
open scoped NumberField
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple KottwitzLocal KottwitzUnramified
set_option quotPrecheck false
set_option maxRecDepth 3500

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
    [Algebra U.field.Carrier (FractionRing (WittVector p k))]
    [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
    [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
    (π : M.RationalSpace →ₗ[FractionRing (WittVector p k)] M.RationalSpace)
    (hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[r]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a)
variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (WittVector p k) M.X)
    (hb : ∀ i, M.rationalFrobenius^[r] (b.baseChange (FractionRing (WittVector p k)) i) =
      π (b.baseChange (FractionRing (WittVector p k)) i))
    (hfix : ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : U.field.Carrier, algebraMap U.field.Carrier (FractionRing (WittVector p k)) a = z)
    (hint : ∀ a : U.field.Carrier, a ∈ Set.range (algebraMap (virtualIntegers U) U.field.Carrier) ↔
      algebraMap U.field.Carrier (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "W" => WittVector p k
local notation "Q" => FractionRing (WittVector p k)
local notation "F" => crystalF M
local notation "N" => fixedDual F π r hJ
local notation "Λ" => fixedLattice F π r hJ (b.baseChange Q) hb hfix O
local notation "B" => fixedBasis F π r hJ (b.baseChange Q) hb hfix
local notation "S" => Module.Dual Q M.RationalSpace

/-- Isometric coordinates on the descended dual taking the reference lattice
to the integral period lattice. -/
def liftPeriodIsometry (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (P : PeriodPull A F π) (a : Dat.order → Module.End W M.X)
    (ha : ∀ (z : Dat.order) (v : M.X), P.pull z.val (1 ⊗ₜ[W] v) = 1 ⊗ₜ[W] a z v)
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (hv : ∃ v : I → k, Submodule.span k (Set.range fun z => reducedPull M b (a z) *ᵥ v) = ⊤)
    (hd : Module.finrank ℚ A = Fintype.card I)
    (H : S →ₗ[Q] M.RationalSpace) (d : Wˣ)
    (G : FixedForm F π r hJ H (Units.map (algebraMap W Q).toMonoidHom d))
    (hf : Function.Surjective H) (halt : ∀ l : S, l (H l) = 0)
    (hadj : ∀ x (l : S), P.pull x (H l) = H (l.comp (P.pull
      ((D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution x))))
    (hH : ∀ φ : S, (∃ l : Module.Dual W M.X, Module.Dual.baseChange Q l = φ) ↔
      ∀ m : Module.Dual W M.X, φ (H (Module.Dual.baseChange Q m)) ∈ (algebraMap W Q).range) :
    {e : PeriodIsometry C U G P.pull // ∀ x, e.frame x ∈ Λ ↔ x ∈ periodReference U Dat} := by
  let w := periodGenerator U M π hJ b hb hfix hint Dat P a ha hk hv.choose hv.choose_spec
  letI : FiniteDimensional J ↥N := Module.Finite.of_basis B
  have hdim : Module.finrank J V = Module.finrank J N := by
    rw [Module.finrank_baseChange, Module.finrank_eq_card_basis B, hd]
  have hs : Submodule.span J (Λ : Set N) = ⊤ := by
    apply top_unique
    rw [← (B).span_eq]
    exact Submodule.span_mono Submodule.subset_span
  exact periodIsometryOfGenerator U Kp P G Λ hdim hs w.val w.property
    (G.perfect (span_fixedDual F π r hJ (b.baseChange Q) hb) hf).nondegenerate
    (G.alt halt) hadj (fixedLattice_selfDual r hJ hfix hint F π b hb H d G hH)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

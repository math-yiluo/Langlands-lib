import Langlands.Shimura.PEL.HarrisKottwitzVirtualHodgeLaw
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameScalar
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonOperators

/-! # A perfect unramified pairing from a virtual frame -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal
open AlgebraInvolution hiding map_mul
namespace VirtualWitt
open VirtualDatum
variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "μ" => (((R).multiplier t.rational).val : J)
local notation "ν" => Points.multiplier (R) J

variable [Module.Finite ℚ A] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
    {S : Type} [AddCommGroup S] [Module (FractionRing (WittVector p k)) S]
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "e" => unramified U k
local notation "m" => (ν t.delta).val
local notation "Φ" => virtualPhi U t.delta

/-- The descended pairing, with its exact scalar and Frobenius law. -/
structure Descended {J₀ L V₀ S : Type} [Field J₀] [Field L] [Algebra J₀ L]
    [AddCommGroup V₀] [Module J₀ V₀] [AddCommGroup S] [Module L S]
    (τ₀ : J₀ ≃+* J₀) (φ : V₀ → V₀) (n : ℕ) (a b : J₀)
    (η : V₀ →ₗ[J₀] Module.Dual L S) (F : Module.Dual L S →ₗ[L] S) where
  d : Lˣ
  B : LinearMap.BilinForm J₀ V₀
  pairing : ∀ x y, η x (F (η y)) = d.val * algebraMap J₀ L (B x y)
  perfect : B.IsPerfPair
  law : FormLaw τ₀ φ n a b (fun x y => B x y)

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem hodge_nonzero : ∃ u w, H u w ≠ 0 := by
  let := D.simple
  have hn := D.harrisHodgePELFormBaseChange_nondegenerate C J
  by_contra! h
  exact one_ne_zero (hn.1 1 (h 1))

variable (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
    (hv : (PadicAlgCl.valued p).v (U.embedding (Points.multiplier D.rationalInvolution
      U.field.Carrier t.delta).val) = (PadicAlgCl.valued p).v p)

include C hm hv in
theorem nonempty_descended (T : S → S) (π : S →ₗ[QW] S) (F : Module.Dual QW S →ₗ[QW] S)
    (hf : Function.Surjective F)
    (hF : ∀ f g : Module.Dual QW S, (∀ z, g (T z) = σ (f z)) → T (F f) = (p : QW) • F g)
    (hP : ∀ f : Module.Dual QW S, π (F (f.comp π)) = (e).embedding μ • F f) :
    letI := (e).embedding.toAlgebra
    ∀ η : V →ₗ[J] Module.Dual QW S, Function.Injective η → Submodule.span QW (Set.range η) = ⊤ →
      (∀ x z, η (Φ x) (T z) = σ (η x z)) → (∀ x z, η ((Φ)^[r] x) (π z) = η x z) →
      Nonempty (Descended U.frobenius.toRingEquiv (Φ) r m μ η F) := by
  let := (e).embedding.toAlgebra
  intro η hi hs hT hπ
  obtain ⟨d, hd⟩ := (e).exists_normalizer U.embedding m hv
  have hB := normalized_law η F d («σ» := σ) («Φ» := Φ) («m» := (e).embedding m) («μ» := (e).embedding μ)
    (p : QW) hd T π hT hπ hF hP
  have hh := KottwitzTriple.hodge_law C U t hm
  unfold KottwitzTriple.HasHodgeLaw at hh
  have hH := hh.map (e).embedding σ (e).equivariant
  obtain ⟨B, hb⟩ := hB.descend η F d (H) hH ((map_ne_zero_iff _ (e).embedding.injective).mpr
    (ν t.delta).ne_zero) (hodge_nonzero C U) (e).periodic
  have hex (x y : V) : normalized η F d x y = (e).embedding (B x y) := by
    rw [normalized, hb, mul_div_cancel_left₀ _ d.ne_zero]
    rfl
  refine ⟨⟨d, B, hb, descended_perfect η F d B hb hi hs hf, ?_⟩⟩
  constructor
  · intro x y
    apply (e).embedding.injective
    change (e).embedding _ = (e).embedding (U.frobenius (B x y))
    rw [map_mul, (e).equivariant, ← hex, ← hex, hB.step]
  · intro x y
    apply (e).embedding.injective
    rw [map_mul, ← hex, ← hex, hB.period]

variable {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} (Δ : VirtualDieudonne p k)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P)) (action : A →ₐ[ℚ] End0 B) (π : End0 B)

include C hm hv in
/-- Apply the descent to the actual frame operator. -/
theorem nonempty_polarization (hi : IsWeilDual B Y Δ i)
    (hlam : Y.IsRationalPolarization P lam)
    (hπ : Y.rationalPullback P Y π.asHom lam = ((R).multiplier t.rational).val • lam) :
    letI := (e).embedding.toAlgebra
    let T := operators U t.delta Δ action π
    ∀ η : T.space, Function.Injective η.val → Submodule.span QW (Set.range η.val) = ⊤ →
      (∀ x z, η.val (T.Φ x) (T.F z) = T.σ (η.val x z)) →
      Nonempty (Descended U.frobenius.toRingEquiv (Φ) r m μ η.val
        (frameOperator (Δ := Δ) i lam)) := by
  let := (e).embedding.toAlgebra
  let : CharZero QW := charZero_of_injective_ringHom (e).embedding.injective
  let T := operators U t.delta Δ action π
  intro _ η hin hs hT
  refine nonempty_descended C U t hm hv T.F T.π (frameOperator (Δ := Δ) i lam)
    (frameOperator_bijective (Δ := Δ) i lam hlam).2 (frameOperator_frobenius (Δ := Δ) i lam)
    ?_ η.val hin hs hT η.property.2
  rw [map_ratCast]
  exact frameOperator_similitude i lam hi π.asHom _ hπ

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount

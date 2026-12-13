import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportTate
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField

/-! # Transporting the prime-to-p comparison for a virtual reference -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

local notation "κ" => LocalResidueClosure v.1
local notation "Af" => PrimeToFiniteAdeles p

variable {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
open Langlands.CentralSimple Langlands.GroupScheme.SU3Root VirtualAway
open scoped NumberField
set_option synthInstance.maxHeartbeats 300000

variable {γ : D.rationalInvolution.similitudes}
local notation "S" => D.similitudeSubfield γ
local notation "pt" => Over.mk (traitAwayPoint v).hom

private local instance : Algebra E S := D.similitudeSubfieldBaseAlgebra γ
private local instance : IsScalarTower E K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
private local instance (priority := high) (w : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ w) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w

section RationalScalars
open Filter Langlands.Global.PrimeToFiniteAdeleCoordinates
variable {T B : Type} [Field T] [Field B] [NumberField T] [NumberField B] [Algebra T B]

-- The generated subalgebra also has a rational structure inherited from the ambient algebra.
omit [Fact p.Prime] in
private theorem factor [alg : Algebra ℚ B] (σ : B →ₐ[ℚ] B) (hi : Function.Involutive σ)
    (hne : ∃ t, σ t ≠ t) (hT : ∀ s, σ s = s ↔ ∃ t : T, algebraMap T B t = s)
    (a : Tˣ) (b : PrimeToFinitePlace p → B) (hb : ∀ᶠ w in cofinite, b w = 1)
    (h : ∀ w : PrimeToFinitePlace p, ∃ (s : (FiniteCompletion ℚ w.val)ˣ)
        (z : (FiniteCompletion ℚ w.val ⊗[ℚ] B)ˣ),
      (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b w = s.val •
        ((1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] algebraMap T B a.val *
          Algebra.TensorProduct.map (AlgHom.id (FiniteCompletion ℚ w.val) (FiniteCompletion ℚ w.val)) σ z.val * z.val)) :
    ∃ (s : (Af)ˣ) (z : (Af ⊗[ℚ] B)ˣ), ∀ w : PrimeToFinitePlace p,
      (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] b w = eval p w s.val •
        component w ((1 : Af) ⊗ₜ[ℚ] algebraMap T B a.val *
          Algebra.TensorProduct.map (AlgHom.id Af Af) σ z.val * z.val) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact exists_adelic_factor σ hi hne hT a b hb h

end RationalScalars

namespace VirtualReference

variable (Z : VirtualReference C P v r hAway γ) (hD : D.IsDivision)
local notation "T" => D.similitudeSubfieldFixed γ hD
local notation "σ" => D.similitudeSubfieldInvolution γ hD

/-- The rational commutant on the prime-to-p realization of a reference. -/
def awayAction :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower Z.X.abelian.toGrp pt hAway
    S →ₐ[ℚ] Module.End Af (Tate.RationalAway Z.X.abelian pt p) := by
  letI := GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower Z.X.abelian.toGrp pt hAway
  exact (endAction pt hAway Z.X.abelian).comp (RingHom.toRatAlgHom Z.ρ)

/-- A local comparison in the commutant suffices to transport an arbitrary
away frame to the global change and any rational rescaling. -/
theorem matchesAway_of_localizes {δ : D.rationalInvolution.PrimeToPoints p}
    {β : VirtualDifferences (D := D) γ p} {b : VirtualChange (D := D) γ}
    (hb : β.Localizes b)
    (hm : Z.X.MatchesAway hAway compatibility δ (fun w => Z.ρ (β.away w).val.val)) :
    letI := D.similitudeSubfieldField γ hD
    ∀ c : S →ₐ[ℚ] S, (∀ t, c t = σ t) →
    (∀ (F : Type) [Field F] [Algebra ℚ F] (x y : VirtualChange (D := D) γ),
      x.Equivalent F y → ∃ (a : Fˣ) (z : (F ⊗[ℚ] S)ˣ),
        (1 : F) ⊗ₜ[ℚ] y.val.val = a.val • ((1 : F) ⊗ₜ[ℚ] x.val.val *
          Algebra.TensorProduct.map (AlgHom.id F F) c z.val * z.val)) →
    ∀ q : ℚˣ, Z.X.MatchesAway hAway compatibility δ (fun _ => q.val • Z.ρ b.val.val) := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  let : FiniteDimensional E S := Module.Finite.trans K S
  let : NumberField S := NumberField.of_module_finite K S
  let : NumberField T := NumberField.of_module_finite E T
  let : Algebra ℚ S := (D.similitudeSubfield γ).algebra'
  intro c hc hcomm q
  have hi : Function.Involutive c := fun x => by rw [hc, hc, (σ).apply_apply]
  have hne : ∃ t, c t ≠ t := by
    by_contra! hfix
    apply cmConjugation_ne_one E K
    ext f
    apply (algebraMap K S).injective
    rw [← D.similitudeSubfieldInvolution_algebraMap γ hD, ← hc, hfix]
    rfl
  have hT (t : S) : c t = t ↔ ∃ a : T, algebraMap T S a = t := by
    rw [hc]
    exact ⟨fun ht => ⟨⟨t, (mem_unitaryEmbeddingFixedField σ _).mpr ht⟩, rfl⟩,
      by rintro ⟨a, rfl⟩; exact (mem_unitaryEmbeddingFixedField σ _).mp a.property⟩
  have hf : ∀ᶠ w in Filter.cofinite, (β.away w).val.val = 1 := by
    have hf' : ∀ᶠ w in Filter.cofinite, β.away w = 1 := β.finite
    exact hf'.mono fun w hw => by rw [hw]; rfl
  obtain ⟨s, z, hz⟩ := factor c hi hne hT (VirtualChange.fixedUnit hD b)
    (fun w => (β.away w).val.val) hf (fun w => hcomm _ _ _ (hb.1 w))
  let := GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower Z.X.abelian.toGrp pt hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  let i := RingHom.toRatAlgHom Z.ρ
  let e := reframe (Z.awayAction) z
  have hadj (t : S) : Z.X.changeForm (i (c t)) = comp0 _ _ _ Z.X.polarization
      (Z.X.dualWitness.rationalMap P Z.X.dualWitness (i t).asHom) :=
    Z.adjoint (c t) t (by rw [hc]; exact D.involution.involutive _)
  obtain ⟨η, l, ha, hg, hl⟩ := hm
  obtain ⟨l', hl'⟩ := transport_form pt hAway P Z.X.dualWitness compatibility Z.X.polarization
    i c hadj b.val.val (fun w => (β.away w).val.val) s z hz q l
  have hint (t : S) := (Z.commutant (Z.ρ t)).mp ⟨t, rfl⟩
  refine ⟨η.trans e, l', ?_, ?_, fun w x y => (hl' w (η x) (η y)).trans (hl w x y)⟩
  · intro a x
    exact (reframe_commute (Z.awayAction) z (endAction pt hAway _ (Z.X.action a))
      (fun t => endAction_commute pt hAway _ (Z.ρ t) ((hint t).2 a)) (η x)).trans
      (congrArg e (ha a x))
  · intro x
    exact (reframe_commute (Z.awayAction) z (endAction pt hAway _ Z.X.frobenius)
      (fun t => endAction_commute pt hAway _ (Z.ρ t) (hint t).1) (η x)).trans
      (congrArg e (hg x))


end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

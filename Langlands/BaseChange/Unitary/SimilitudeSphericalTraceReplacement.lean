import Langlands.BaseChange.TwistedCharacter.CyclicExtension
import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology

/-! # Spherical trace replacement for unramified unitary similitudes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open HarmonicAnalysis MeasureTheory
open scoped BigOperators

universe u v z w a b r uI uJ uV uW

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The upper similitude group extended by the distinguished cyclic action. -/
abbrev UnramifiedSimilitudeDatum.UpperCyclicGroup :=
  let : NeZero D.degree := ⟨D.cyclic.pos.ne'⟩
  D.upper.G ⋊[cyclicPowerHom D.action D.action_period] CyclicComponent D.degree

/-- Equality of finite sums of ordinary and twisted traces on the regular
elementary pairs at the hyperspecial levels implies equality on Satake norm pairs. -/
def UnramifiedSimilitudeSphericalTraceReplacement : Prop :=
  ∀ (I : Type uI) (J : Type uJ) [Fintype I] [Fintype J]
    (lower : I → Rep.{uV} ℂ D.base.G) (upper : J → Rep.{uW} ℂ D.UpperCyclicGroup)
    (cF : I → ℂ) (cL : J → ℂ),
    let restricted (j : J) : Representation ℂ D.upper.G (upper j).V :=
      (upper j).ρ.comp SemidirectProduct.inl
    let generator (j : J) : Module.End ℂ (upper j).V :=
      (upper j).ρ (SemidirectProduct.inr (cyclicGenerator D.degree))
    (∀ i, (lower i).ρ.IsIrreducible) →
    (∀ j, (upper j).ρ.IsIrreducible) →
    Pairwise (fun i i' => IsEmpty ((lower i).ρ.Equiv (lower i').ρ)) →
    Pairwise (fun j j' => IsEmpty ((restricted j).Equiv (restricted j'))) →
    (∀ j, (restricted j).IsIrreducible →
      ∀ x ∈ fixedVectors (restricted j) D.upper.K.subgroup, generator j x = x) →
    ∀ (hF : ∀ i, IsAdmissible (lower i).ρ) (hL : ∀ j, IsAdmissible (restricted j))
      (hσ : Continuous D.action),
      let traceF i := Character.distribution D.base.normalizedHaar (lower i).ρ (hF i)
      let traceL j := twistedDistribution D.upper.normalizedHaar (restricted j) (hL j) (generator j)
      (∀ (p : SimilitudeElementaryParameter D), p.IsRegular →
        ∀ (hoF : IsOpen (elementarySupport D.base.K p.leviF p.base.t.val 1))
          (hoL : IsOpen (elementarySupport D.upper.K p.leviL p.upper.t.val D.action)),
          ∑ i, cF i * traceF i (elementaryFunction p D.base.K hoF) =
            ∑ j, cL j * traceL j (twistedElementaryFunction p D.upper.K hσ hoL)) →
      ∀ (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G), IsNormPair D f φ →
        ∑ i, cF i * traceF i f = ∑ j, cL j * traceL j φ

end Langlands.BaseChange.Unitary

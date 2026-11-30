import Langlands.BushnellKutzko.SimpleTypes
import Langlands.BushnellKutzko.RepresentationIntertwining

/-! # Normal form of the elements of `B_β^×` intertwining an inflated cuspidal representation of
`U(𝔅_β)` -/

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

/-- **BK93 (5.5.4) and (5.5.5), giving (5.5.11) at the level of `U(𝔅_β)`.** Let `S` be a simple
stratum, `E = F[β]`, `𝓛_E` the `𝔬_E`-lattice chain of `𝔅_β`, of period `e`, and
`U = U(𝔅_β)`. Let `σ₀` be a cuspidal representation of `GL_f(k_E)`, `b` bases of the layers
`L_i / L_{i+1}`, `0 ≤ i < e`, and `φ : U → GL_f(k_E)^e` the corresponding layer reduction. Let
`v i k ∈ L_i` lift `b i k`, and let `π` be a uniformizer of `𝔬_E`. Then every `y ∈ B_β^×` that
intertwines `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` lies in `U w U` for some `w ∈ B_β^×` that permutes the blocks
and multiplies each of them by a power of `π`: `w (v i k) = π ^ (a i) • v (τ i) k`. -/
def CentralizerIntertwiningNormalFormStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : Type uV) [AddCommGroup V] [Module F V]
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple),
    letI := hS.1.1.fst.toField
    haveI : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let 𝓛E := S.chain.subfieldChain (elementAlgebra S.b) hS.1.1.snd
    let kE := ResidueField (subfieldIntegers F (elementAlgebra S.b))
    let U := relativeUnitFiltration S.chain S.b 0
    ∀ (e f d : ℕ), e = 𝓛E.period →
    ∀ σ₀ : Representation ℂ (GeneralLinear f kE) (Fin d → ℂ), FiniteGeneralLinear.IsCuspidal σ₀ →
    ∀ (b : ∀ i : Fin e, Module.Basis (Fin f) kE (𝓛E.Layer ((i : ℕ) : ℤ)))
      (φ : U →* (Fin e → GeneralLinear f kE)),
      IsLayerReduction 𝓛E U (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b φ →
    ∀ (v : Fin e → Fin f → V) (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ 𝓛E.lattice ((i : ℕ) : ℤ)),
      (∀ i k, 𝓛E.intervalMk _ _ (v i k) (hv i k) = b i k) →
    ∀ π : subfieldIntegers F (elementAlgebra S.b), Irreducible π →
    ∀ y ∈ centralizerUnitGroup S.b,
      y ∈ representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ) →
      ∃ (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) (w : (Module.End F V)ˣ),
        w ∈ centralizerUnitGroup S.b ∧
        (∀ i k, (w : Module.End F V) (v i k) =
          (((π : elementAlgebra S.b) ^ a i : elementAlgebra S.b) : Module.End F V) (v (τ i) k)) ∧
        y ∈ (U : Set (Module.End F V)ˣ) * {w} * U

end Langlands.BushnellKutzko

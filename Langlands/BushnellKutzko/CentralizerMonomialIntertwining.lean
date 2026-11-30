import Langlands.BushnellKutzko.LevelZeroIntertwiningMonomial
import Langlands.BushnellKutzko.RelativeCuspidalLayer
import Langlands.BushnellKutzko.IntertwiningTransport

/-! # Monomial elements of `B_β^×` intertwine the inflated tensor power on `U(𝔅_β)` -/

noncomputable section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

set_option maxHeartbeats 1600000 in
/-- **Converse of the normal form.** Let `S` be a simple stratum, `E = F[β]`, `U = U(𝔅_β)`,
`e` the period of the `𝔬_E`-lattice chain, `φ : U → GL_f(k_E)^e` a layer reduction in bases
`b i` of its layers, `v i k ∈ L_i` lifts of the `b i k` and `π` a uniformizer of `E`. An
element `w` of `B_β^×` with `w (v i k) = π ^ (a i) • v (τ i) k`, for a permutation `τ` of the
blocks and integers `a i`, intertwines `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` for every representation `σ₀` of
`GL_f(k_E)` on a nonzero space. -/
theorem centralizerMonomial_mem_selfIntertwining (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) :
    letI := hS.1.1.fst.toField
    haveI : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let 𝓛E := S.chain.subfieldChain (elementAlgebra S.b) hS.1.1.snd
    let kE := ResidueField (subfieldIntegers F (elementAlgebra S.b))
    let U := relativeUnitFiltration S.chain S.b 0
    ∀ (e f : ℕ), e = 𝓛E.period →
    ∀ {W₀ : Type uW} [AddCommGroup W₀] [Module ℂ W₀] [Nontrivial W₀]
      (σ₀ : Representation ℂ (GeneralLinear f kE) W₀)
      (b : ∀ i : Fin e, Module.Basis (Fin f) kE (𝓛E.Layer ((i : ℕ) : ℤ)))
      (φ : U →* (Fin e → GeneralLinear f kE)),
      IsLayerReduction 𝓛E U (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b φ →
    ∀ (v : Fin e → Fin f → V)
      (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ 𝓛E.lattice ((i : ℕ) : ℤ)),
      (∀ i k, 𝓛E.intervalMk _ _ (v i k) (hv i k) = b i k) →
    ∀ π : subfieldIntegers F (elementAlgebra S.b), Irreducible π →
    ∀ (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) (w : (Module.End F V)ˣ),
      w ∈ centralizerUnitGroup S.b →
      (∀ i k, (w : Module.End F V) (v i k) =
        (((π : elementAlgebra S.b) ^ a i : elementAlgebra S.b) : Module.End F V) (v (τ i) k)) →
      w ∈ representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ) := by
  intro 𝓛E kE U e f he W₀ _ _ _ σ₀ b φ hφ v hv hvb π hπ τ a w hw hwv
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  let : IsFractionRing (subfieldIntegers F E) E := subfieldIntegers_isFractionRing F E
  let C := S.chain.subfieldChain E hS.1.1.snd
  let ι := centralizerUnitsRestrictScalars (V := V) S.b
  have hι := centralizerUnitsRestrictScalars_injective (V := V) S.b
  have hRange : ι.range = centralizerUnitGroup S.b := centralizerUnitsRestrictScalars_range S.b
  have hOrder (x : Module.End E V) : x ∈ C.order ↔ x.restrictScalars F ∈ S.chain.order := by
    exact ⟨fun hx => S.chain.mem_order.2 fun i w hw => C.mem_order.1 hx i w hw,
      fun hx => C.mem_order.2 fun i w hw => S.chain.mem_order.1 hx i w hw⟩
  have hUnit (x : (Module.End E V)ˣ) : ι x ∈ U ↔ x ∈ C.unitFiltration 0 := by
    have hcomm : ι x ∈ centralizerUnitGroup S.b := hRange ▸ ⟨x, rfl⟩
    constructor
    · intro hx
      obtain ⟨hx₁, hx₂⟩ := S.chain.mem_unitFiltration_zero.1 hx.2
      exact C.mem_unitFiltration_zero.2 ⟨(hOrder x.val).2 hx₁, (hOrder x.inv).2 hx₂⟩
    · intro hx
      obtain ⟨hx₁, hx₂⟩ := C.mem_unitFiltration_zero.1 hx
      exact ⟨hcomm, S.chain.mem_unitFiltration_zero.2
        ⟨(hOrder x.val).1 hx₁, (hOrder x.inv).1 hx₂⟩⟩
  have hMap : (C.unitFiltration 0).map ι = U := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hUnit z).2 hz
    · intro hx
      have hx' : x ∈ ι.range := hRange.symm ▸ hx.1
      obtain ⟨z, rfl⟩ := hx'
      exact ⟨z, (hUnit z).1 hx, rfl⟩
  let eU := ((C.unitFiltration 0).equivMapOfInjective ι hι).trans (MulEquiv.subgroupCongr hMap)
  have hcoe (u : C.unitFiltration 0) :
      (eU u : (Module.End F V)ˣ) = ι (u : (Module.End E V)ˣ) := rfl
  let φE := φ.comp eU.toMonoidHom
  have hφE : IsLayerReduction C (C.unitFiltration 0)
      (fun _ hu i _ hv => C.apply_mem_lattice_of_mem_unitFiltration hu i hv) b φE := by
    intro u i v hv
    exact hφ (eU u) i v hv
  have hw' : w ∈ ι.range := hRange.symm ▸ hw
  obtain ⟨m, rfl⟩ := hw'
  have hI := LevelZeroIntertwining.intertwines_of_monomial S.chain hS.1.1.snd he b hφE σ₀ v hv
    hvb hπ τ a m (fun i k => hwv i k)
  exact (selfIntertwines_comp_mulEquiv_iff ι hι eU hcoe
    ((tensorPowerRepresentation σ₀ e).comp φ) m).mp hI

end Langlands.BushnellKutzko

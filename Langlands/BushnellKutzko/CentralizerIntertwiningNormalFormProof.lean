import Langlands.BushnellKutzko.CentralizerIntertwiningNormalForm
import Langlands.BushnellKutzko.LevelZeroIntertwiningNormalForm
import Langlands.BushnellKutzko.RelativeCuspidalLayer
import Langlands.BushnellKutzko.IntertwiningTransport

/-! # Normal form of the elements of `B_β^×` intertwining an inflated cuspidal representation
of `U(𝔅_β)`: proof -/

noncomputable section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.5.4) and (5.5.5), giving (5.5.11) at the level of `U(𝔅_β)`.** Every element of
`B_β^×` intertwining the inflation to `U(𝔅_β)` of a cuspidal `σ₀ ⊗ ⋯ ⊗ σ₀` lies in `U w U` for
an element `w` of `B_β^×` that permutes the blocks of a basis of lifts of the layer bases and
multiplies each block by a power of a uniformizer of `F[β]`. -/
theorem centralizerIntertwiningNormalForm :
    CentralizerIntertwiningNormalFormStatement.{uF, uV} := by
  intro F _ _ _ _ V _ _ S hS 𝓛E kE U e f d he σ₀ hc b φ hφ v hv hvb π hπ y hy hyI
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
  have hy' : y ∈ ι.range := hRange.symm ▸ hy
  obtain ⟨y', rfl⟩ := hy'
  have hI : Intertwines ((tensorPowerRepresentation σ₀ e).comp φE)
      ((tensorPowerRepresentation σ₀ e).comp φE) y' :=
    (selfIntertwines_comp_mulEquiv_iff ι hι eU hcoe
      ((tensorPowerRepresentation σ₀ e).comp φ) y').mpr hyI
  obtain ⟨τ, a, m, g, g', hg, hg', hym, hm⟩ :=
    LevelZeroIntertwining.exists_normalForm S.chain hS.1.1.snd he b hφE σ₀ hc v hv hvb hπ y' hI
  refine ⟨τ, a, ι m, hRange ▸ ⟨m, rfl⟩, fun i k => hm i k, ?_⟩
  rw [hym, map_mul, map_mul]
  exact ⟨ι g * ι m, ⟨ι g, (hUnit g).2 hg, ι m, rfl, rfl⟩, ι g', (hUnit g').2 hg', rfl⟩

end Langlands.BushnellKutzko

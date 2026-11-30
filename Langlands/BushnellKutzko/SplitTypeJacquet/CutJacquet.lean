import Langlands.BushnellKutzko.SplitTypeJacquet.CutSimpleStratum
import Langlands.BushnellKutzko.SplitTypeJacquet.LevelZeroCase
import Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetReduction
import Langlands.BushnellKutzko.SimpleTypeTopology
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Jacquet nonvanishing at a simple-stratum cut -/

noncomputable section

open ValuativeRel Topology Langlands.BushnellKutzko.BlockIdempotent

namespace Langlands.BushnellKutzko.SplitTypeJacquet

open PositiveDepthNonmaximalReduction

universe uF uE uW uπ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "V" => (Fin n → F)
local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "GL" => GeneralLinear n F

private local instance endTopology : TopologicalSpace A := moduleTopology F A
private local instance endTopologicalRing : IsTopologicalRing A :=
  IsModuleTopology.isTopologicalRing F A

private theorem isSmooth_of_congruence_kernel {J : Subgroup G}
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ J W)
    (hρ : IsSmoothRepresentation ρ) : IsSmooth ρ := by
  obtain ⟨L, m, hm⟩ := hρ
  intro w
  refine ⟨⟨(L.unitFiltration m).subgroupOf J,
    (isOpen_unitFiltration L m).preimage continuous_subtype_val⟩, ?_⟩
  intro j
  change ρ j.1 w = w
  rw [hm j.1 j.2, Module.End.one_apply]

variable {E : Type uE} [Field E] [Algebra F E] [Module E (Fin n → F)]
  [IsScalarTower F E (Fin n → F)]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)] [IsFractionRing (subfieldIntegers F E) E]

/-- A self-intertwiner and the support condition at the extension-uniformizer cut imply
Jacquet nonvanishing for a smooth ambient representation containing the type. -/
theorem jacquet_of_cut_support
    (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hS : S.IsSimple)
    (q : S.DefiningSequenceChoice) {β : E} (hβ : subfieldEmbedding F E V β = S.b)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ S.chain.stabilizer)
    (a : (S.chain.subfieldChain E hE).CuspidalLayerData)
    {m j : ℕ} (hV : Module.finrank E V = m + 1)
    (hj₀ : 0 < j) (hj : j < (centralizerChain φ hφ S.chain hE).period)
    {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) W)
    (hρ : IsSmoothRepresentation ρ) [ρ.IsIrreducible]
    (hI : Intertwines ρ ρ (zetaE φ hφ S.chain hE a hV j))
    (hsupp : ∀ y ∈ upperGroup (cutF φ hφ S.chain hE a hV j),
      zetaE φ hφ S.chain hE a hV j * y * (zetaE φ hφ S.chain hE a hV j)⁻¹ ∈
        simpleJ S.chain S.n S.b q.tail →
      Intertwines ρ ρ y → y ∈ simpleJ S.chain S.n S.b q.tail)
    (π : SmoothRep.{0, uF, uπ} ℂ GL)
    (Φ : ρ.IntertwiningMap ((π.representation.comp
      (generalLinearToLinContinuous (F := F) (n := n)).symm.toMonoidHom).comp
      (simpleJ S.chain S.n S.b q.tail).subtype)) (hΦ : Φ ≠ 0) :
    HasProperJacquetModule π.representation := by
  let e := generalLinearToLinContinuous (F := F) (n := n)
  let πA := π.representation.comp e.symm.toMonoidHom
  let J := simpleJ S.chain S.n S.b q.tail
  let ε := cutF φ hφ S.chain hE a hV j
  let U := upperGroup ε
  let ζE := zetaE φ hφ S.chain hE a hV j
  have he : IsIdempotentElem ε := isIdempotentElem_cutF φ hφ S.chain hE a hV j
  have hoff : ∀ x ∈ S.chain.order, ε * x * (1 - ε) ∈ S.chain.endFiltration 1 :=
    fun _ hx => (cutF_offDiagonal φ hφ S.chain hE a hV j hx).1
  have hπ : IsSmooth πA := isSmooth_comp e.symm.toMonoidHom e.symm.continuous π.isSmooth
  have hρsm := isSmooth_of_congruence_kernel ρ hρ
  obtain ⟨hJc, hJo⟩ := isCompact_isOpen_simpleJ S.chain S.n S.b q.tail
  have hEcontr := isTypeContraction_zetaE φ hφ S hr hS q hβ hE a hV j
  obtain ⟨R, hRL, hspan, _, hJ, _⟩ := exists_jAlgebra S hr hS q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ζ := zeta he hϖ
  have hFcontr : TypeHeckeJacquet.IsHeckeContraction J U (leviGroup ε) (lowerGroup ε) ζ := by
    refine ⟨hEcontr.factor, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ hx => contraction_comm_levi he _ (scalarUnit_comm _ _) hx.2
    · exact fun _ hx => conj_mem_upperGroup_of_comm (zeta_mem_leviGroup he hϖ) hx
    · intro u hu
      have h := pow_conj_upper_mem he hϖ S.chain R J hJ hRL 1 hu
      rw [pow_one] at h
      exact h.1
    · intro l hl
      simpa only [pow_one] using pow_conj_lower_mem he hϖ S.chain R J hJ hRL 1 hl
    · exact fun _ hx => exists_pow_conj_mem he hϖ S.chain R J hJ hRL hspan hx
  obtain ⟨L', k, hker⟩ := hρ
  obtain ⟨N, hN⟩ := LatticeChain.exists_endFiltration_le hϖ L' S.chain k
  have hshrink : ∃ r : ℕ, ∀ t : J,
      (∃ u ∈ J ⊓ U, (t : G) = ζ ^ r * u * (ζ ^ r)⁻¹) → ρ t = 1 := by
    have hp : (1 : ℤ) ≤ S.chain.period := by exact_mod_cast S.chain.period_pos
    have hrN : N ≤ (S.chain.period : ℤ) * (N.toNat : ℤ) :=
      (Int.self_le_toNat N).trans (by nlinarith)
    refine ⟨N.toNat, fun t ⟨u, hu, ht⟩ => hker t ?_⟩
    rw [ht]
    exact pow_conj_mem_unitFiltration S.chain R J hJ hϖ he
      hoff L' k N hN N.toNat hrN hu
  have hR := TypeHeckeJacquet.isSmooth_linHom ρ (πA.comp J.subtype) hρsm
    (isSmooth_comp J.subtype continuous_subtype_val hπ)
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJc
  have hfin := fun X => TypeHeckeJacquet.finite_orbit_of_isSmooth _ hR X
  obtain ⟨v, hv, d, hcomm, hfactor⟩ :=
    exists_zetaF_factorization φ hφ S.chain hE a hV j β hϖ
  have hvJ : v ∈ J := relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail
    (by rw [← hβ]; exact hv)
  obtain ⟨Θ, hΘ⟩ := hI
  have hΘ' : Θ.toLinearMap ≠ 0 :=
    fun h => hΘ (Representation.IntertwiningMap.ext h)
  have hζ : ζ = v * ζE ^ d := hfactor
  have hHecke : ∀ r : ℕ, ∃ Θ' : intertwiningSpace ρ ρ (ζ ^ r),
      ∀ Φ' : ρ.IntertwiningMap (πA.comp J.subtype),
        typeHeckeMean ρ πA (ζ ^ r) Θ'.toLinearMap Φ'.toLinearMap = 0 →
          Φ' = 0 := by
    intro r
    rw [hζ]
    exact hEcontr.heckeMean_injective_translate hJo hJc πA hπ ρ hρsm hfin hsupp
      (isIntertwinerAt_of_space Θ) hΘ' ⟨v, hvJ⟩ hcomm d r
  have hnonzero := TypeHeckeJacquet.not_subsingleton_coinvariants_of_heckeInjective
    πA hπ hJo hJc ρ hρsm hFcontr hshrink hHecke Φ hΦ
  obtain ⟨B, g, hB, hBU⟩ := exists_blockShape he
    (cutF_ne_zero φ hφ S.chain hE a hV hj₀) (cutF_ne_one φ hφ S.chain hE a hV hj)
  let N := (B.conjugateUnipotent g).map e.toMonoidHom
  have hN : N ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hBU x hx
  have hmap : N.map e.symm.toMonoidHom = B.conjugateUnipotent g := by
    rw [Subgroup.map_map]
    change (B.conjugateUnipotent g).map (e.toMulEquiv.symm.toMonoidHom.comp
      e.toMulEquiv.toMonoidHom) = _
    simp
  refine ⟨B, hB, g, fun hs => not_subsingleton_coinvariants_of_le πA hN hnonzero ?_⟩
  rw [← hmap] at hs
  let := hs
  exact (Jacquet.coinvariantsMapEquiv π.representation e.symm.toMonoidHom N).injective.subsingleton

end Langlands.BushnellKutzko.SplitTypeJacquet

import Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCosets
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann

/-!
# Stone–von Neumann comparison for the covered adelic torus

The rational and factorizable subgroups of the covered torus satisfy the
abstract comparison hypotheses. The tame local calculations give the
finite-coset bound and compactness of the averaging quotient.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory _root_.Topology Langlands.Global NumberField KTheory
open GlobalClassFieldTheory.Reciprocity
open scoped Classical commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

/-- The global Stone–von Neumann comparison for the Kazhdan–Patterson torus cover,
using the Weil Hilbert symbol convention. -/
theorem kpAdelicStoneVonNeumann : KPAdelicStoneVonNeumannStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  change KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε
  let : TopologicalSpace D.cocycle.Extension := D.adelicTopology
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  let T := kpAdelicTorusPreimage D
  let S := kpRationalPowerCenterSubgroup D c σ
  let P := kpPowerCenterPreimage D c
  let Z := kpCoefficientSubgroup D
  let p := kpNumberFieldAdelicProjection D
  have hSmax : T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) = S :=
    kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ s hs hcoeff hTor
  have hSle : S ≤ T := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
  have hPS : P ≤ S := le_sup_right
  have hZP : Z ≤ P := kpCoefficientSubgroup_le_kpPowerCenterPreimage D c
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  have hexponent (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  have hPcent (a : D.cocycle.Extension) (ha : a ∈ P) (b : D.cocycle.Extension) (hb : b ∈ T) :
      a * b = b * a := by
    refine kpPowerCenterPreimage_central D c (ideleHilbertPairing hζ)⁻¹ hskew hexponent ?_ ha hb
    intro x y t w hx hy
    exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy
  have hdecomp := WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes
    hζ c hc ρ hJ s hs hcoeff
  intro ω hω
  refine ⟨exists_kpRationalExtension D c σ hσ hPcent hω, ?_⟩
  intro ω₀ hω₀ H hH hc' hT ω' hω'
  let Hs := kpAdelicLocalProduct D H
  let Q := kpStarQuotient D c σ H
  have hHmax : T ⊓ Subgroup.centralizer (Hs : Set D.cocycle.Extension) = Hs :=
    kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D H hH
  have hP_local := kpLocalPowerCenterPreimage_le_of_adelic_central D H c hH hPcent
  let d : IsKPTorusStoneVonNeumannDatum p T S Hs P Z ω₀ ω' := {
    S_le := hSle
    H_le := hT
    H_comm := fun _ ha _ hb => kpAdelicLocalProduct_commute D H hH.2.1 ha hb
    H_max := fun x hx hcom => by
      rw [← hHmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    S_comm := fun a ha b hb => by
      have ha' : a ∈ T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) := hSmax.symm ▸ ha
      exact (Subgroup.mem_centralizer_iff.mp ha'.2 b hb).symm
    S_max := fun x hx hcom => by
      rw [← hSmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    Z_le_S := hZP.trans hPS
    Z_le_H := hZP.trans hc'
    Z_finite := kpCoefficientSubgroup_finite D
    Z_central := fun _ hz x _ => kpCoefficientSubgroup_central D hz x
    commutator_mem := fun _ hx _ hy => commutatorElement_mem_kpCoefficientSubgroup D hx hy
    P_le_S := hPS
    P_le_H := hc'
    P_central := hPcent
    agree := kpRationalExtension_eq_kpStarCharacter hσ hPcent hω₀ hω'
    eq_one_of_mem_Z := fun _ hz => kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup hε hω hω' hz
    continuous_χ' := hω'.1
    isOpen_H := isOpen_kpAdelicLocalProduct D H hOpen c hH hπ hP_local
    small := kpAdelicTorus_small D hOpen c hπ
    support := kpAdelicTorus_support D c H hdecomp hH hP_local }
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hQ : CompactSpace Q := compactSpace_kpStarQuotient D c H hdecomp σ hOpen hπ hH
  let : CompactSpace Q := hQ
  refine ⟨hQ, d.exists_invariant_probabilityMeasure, ?_⟩
  intro μ hμ hμH
  let : IsProbabilityMeasure μ := hμ
  let : SMulInvariantMeasure Hs Q μ := hμH
  exact d.stoneVonNeumann μ

end Langlands.KazhdanPatterson

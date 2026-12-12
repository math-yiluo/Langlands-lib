import Langlands.BaseChange.Unitary.UnramifiedBaseChangeInducedCenter
import Langlands.GroupScheme.Reductive.FiniteCenterBaseChange
import Langlands.GroupScheme.Torus.InducedCompositum

/-! # Proof of inducedness of the centre after unramified base change -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

theorem unramifiedBaseChangeInducedCenter (M : RationalBorelModel k B) :
    UnramifiedBaseChangeInducedCenter M := by
  intro hM E _ _ _ _ _ GE _ _ BE ME hME
  obtain ⟨e, _, _⟩ := hME
  obtain ⟨Z, z, hZ, hz⟩ := hM
  have hsplit := hZ
  obtain ⟨F, hF, aF, hfinF, hgalF, hZF, _⟩ := hsplit
  let : Field F := hF
  let : Algebra k F := aF
  let : FiniteDimensional k F := hfinF
  let : IsGalois k F := hgalF
  obtain ⟨p, hp, hpF⟩ := IsGalois.is_separable_splitting_field k F
  let : p.IsSplittingField k F := hpF
  let q := p.map (algebraMap k E)
  let K := q.SplittingField
  let : IsGalois E K := IsGalois.of_separable_splitting_field (p := q) hp.map
  let j : F →ₐ[k] K := Polynomial.IsSplittingField.lift F p (by
    rw [IsScalarTower.algebraMap_eq k E K, ← Polynomial.map_map]
    exact Polynomial.SplittingField.splits q)
  let : Algebra F K := j.toRingHom.toAlgebra
  let : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let b := algebraBaseMap k E
  exact ⟨(CommGroupScheme.baseChange b).obj Z, (GroupScheme.baseChange b).map z ≫ e.hom,
    hZ.baseChange_of_common_splitting (M := K) hZF, (hz.baseChange b).comp_iso e⟩

end Langlands.BaseChange.Unitary.PrincipalSeries

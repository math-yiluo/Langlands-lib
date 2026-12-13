import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatCut
import Langlands.BaseChange.Unitary.PrincipalSeriesLevelCuts
import Langlands.Representation.Induction.SplitKernelCoinvariantVanishing

/-! # The Jacquet class of a section supported on one Bruhat cell -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl Jacquet.Localization
open scoped NNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {B : BorelData G}
  (χ : B.UnramifiedCharacter)

/-- The nonzero values of the section lie in the indicated Bruhat cell. -/
def SupportedOnCell (x : G) (f : B.principalSeries χ) : Prop :=
  ∀ y, B.eval χ f y ≠ 0 → Induction.quotientMap B.borel.P y ∈
    Geometric.cosetOrbit B.borel.P B.borel.P x

variable {χ} {f : B.principalSeries χ} {x : G}

theorem SupportedOnCell.translate (hf : SupportedOnCell χ x f) (p : B.borel.P) :
    SupportedOnCell χ x ((B.principalSeries χ).representation p.val f) := by
  intro y hy
  have h := Geometric.cosetOrbit_right_invariant _ _ _ p⁻¹ (hf (y * p.val) hy)
  change Induction.quotientMap B.borel.P (y * p.val * p.val⁻¹) ∈ _ at h
  rwa [mul_inv_cancel_right] at h

/-- Equal Jacquet classes represented on disjoint invariant sets must vanish. -/
theorem SupportedOnCell.class_eq_zero (hf : SupportedOnCell χ x f)
    (hU : IsLimitOfCompactSubgroups B.borel.U) (g : B.principalSeries χ)
    (hg : ∀ y, B.eval χ g y ≠ 0 → Induction.quotientMap B.borel.P y ∉
      Geometric.cosetOrbit B.borel.P B.borel.P x)
    (he : B.principalClass χ f = B.principalClass χ g) : B.principalClass χ f = 0 := by
  let V := B.principalSeries χ
  obtain ⟨K,hK,hr⟩ := (mem_relations_iff_compact _ hU _ _ _).mp
    ((mk_eq_iff V.representation B.borel.U 1 f g).mp he)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let τ := (V.representation.comp B.borel.U.subtype).comp K.subtype
  have hτ : IsSmooth τ := isSmooth_comp K.subtype continuous_subtype_val
    (isSmooth_comp B.borel.U.subtype continuous_subtype_val V.isSmooth)
  let L : OpenSubgroup K := ⊤
  have hL : IsCompact (L : Set K) := isCompact_univ
  let A := Compact.averageMap τ hτ L hL
  have hz (v : V) : A v = 0 ↔ v ∈ relations (V.representation.comp B.borel.U.subtype) K
      ((1 : B.borel.U →* ℂˣ).comp K.subtype) := by
    rw [MonoidHom.one_comp, relations_one]
    change Compact.averageMap τ hτ L hL v = 0 ↔ v ∈ Representation.Coinvariants.ker τ
    rw [Compact.averageMap_eq_zero_iff, ← Jacquet.relations_top_eq_ker τ]
    rfl
  have ha := (hz _).mpr hr
  rw [map_sub, sub_eq_zero] at ha
  have hav (v : V) (y : G) (h : ∀ u : B.borel.U, B.eval χ v (y * u.val) = 0) :
      B.eval χ (A v) y = 0 := by
    let := Compact.finite_orbit_of_smooth τ hτ L hL v
    exact Induction.Compact.map_orbitMean_eq_zero (τ.comp L.toSubgroup.subtype) v
      (evalAt χ y) (fun u => h u.val.val)
  apply (mk_eq_zero _ _ _ _).mpr
  apply (mem_relations_iff_compact _ hU _ _ _).mpr
  refine ⟨K,hK,(hz _).mp ?_⟩
  apply B.principalSeries_ext
  intro y
  change B.eval χ (A f) y = 0
  by_cases hy : Induction.quotientMap B.borel.P y ∈ Geometric.cosetOrbit B.borel.P B.borel.P x
  · rw [ha]
    apply hav
    intro u
    by_contra hn
    exact hg _ hn (Geometric.cosetOrbit_right_invariant B.borel.P B.borel.P x
      ⟨u, B.borel.U_le_P u.2⟩ (x := Induction.quotientMap B.borel.P y) hy)
  · apply hav
    intro u
    by_contra hn
    exact hy (hf.translate ⟨u, B.borel.U_le_P u.2⟩ y hn)

/-- The torus acts on any class represented by a section on a single cell by the
character of that cell, regardless of the ordering used for the filtration. -/
theorem SupportedOnCell.weight [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite B.W]
    (hlim : IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (rep : B.W → normalizer B.borel.M) (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w)
    (hbij : Function.Bijective fun w =>
      DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹)
    (hx : ∀ w, ∀ h ∈ B.borel.U, ((rep w : G))⁻¹ * h * rep w ∈ B.borel.P →
      ((rep w : G))⁻¹ * h * rep w ∈ B.borel.U)
    (hmod : ∀ w l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj (rep w) l) =
      (B.cellModulus (rep w) l : ℝ≥0) ^ 2)
    (w : B.W) (hf : SupportedOnCell χ (rep w) f) (t : B.borel.M) :
    (B.jacquet (B.principalSeries χ)).ρ t (B.principalClass χ f) =
      B.jacquetWeight χ w t • B.principalClass χ f := by
  obtain ⟨m,e,s,F,hs,hgr,hmem⟩ := B.exists_bruhatSupportFiltration hlim hproj rep hrep hbij hx hmod χ
  obtain ⟨i,rfl⟩ := e.surjective w
  let v := B.principalClass χ f
  have hv : v ∈ F.subrepresentation i.succ := by
    refine (hmem _ _).mpr ⟨f, fun y hy => s.cosetOrbit_subset_initialOrbits_succ i ?_, rfl⟩
    rw [hs]
    exact hf _ hy
  obtain ⟨E⟩ := hgr i
  let p := E.toLinearEquiv.toLinearMap.comp (F.gradedProjection i).hom.toLinearMap
  let z : (F.subrepresentation i.succ).toSubmodule := ⟨v,hv⟩
  let a := (F.subrepresentation i.succ).toRepresentation t z
  let c := B.jacquetWeight χ (e i) t
  have ha : p a = c * p z := by
    have he := Rep.hom_comm_apply (F.gradedProjection i) t z
    change E ((F.gradedProjection i).hom a) = _
    rw [show (F.gradedProjection i).hom a = _ from he]
    exact LinearMap.congr_fun (E.isIntertwining' t) _
  have hm : (a - c • z).val ∈ F.subrepresentation i.castSucc := by
    have hz : p (a - c • z) = 0 := by rw [map_sub, map_smul, smul_eq_mul, ha, sub_self]
    change E.toLinearEquiv ((F.gradedProjection i).hom _) = 0 at hz
    rwa [LinearEquiv.map_eq_zero_iff, ObjectRepFiltration.gradedProjection_eq_zero_iff] at hz
  obtain ⟨g,hg,he⟩ := (hmem _ _).mp hm
  let f' := (B.principalSeries χ).representation t.val f - c • f
  have hsupp : SupportedOnCell χ (rep (e i)) f' := by
    intro y hy
    by_contra hn
    have h1 := not_ne_iff.mp (mt (hf y) hn)
    have h2 := not_ne_iff.mp (mt (hf.translate ⟨t,B.borel.M_le_P t.2⟩ y) hn)
    apply hy
    change evalAt χ y (_ - c • f) = 0
    rw [map_sub, map_smul]
    change B.eval χ _ _ - c • B.eval χ f y = 0
    rw [h1,smul_zero,sub_zero]
    exact h2
  have hv' : B.principalClass χ f' = (a - c • z).val := by
    unfold f'
    rw [map_sub, map_smul]
    rfl
  apply sub_eq_zero.mp
  change (a - c • z).val = 0
  rw [← hv']
  refine hsupp.class_eq_zero hlim g (fun y hy h => ?_) (hv'.trans he.symm)
  rw [← hs i, ← s.initialOrbits_succ_diff] at h
  exact h.2 (hg _ hy)

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

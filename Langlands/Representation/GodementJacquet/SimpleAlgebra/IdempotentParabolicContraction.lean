import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentLocalGaussFactorization
import Langlands.BushnellKutzko.IdempotentIwahoriFactorization
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.Representation.Jacquet.OppositeIwahoriBasisAbstract
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction
import Langlands.Topology.LocallyProfiniteProof

/-! # A contraction basis for the parabolic attached to an idempotent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra.IdempotentParabolic

open _root_.Topology Filter
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.BushnellKutzko.BlockIdempotent

section Algebra

variable (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] {e : B}

/-- The additive upper corner gives the upper block subgroup. -/
theorem upperCornerUnits_eq_upperGroup (he : IsIdempotentElem e) :
    upperCornerUnits F he = upperGroup e := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := z.toAdd.property
    obtain ⟨_, hfe, _, _, _, hfx, _, _⟩ := idempotent_mul_rules he
    rw [mem_upperGroup]
    change (1 + (z.toAdd : B)) * e = e ∧ (1 - e) * (1 + (z.toAdd : B)) = 1 - e
    rw [← hx, cornerProjection_apply]
    simp [add_mul, mul_add, mul_assoc, hfe, hfx]
  · intro hg
    obtain ⟨hx, hxe⟩ := sub_one_eq_of_mem_upperGroup hg
    let x := (g : B) - 1
    have h : cornerProjection F e x = x := by
      change e * x * (1 - e) = x
      rw [← hx, mul_sub, mul_one, hxe, sub_zero]
    exact ⟨Multiplicative.ofAdd (⟨x, x, h⟩ : offDiagonalCorner F e),
      Units.ext (by change 1 + ((g : B) - 1) = g.val; abel)⟩

/-- The units of the centralizer are precisely the ambient units commuting with the idempotent. -/
theorem leviUnits_eq_leviGroup : leviUnits F (e := e) = leviGroup e := by
  ext g
  constructor
  · rintro ⟨m, rfl⟩
    exact ((mem_centralizer_singleton_iff F).mp m.val.property).symm
  · intro hg
    let m : (Subalgebra.centralizer F ({e} : Set B))ˣ :=
      { val := ⟨g.val, (mem_centralizer_singleton_iff F).mpr ((mem_leviGroup.mp hg).symm)⟩
        inv := ⟨g.inv, (mem_centralizer_singleton_iff F).mpr
          ((mem_leviGroup.mp ((leviGroup e).inv_mem hg)).symm)⟩
        val_inv := Subtype.ext g.val_inv
        inv_val := Subtype.ext g.inv_val }
    exact ⟨m, Units.ext rfl⟩

/-- The two complementary idempotents have the same unit centralizer. -/
theorem leviUnits_one_sub : leviUnits F (e := 1 - e) = leviUnits F (e := e) := by
  simp only [leviUnits_eq_leviGroup]
  ext g
  simp only [mem_leviGroup, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj]

variable [FiniteDimensional F B]

/-- The diagonal units belong to the idempotent parabolic. -/
theorem leviUnits_le_parabolicUnits (he : IsIdempotentElem e) :
    leviUnits F (e := e) ≤ parabolicUnits F he := by
  intro m hm
  rw [leviUnits_eq_leviGroup F, mem_leviGroup] at hm
  apply (mem_parabolicUnits_iff_of_finite F he _).mpr
  rw [mul_assoc, hm, ← mul_assoc, one_sub_mul_eq_zero he, zero_mul]

/-- The upper-corner units belong to the idempotent parabolic. -/
theorem upperCornerUnits_le_parabolicUnits (he : IsIdempotentElem e) :
    upperCornerUnits F he ≤ parabolicUnits F he := by
  intro u hu
  rw [upperCornerUnits_eq_upperGroup, mem_upperGroup] at hu
  exact (mem_parabolicUnits_iff_of_finite F he _).mpr
    (by rw [hu.2, one_sub_mul_eq_zero he])

private theorem eq_one_of_mem_opposite_of_mem_parabolicUnits (he : IsIdempotentElem e)
    {l : Bˣ} (hl : l ∈ upperCornerUnits F he.one_sub) (hp : l ∈ parabolicUnits F he) : l = 1 := by
  rw [upperCornerUnits_eq_upperGroup, mem_upperGroup, sub_sub_cancel] at hl
  rw [mem_parabolicUnits_iff_of_finite F he] at hp
  apply Units.ext
  change (l : B) = 1
  calc (l : B) = (l : B) * (1 - e) + e * (l : B) * e + (1 - e) * (l : B) * e := by
        noncomm_ring
    _ = 1 := by rw [hl.1, hl.2, he.eq, hp, add_zero]; abel

variable [TopologicalSpace B] [IsTopologicalRing B]

private theorem gauss_unique (he : IsIdempotentElem e)
    (l : Bˣ) (hl : l ∈ upperCornerUnits F he.one_sub)
    (m : Bˣ) (hm : m ∈ leviUnits F (e := e)) (u : Bˣ) (hu : u ∈ upperCornerUnits F he)
    (l' : Bˣ) (hl' : l' ∈ upperCornerUnits F he.one_sub)
    (m' : Bˣ) (hm' : m' ∈ leviUnits F (e := e)) (u' : Bˣ) (hu' : u' ∈ upperCornerUnits F he)
    (h : l * m * u = l' * m' * u') : l = l' ∧ m = m' ∧ u = u' := by
  let P := parabolicUnits F he
  have hp : m * u ∈ P := P.mul_mem (leviUnits_le_parabolicUnits F he hm)
    (upperCornerUnits_le_parabolicUnits F he hu)
  have hp' : m' * u' ∈ P := P.mul_mem (leviUnits_le_parabolicUnits F he hm')
    (upperCornerUnits_le_parabolicUnits F he hu')
  have heq : l'⁻¹ * l = (m' * u') * (m * u)⁻¹ := by
    calc l'⁻¹ * l = l'⁻¹ * (l * m * u) * (m * u)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hl0 := eq_one_of_mem_opposite_of_mem_parabolicUnits F he
    ((upperCornerUnits F he.one_sub).mul_mem ((upperCornerUnits F he.one_sub).inv_mem hl') hl)
    (heq ▸ P.mul_mem hp' (P.inv_mem hp))
  have hll : l = l' := (inv_mul_eq_one.mp hl0).symm
  have hmm : m * u = m' * u' := by
    rw [hll, mul_assoc, mul_assoc, mul_right_inj] at h
    exact h
  have hpair := (parabolicUnitsHomeomorph F he).injective
    (Subtype.ext hmm : parabolicUnitsHomeomorph F he (⟨m, hm⟩, ⟨u, hu⟩) =
      parabolicUnitsHomeomorph F he (⟨m', hm'⟩, ⟨u', hu'⟩))
  exact ⟨hll, congrArg (fun x => x.1.val) hpair, congrArg (fun x => x.2.val) hpair⟩

end Algebra

section Topology

open Langlands.HarmonicAnalysis

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {B : Type*} [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsModuleTopology F B] {e : B}

include F in
/-- Unit groups of finite-dimensional local algebras with the module topology are totally
disconnected. -/
theorem totallyDisconnectedSpace_units : TotallyDisconnectedSpace Bˣ := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace B :=
    (finiteDimensionalCoordinates F B).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  exact hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

include F in
/-- Unit groups of finite-dimensional local algebras with the module topology are Hausdorff. -/
theorem t2Space_units : T2Space Bˣ := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space B := t2Space_of_finiteDimensional F B
  exact (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isEmbedding.t2Space

include F in
/-- The unit groups have a basis of open subgroups. -/
theorem nonarchimedeanGroup_units : NonarchimedeanGroup Bˣ := by
  let : T2Space Bˣ := t2Space_units F
  let : TotallyDisconnectedSpace Bˣ := totallyDisconnectedSpace_units F
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F
  refine ⟨fun W hW => ?_⟩
  obtain ⟨K, _, hKW⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Bˣ).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 W hW
  exact ⟨K, hKW⟩

private theorem gauss_cell (he : IsIdempotentElem e)
    (A : Set Bˣ) (hA : A ∈ 𝓝 (1 : Bˣ)) (C : Set Bˣ) (hC : C ∈ 𝓝 (1 : Bˣ))
    (D : Set Bˣ) (hD : D ∈ 𝓝 (1 : Bˣ)) :
    {x : Bˣ | ∃ l ∈ A ∩ (upperCornerUnits F he.one_sub : Set Bˣ),
      ∃ m ∈ C ∩ (leviUnits F (e := e) : Set Bˣ),
      ∃ u ∈ D ∩ (upperCornerUnits F he : Set Bˣ), x = l * m * u} ∈ 𝓝 (1 : Bˣ) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  obtain ⟨W, hW, h1W, l, m, u, hl, hm, hu, hprod⟩ :=
    idempotentLocalGaussFactorization F (e := e) he
  let w : W := ⟨1, h1W⟩
  let L (x : W) := upperCornerUnit F he.one_sub (l x)
  let M (x : W) := Units.map (Subalgebra.centralizer F ({e} : Set B)).val.toMonoidHom (m x)
  let U (x : W) := upperCornerUnit F he (u x)
  have hL (x : W) : L x ∈ upperCornerUnits F he.one_sub := ⟨Multiplicative.ofAdd (l x), rfl⟩
  have hM (x : W) : M x ∈ leviUnits F (e := e) := ⟨m x, rfl⟩
  have hU (x : W) : U x ∈ upperCornerUnits F he := ⟨Multiplicative.ofAdd (u x), rfl⟩
  have hLc : Continuous L := Units.continuous_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp hl),
      continuous_const.sub (continuous_subtype_val.comp hl)⟩
  have hMc : Continuous M := (continuous_subtype_val.units_map
    (Subalgebra.centralizer F ({e} : Set B)).val.toMonoidHom).comp hm
  have hUc : Continuous U := Units.continuous_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp hu),
      continuous_const.sub (continuous_subtype_val.comp hu)⟩
  obtain ⟨hL1, hM1, hU1⟩ := gauss_unique F he _ (hL w) _ (hM w) _ (hU w)
    1 (one_mem _) 1 (one_mem _) 1 (one_mem _) (by simpa only [one_mul] using (show L w * M w * U w = 1 from (hprod w).symm))
  have hnear : ∀ᶠ x in 𝓝 w, L x ∈ A ∧ M x ∈ C ∧ U x ∈ D :=
    (hLc.continuousAt.eventually_mem (hL1 ▸ hA)).and
      ((hMc.continuousAt.eventually_mem (hM1 ▸ hC)).and
        (hUc.continuousAt.eventually_mem (hU1 ▸ hD)))
  rw [← show w.val = (1 : Bˣ) from rfl, ← hW.isOpenEmbedding_subtypeVal.map_nhds_eq w]
  change ∀ᶠ x in 𝓝 w, ∃ l ∈ A ∩ (upperCornerUnits F he.one_sub : Set Bˣ),
    ∃ m ∈ C ∩ (leviUnits F (e := e) : Set Bˣ), ∃ u ∈ D ∩ (upperCornerUnits F he : Set Bˣ),
      x.val = l * m * u
  exact hnear.mono fun x hx =>
    ⟨L x, ⟨hx.1, hL x⟩, M x, ⟨hx.2.1, hM x⟩, U x, ⟨hx.2.2, hU x⟩, hprod x⟩

private theorem eventually_scalar_near_one {t : Fˣ}
    (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (C : Set Bˣ) (hC : IsCompact C) (W : Set Bˣ) (hW : W ∈ 𝓝 (1 : Bˣ)) :
    ∃ Z ∈ 𝓝 (1 : B), (Units.val : Bˣ → B) ⁻¹' Z ⊆ W ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ C, 1 + (t : F) ^ n • ((x : B) - 1) ∈ Z := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : ContinuousSMul F B := IsModuleTopology.toContinuousSMul F B
  have hind := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isInducing
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨Z, hZ, hZW⟩ := hW
  refine ⟨Z, hZ, hZW, ht.eventually (hC.eventually_forall_of_forall_eventually
    (P := fun (a : F) (x : Bˣ) => 1 + a • ((x : B) - 1) ∈ Z) ?_)⟩
  intro x _
  let f : F × Bˣ → B := fun z => 1 + z.1 • ((z.2 : B) - 1)
  have hf : Continuous f := continuous_const.add (continuous_fst.smul
    ((Units.continuous_val.comp continuous_snd).sub continuous_const))
  exact (hf.continuousAt (x := (0, x))).eventually_mem
    (by simpa [f] using hZ)

/-- Applying the opposite Iwahori basis theorem to the two Peirce corners gives an adapted
compact open basis for Jacquet restriction to the idempotent centralizer. -/
theorem hasIwahoriContractionBasis (he : IsIdempotentElem e) :
    Jacquet.HasIwahoriContractionBasis (upperCornerUnits F he) (leviUnits F (e := e))
      (upperCornerUnits F he.one_sub) := by
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F
  let : NonarchimedeanGroup Bˣ := nonarchimedeanGroup_units F
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  obtain ⟨t, ht⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  let c : Bˣ := Units.map (algebraMap F B).toMonoidHom t
  have hcval : (c : B) = algebraMap F B (t : F) := rfl
  have hc : ∀ a : B, (c : B) * a = a * c := Algebra.commutes (t : F)
  let g := contraction he c hc
  have hg : g ∈ leviUnits F (e := e) := by
    rw [leviUnits_eq_leviGroup, mem_leviGroup]
    change ((c : B) * e + (1 - e)) * e = e * ((c : B) * e + (1 - e))
    rw [add_mul, mul_add, mul_assoc (c : B), he.eq, one_sub_mul_eq_zero he,
      mul_one_sub_eq_zero he, add_zero, add_zero, ← mul_assoc, ← hc e, mul_assoc, he.eq]
  apply Jacquet.HasOppositeIwahoriContractionBasis.hasIwahoriContractionBasis (g := g)
  refine Jacquet.hasOppositeIwahoriContractionBasis_of_contraction
    (isClosed_upperCornerUnits F he.one_sub) (isClosed_upperCornerUnits F he) hg
    (fun m hm => (contraction_comm_levi he c hc ((leviUnits_eq_leviGroup F (e := e)) ▸ hm)).symm)
    ((leviUnits_one_sub F (e := e)).symm ▸ leviUnits_le_normalizer_upperCornerUnits F he.one_sub)
    (leviUnits_le_normalizer_upperCornerUnits F he) (gauss_unique F he) (gauss_cell F he) ?_ ?_
  · intro C hC hCU W hW
    obtain ⟨Z, _, hZW, hevent⟩ := eventually_scalar_near_one F ht C hC W hW
    filter_upwards [hevent] with n hn x hx
    apply hZW
    change ((g ^ n * x * (g ^ n)⁻¹ : Bˣ) : B) ∈ Z
    rw [(pow_conj_upper he c hc n ((upperCornerUnits_eq_upperGroup F he) ▸ hCU hx)).2]
    simpa only [Algebra.smul_def, map_pow, hcval] using hn x hx
  · intro C hC hCO W hW
    obtain ⟨Z, _, hZW, hevent⟩ := eventually_scalar_near_one F ht C hC W hW
    filter_upwards [hevent] with n hn x hx
    apply hZW
    change (((g ^ n)⁻¹ * x * g ^ n : Bˣ) : B) ∈ Z
    have hxO := hCO hx
    rw [upperCornerUnits_eq_upperGroup F he.one_sub] at hxO
    rw [(pow_conj_lower he c hc n hxO).2]
    simpa only [Algebra.smul_def, map_pow, hcval] using hn x hx

end Topology

end Langlands.GodementJacquet.SimpleAlgebra.IdempotentParabolic

import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.IntertwinedResidueDeterminantStatement
import Langlands.BushnellKutzko.PureStratumApproximationSlope
import Langlands.BushnellKutzko.SimpleCharacterTransferComparison
import Langlands.BushnellKutzko.RelativeLatticeChain
import Langlands.BushnellKutzko.SimpleCharacterTransferRelative
import Langlands.BushnellKutzko.SimpleStratumPairGroups

/-! # Relative determinants on the intertwining intersection -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko

universe uF uE uV

variable {F : Type uF} [Field F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

section IntegralDeterminant

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type uE} [Field E] [Algebra F E] [Module E V] [IsScalarTower F E V]

/-- A relative automorphism preserving the base chain in both directions has
relative determinant a unit of the integral closure. -/
theorem exists_integerUnit_relative_det (L : LatticeChain 𝒪[F] F V)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (x : (Module.End E V)ˣ) (hx : relativeEndUnits E x ∈ L.unitFiltration 0) :
    ∃ a : (subfieldIntegers F E)ˣ,
      ((a : subfieldIntegers F E) : E) = LinearMap.det (x : Module.End E V) := by
  let := L.finiteDimensional_subfield E
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let C := L.relativeLatticeChain hE (isIntegral_iff_mem_spectralInteger F E)
  have hint {t : (Module.End E V)ˣ} (ht : relativeEndUnits E t ∈ L.unitFiltration 0) :
      IsIntegral 𝒪[F] (LinearMap.det (t : Module.End E V)) := by
    apply (isIntegral_iff_mem_spectralInteger F E _).mpr
    apply PureApproximation.det_mem_integer_of_endFiltration_zero C
    apply (L.mem_relativeLatticeChain_endFiltration hE (isIntegral_iff_mem_spectralInteger F E)
      0 (t : Module.End E V)).mpr
    exact L.mem_order_iff_mem_endFiltration.mp ht.1
  let d := Units.map (LinearMap.det : Module.End E V →* E) x
  have hxi : relativeEndUnits E x⁻¹ ∈ L.unitFiltration 0 := by
    rw [map_inv]
    exact inv_mem hx
  have hdi : IsIntegral 𝒪[F] ((d⁻¹ : Eˣ) : E) := by
    simpa only [d, Units.coe_map_inv] using hint hxi
  exact ⟨{ val := ⟨d, hint hx⟩
           inv := ⟨(d⁻¹ : Eˣ), hdi⟩
           val_inv := Subtype.ext d.val_inv
           inv_val := Subtype.ext d.inv_val }, rfl⟩

end IntegralDeterminant

section Character

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The residue determinant condition in the classification of beta-extensions. -/
def BetaExtensionDeterminantCondition
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (ξ : simpleJ S.chain S.n S.b q.tail →* ℂˣ) : Prop :=
  letI := hS.1.1.fst.toField
  haveI : FiniteDimensional F (elementAlgebra S.b) :=
    S.chain.finiteDimensional_subfield (elementAlgebra S.b)
  haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
  ∃ χ : (ResidueField (subfieldIntegers F (elementAlgebra S.b)))ˣ →* ℂˣ,
    ∀ (x : (Module.End (elementAlgebra S.b) V)ˣ)
      (hx : relativeEndUnits (elementAlgebra S.b) x ∈ relativeUnitFiltration S.chain S.b 0)
      (a : (subfieldIntegers F (elementAlgebra S.b))ˣ),
        ((a : subfieldIntegers F (elementAlgebra S.b)) : elementAlgebra S.b) =
          LinearMap.det (x : Module.End (elementAlgebra S.b) V) →
        ξ ⟨relativeEndUnits (elementAlgebra S.b) x,
            relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail hx⟩ =
          χ (Units.map (residue (subfieldIntegers F (elementAlgebra S.b))) a)

/-- Full centralizer intertwining forces the residue determinant description of a character
trivial on `J^1`. Apply the residue determinant criterion to the relative lattice chain. -/
theorem determinantCondition_of_centralizerIntertwining
    (criterion : IntertwinedResidueDeterminantStatement.{uV, uV})
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (ξ : simpleJ S.chain S.n S.b q.tail →* ℂˣ)
    (htriv : ∀ j : simpleJ S.chain S.n S.b q.tail,
      (j : G) ∈ simpleJGroup S.chain S.n S.b q.tail 1 → ξ j = 1)
    (hI : ∀ y ∈ centralizerUnitGroup S.b, y ∈ characterSelfIntertwining ξ) :
    BetaExtensionDeterminantCondition S hS q ξ := by
  let := hS.1.1.fst.toField
  let E := elementAlgebra S.b
  let := S.chain.finiteDimensional_subfield E
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let hE := hS.1.1.snd
  let hInt := isIntegral_iff_mem_spectralInteger F E
  let C := S.chain.relativeLatticeChain hE hInt
  let ι := relativeEndUnits (F := F) (V := V) E
  have hcentral (x : (Module.End E V)ˣ) : ι x ∈ centralizerUnitGroup S.b := by
    rw [← relativeEndUnits_range_eq_centralizer S.b hS.1.1.fst]
    exact ⟨x, rfl⟩
  have hUnit (m : ℕ) (x : (Module.End E V)ˣ) :
      ι x ∈ relativeUnitFiltration S.chain S.b m ↔ x ∈ C.unitFiltration m := by
    have hiff := S.chain.mem_unitFiltration_restrictScalars_iff C
      (S.chain.mem_relativeLatticeChain hE hInt) m x
    exact ⟨fun hx => hiff.mp hx.2, fun hx => ⟨hcentral x, hiff.mpr hx⟩⟩
  let J := simpleJ S.chain S.n S.b q.tail
  let ιJ : C.unitFiltration 0 →* J :=
    (ι.comp (C.unitFiltration 0).subtype).codRestrict J fun x =>
      relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail ((hUnit 0 x.val).mpr x.property)
  let ξE := ξ.comp ιJ
  have htrivE (x : C.unitFiltration 0) (hx : x.val ∈ C.unitFiltration 1) : ξE x = 1 :=
    htriv (ιJ x) (relativeUnitFiltration_one_le_simpleJGroup_one S.chain S.n S.b q.tail
      ((hUnit 1 x.val).mpr hx))
  have hIE (y : (Module.End E V)ˣ) : y ∈ characterSelfIntertwining ξE := by
    intro x hx
    let z : C.unitFiltration 0 := ⟨y * x.val * y⁻¹, hx⟩
    have he : (ιJ z).val = ι y * (ιJ x).val * (ι y)⁻¹ := by
      change ι (y * x.val * y⁻¹) = ι y * ι x.val * (ι y)⁻¹
      simp only [map_mul, map_inv]
    have hz : ι y * (ιJ x).val * (ι y)⁻¹ ∈ J := he ▸ (ιJ z).property
    have hz' : ιJ z = ⟨_, hz⟩ := Subtype.ext he
    change ξ (ιJ z) = ξ (ιJ x)
    rw [hz']
    exact hI (ι y) (hcentral y) (ιJ x) hz
  obtain ⟨χ, hχ⟩ := criterion E V C ξE htrivE hIE
  let e := subfieldIntegerEquiv F E
  let _ : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  let d := Units.map (ResidueField.mapEquiv e).toRingHom.toMonoidHom
  refine ⟨χ.comp d, ?_⟩
  intro x hx a ha
  let a' := Units.map e.toRingHom.toMonoidHom a
  have ha' : ((a' : 𝒪[E]) : E) = LinearMap.det (x : Module.End E V) := ha
  have hres : d (Units.map (residue (subfieldIntegers F E)) a) = Units.map (residue 𝒪[E]) a' :=
    Units.ext (ResidueField.map_residue e.toRingHom (a : subfieldIntegers F E))
  exact (hχ ⟨x, (hUnit 0 x).mp hx⟩ a' ha').trans (congrArg χ hres.symm)

/-- A character prescribed by the residue determinant on `U(𝔅_β)` is
intertwined there by all centralizer units. -/
theorem relativeUnit_character_intertwines_of_det
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (ξ : simpleJ S.chain S.n S.b q.tail →* ℂˣ)
    (hξ : BetaExtensionDeterminantCondition S hS q ξ) :
    ∀ y ∈ centralizerUnitGroup S.b,
      y ∈ characterSelfIntertwining (ξ.comp (Subgroup.inclusion
        (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail))) := by
  let := hS.1.1.fst.toField
  let E := elementAlgebra S.b
  let := S.chain.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  obtain ⟨χ, hχ⟩ := hξ
  let ι := relativeEndUnits (F := F) (V := V) E
  have hrange : ι.range = centralizerUnitGroup S.b := relativeEndUnits_range_eq_centralizer _ _
  intro y hy g hg
  obtain ⟨z, hz⟩ := hrange.symm ▸ hy
  obtain ⟨x, hx⟩ := hrange.symm ▸ g.2.1
  let x' := z * x * z⁻¹
  have hxM : ι x ∈ relativeUnitFiltration S.chain S.b 0 := hx ▸ g.2
  have hx' : ι x' = y * (g : G) * y⁻¹ := by
    simp only [x', map_mul, map_inv, hx, hz]
  have hx'M : ι x' ∈ relativeUnitFiltration S.chain S.b 0 := hx' ▸ hg
  obtain ⟨a, ha⟩ := exists_integerUnit_relative_det S.chain hS.1.1.snd x hxM.2
  have hdet : LinearMap.det (x' : Module.End E V) = LinearMap.det (x : Module.End E V) := by
    let d := Units.map (LinearMap.det : Module.End E V →* E)
    change ((d x' : Eˣ) : E) = ((d x : Eˣ) : E)
    have he : d x' = d x := by
      dsimp only [x']
      rw [map_mul, map_mul, map_inv, mul_comm (d z), mul_assoc, mul_inv_cancel, mul_one]
    exact congrArg Units.val he
  have he := (hχ x' hx'M a (ha.trans hdet.symm)).trans (hχ x hxM a ha).symm
  change ξ ⟨y * (g : G) * y⁻¹, _⟩ = ξ ⟨g, _⟩
  exact (congrArg ξ (Subtype.ext hx'.symm)).trans
    (he.trans (congrArg ξ (Subtype.ext hx)))

end Character

end Langlands.BushnellKutzko

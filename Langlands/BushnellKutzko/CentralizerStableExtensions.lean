import Langlands.BushnellKutzko.CoinductionMackeyIntertwining
import Langlands.BushnellKutzko.ExtensionCharacter
import Langlands.BushnellKutzko.LatticeRefinementBounds
import Langlands.BushnellKutzko.RefinedUnitStability
import Langlands.BushnellKutzko.RelativeLatticeChain
import Langlands.BushnellKutzko.SimpleCharacterTransferComparison
import Langlands.BushnellKutzko.SimpleCharacterTransferRelative

/-! # Extensions of a Heisenberg representation intertwined by the centralizer (BK93 (5.1.18)) -/

noncomputable section

open ValuativeRel Representation

namespace Langlands.BushnellKutzko

universe uF uE uV uW₁ uW₂

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

section Transport

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E] [Module E V]
  [IsScalarTower F E V]

/-- **Stability of refined relative units.** Let `L₂` refine `L₁`, both normalized by `E^×`, and
write `B^×` for the image of `Aut_E(V)`. A subgroup of `G` containing `B^× ∩ U¹(𝔄₁)` contains
`B^× ∩ U¹(𝔄₂)`, provided it is stable under conjugation by `B^×` within `B^× ∩ U¹(𝔄₂)`. -/
theorem relativeEndUnits_unitFiltration_one_le_of_conj_stable (L₁ L₂ : LatticeChain 𝒪[F] F V)
    (hL₁ : ∀ a : Eˣ, subfieldUnits F E V a ∈ L₁.stabilizer)
    (hL₂ : ∀ a : Eˣ, subfieldUnits F E V a ∈ L₂.stabilizer)
    (href : ∀ i, ∃ j, L₂.lattice j = L₁.lattice i) (N : Subgroup G)
    (hN : (relativeEndUnits (F := F) (V := V) E).range ⊓ L₁.unitFiltration 1 ≤ N)
    (hstab : ∀ y ∈ (relativeEndUnits (F := F) (V := V) E).range,
      ∀ x ∈ (relativeEndUnits (F := F) (V := V) E).range ⊓ L₂.unitFiltration 1,
        y⁻¹ * x * y ∈ L₂.unitFiltration 1 → y⁻¹ * x * y ∈ N → x ∈ N) :
    (relativeEndUnits (F := F) (V := V) E).range ⊓ L₂.unitFiltration 1 ≤ N := by
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let C₁ := L₁.relativeLatticeChain hL₁ (isIntegral_iff_mem_spectralInteger F E)
  let C₂ := L₂.relativeLatticeChain hL₂ (isIntegral_iff_mem_spectralInteger F E)
  have hrefC : ∀ i, ∃ j, C₂.lattice j = C₁.lattice i := by
    intro i
    obtain ⟨j, hj⟩ := href i
    refine ⟨j, ?_⟩
    ext v
    change v ∈ L₂.lattice j ↔ v ∈ L₁.lattice i
    rw [hj]
  have hmem₁ (x : (Module.End E V)ˣ) :=
    L₁.mem_unitFiltration_restrictScalars_iff C₁ (fun _ _ => Iff.rfl) 1 x
  have hmem₂ (x : (Module.End E V)ˣ) :=
    L₂.mem_unitFiltration_restrictScalars_iff C₂ (fun _ _ => Iff.rfl) 1 x
  have key : C₂.unitFiltration 1 ≤ N.comap (relativeEndUnits E) := by
    refine LatticeChain.unitFiltration_one_le_of_conj_stable hrefC _ ?_ ?_
    · intro x hx
      exact hN ⟨⟨x, rfl⟩, (hmem₁ x).mpr hx⟩
    · intro y x hx hyx hN'
      refine hstab (relativeEndUnits E y) ⟨y, rfl⟩ (relativeEndUnits E x)
        ⟨⟨x, rfl⟩, (hmem₂ x).mpr hx⟩ ?_ ?_
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact (hmem₂ _).mpr hyx
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact hN'
  rintro g ⟨⟨x, rfl⟩, hg⟩
  exact key ((hmem₂ x).mp hg)

end Transport

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem subfieldUnits_mem_stabilizer_of_eq {β b : A} (hbb : b = β)
    (hf : IsField (elementAlgebra β)) (hf' : IsField (elementAlgebra b))
    (L : LatticeChain 𝒪[F] F V)
    (h : letI := hf'.toField
      ∀ a : (elementAlgebra b)ˣ, subfieldUnits F (elementAlgebra b) V a ∈ L.stabilizer) :
    letI := hf.toField
    ∀ a : (elementAlgebra β)ˣ, subfieldUnits F (elementAlgebra β) V a ∈ L.stabilizer := by
  subst hbb
  exact h

section Twist

variable {K : Type*} [Group K] {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem twist_eq_self_of_forall_eq_one (χ : K →* ℂˣ) (hχ : ∀ g, χ g = 1)
    (ρ : Representation ℂ K X) : Langlands.twist χ ρ = ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change ((χ g : ℂˣ) : ℂ) • ρ g v = ρ g v
  rw [hχ g, Units.val_one, one_smul]

end Twist

set_option maxHeartbeats 2000000 in
/-- **BK93 (5.1.18), uniqueness form.** Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the same `β`,
the lattices of `𝔄₁` being among those of `𝔄₂`. Two representations of `U¹(𝔅₂) J¹₁` whose
restrictions to `J¹₁` are equivalent and irreducible, which are both intertwined by every
element of `B^×`, and for which these intertwining spaces on `J¹₁` are lines, are equivalent.

The representations differ by a character of `U¹(𝔅₂) J¹₁ / J¹₁` intertwined by `B^×`; it is
trivial on `U¹(𝔅₁) ≤ J¹₁`, hence trivial by stability of refined relative units. -/
theorem equiv_of_centralizer_intertwined_extensions (S₁ S₂ : Stratum 𝒪[F] F V)
    (hb : S₂.b = S₁.b) (hr₁ : S₁.r = 0) (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple)
    (q₁ : S₁.DefiningSequenceChoice)
    (href : ∀ i, ∃ j, S₂.chain.lattice j = S₁.chain.lattice i)
    {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂]
    (ρ₁ : Representation ℂ ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₁)
    (ρ₂ : Representation ℂ ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₂)
    (hirr : Representation.IsIrreducible (ρ₁.comp (Subgroup.inclusion le_sup_right)))
    (e : Representation.Equiv (ρ₁.comp (Subgroup.inclusion le_sup_right))
      (ρ₂.comp (Subgroup.inclusion le_sup_right)))
    (hdim : ∀ y ∈ centralizerUnitGroup S₁.b, Module.finrank ℂ (intertwiningSpace
      (ρ₁.comp (Subgroup.inclusion le_sup_right)) (ρ₁.comp (Subgroup.inclusion le_sup_right)) y)
        = 1)
    (hI₁ : ∀ y ∈ centralizerUnitGroup S₁.b, Intertwines ρ₁ ρ₁ y)
    (hI₂ : ∀ y ∈ centralizerUnitGroup S₁.b, Intertwines ρ₂ ρ₂ y) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  classical
  let β := S₁.b
  let J1 := simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
  let U2 := relativeUnitFiltration S₂.chain S₁.b 1
  let Q := U2 ⊔ J1
  have hJQ : J1 ≤ Q := le_sup_right
  -- `J¹₁` is normal in `Q`
  have hA : S₂.chain.endFiltration 0 ≤ S₁.chain.endFiltration 0 := fun x hx =>
    S₁.chain.mem_order_iff_mem_endFiltration.1
      ((LatticeChain.refinement_order_endFiltration_bounds href).1
        (S₂.chain.mem_order_iff_mem_endFiltration.2 hx))
  have hK := ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).2.2.1 1).2
  have hQN : Q ≤ Subgroup.normalizer (J1 : Set G) :=
    sup_le (relativeUnitFiltration_le_normalizer_simpleJGroup hA S₁.n β q₁.tail hK 1)
      Subgroup.le_normalizer
  let N' : Subgroup Q := J1.subgroupOf Q
  let : N'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hJQ).mpr hQN
  let iso : N' ≃* J1 := Subgroup.subgroupOfEquivOfLe hJQ
  have hirr' : Representation.IsIrreducible
      ((ρ₁.comp (Subgroup.inclusion hJQ)).comp iso.toMonoidHom) :=
    Langlands.CuspidalSupport.JacquetLength.isIrreducible_comp _ iso.surjective hirr
  have e' : Representation.Equiv (ρ₁.comp N'.subtype) (ρ₂.comp N'.subtype) :=
    compRepresentationEquiv e iso.toMonoidHom
  obtain ⟨χ, hχN, ⟨E⟩⟩ := exists_character_twist_of_equiv_restriction N' ρ₁ ρ₂ hirr' e'
  have hχ1 : ∀ n : Q, (n : G) ∈ J1 → χ n = 1 := fun n hn => hχN hn
  have hstab : ∀ y ∈ centralizerUnitGroup S₁.b, y ∈ characterSelfIntertwining χ := by
    intro y hy
    exact character_of_intertwines_twist ρ₁ χ hJQ hχ1 y (hI₁ y hy)
      ((hI₂ y hy).of_equiv E.symm E.symm) (hdim y hy)
  -- the kernel of `χ`, as a subgroup of `G`
  let Nsub : Subgroup G := χ.ker.map Q.subtype
  have hmemN : ∀ (x : G) (hx : x ∈ Q), χ ⟨x, hx⟩ = 1 → x ∈ Nsub :=
    fun x hx h => ⟨⟨x, hx⟩, h, rfl⟩
  have hNQ : ∀ x ∈ Nsub, ∃ hx : x ∈ Q, χ ⟨x, hx⟩ = 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2, hq⟩
  -- stability of refined relative units
  let := hs₁.1.1.fst.toField
  have := S₁.chain.finiteDimensional
  have := S₁.chain.finiteDimensional_subfield (elementAlgebra β)
  have hrange := relativeEndUnits_range_eq_centralizer β hs₁.1.1.fst
  have hL₂ := subfieldUnits_mem_stabilizer_of_eq hb hs₁.1.1.fst hs₂.1.1.fst S₂.chain hs₂.1.1.snd
  have key := relativeEndUnits_unitFiltration_one_le_of_conj_stable (E := elementAlgebra β)
    S₁.chain S₂.chain hs₁.1.1.snd hL₂ href Nsub
  rw [hrange] at key
  have hU2 : U2 ≤ Nsub := by
    refine key ?_ ?_
    · intro g hg
      have hgJ : g ∈ J1 := relativeUnitFiltration_one_le_simpleJGroup_one _ _ _ _ hg
      exact hmemN g (hJQ hgJ) (hχ1 ⟨g, hJQ hgJ⟩ hgJ)
    · intro y hy x hx _ hyx
      obtain ⟨hyxQ, hχyx⟩ := hNQ _ hyx
      have hxQ : x ∈ Q := Subgroup.mem_sup_left hx
      refine hmemN x hxQ ?_
      have hconj : y * ((⟨y⁻¹ * x * y, hyxQ⟩ : Q) : G) * y⁻¹ ∈ Q := by
        simpa [mul_assoc] using hxQ
      have h := hstab y hy ⟨y⁻¹ * x * y, hyxQ⟩ hconj
      rw [hχyx] at h
      rw [← h]
      congr 1
      apply Subtype.ext
      simp [mul_assoc]
  have hJ1 : J1 ≤ Nsub := fun j hj => hmemN j (hJQ hj) (hχ1 ⟨j, hJQ hj⟩ hj)
  have htriv : ∀ q : Q, χ q = 1 := by
    intro q
    obtain ⟨hq, h⟩ := hNQ q (sup_le hU2 hJ1 q.2)
    exact h
  rw [twist_eq_self_of_forall_eq_one χ htriv] at E
  exact ⟨E⟩

end Langlands.BushnellKutzko

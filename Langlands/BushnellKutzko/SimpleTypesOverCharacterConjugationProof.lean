import Langlands.BushnellKutzko.SimpleTypesOverCharacterConjugationStatement
import Langlands.BushnellKutzko.SimpleTypeTransportProof
import Langlands.BushnellKutzko.SimpleTypesOverCharacterExtensions
import Langlands.BushnellKutzko.SimpleTypesOverCharacterReductions
import Langlands.BushnellKutzko.SimpleTypesFiniteParabolics
import Langlands.BushnellKutzko.SubfieldLayerObstructions
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Transport of the types over conjugate simple characters (BK94 (3.4)) -/

noncomputable section

open ValuativeRel IsLocalRing Langlands.Group.RelativeWeyl

namespace Langlands.BushnellKutzko

universe uF uV uW

private theorem tensorPowerRestriction_of_matched_actions
    {H H' U U' W X : Type*} [Group H] [Group H'] [Group U] [Group U']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {e : ℕ} (s : Fin e ≃ Fin e) (μ : H ≃* H') (σ₀ : Representation ℂ H X)
    (σ : Representation ℂ U W) (σ' : Representation ℂ U' W)
    (φ : U →* (Fin e → H)) (φ' : U' →* (Fin e → H'))
    (Eσ : σ.Equiv ((tensorPowerRepresentation σ₀ e).comp φ))
    (hmatch : ∀ u', ∃ u, σ' u' = σ u ∧ ∀ i, φ' u' i = μ (φ u (s i))) :
    Nonempty (σ'.Equiv ((tensorPowerRepresentation (σ₀.comp μ.symm.toMonoidHom) e).comp φ')) := by
  let t := FiniteTensor.reindexGroup (fun _ => H) s
  let E := FiniteTensor.reindexEquiv s (fun _ => σ₀)
  refine ⟨Representation.Equiv.mk (Eσ.toLinearEquiv.trans E.toLinearEquiv) fun u' => ?_⟩
  obtain ⟨u, hσ, hφ⟩ := hmatch u'
  have hφ' : φ' u' = (MonoidHom.piMap fun _ : Fin e => μ.toMonoidHom) (t (φ u)) := funext hφ
  have htarget := DFunLike.congr_fun (tensorPowerRepresentation_comp_piMap σ₀ μ e) (t (φ u))
  change tensorPowerRepresentation (σ₀.comp μ.symm.toMonoidHom) e
    ((MonoidHom.piMap fun _ : Fin e => μ.toMonoidHom) (t (φ u))) =
      tensorPowerRepresentation σ₀ e (t (φ u)) at htarget
  apply LinearMap.ext
  intro x
  have hEσ : Eσ (σ u x) = tensorPowerRepresentation σ₀ e (φ u) (Eσ x) :=
    DFunLike.congr_fun (Eσ.isIntertwining' u) x
  have hE := FiniteTensor.reindexEquiv_apply_action s (fun _ => σ₀) (t (φ u)) (Eσ x)
  change E (tensorPowerRepresentation σ₀ e (t.symm (t (φ u))) (Eσ x)) =
    tensorPowerRepresentation σ₀ e (t (φ u)) (E (Eσ x)) at hE
  rw [MulEquiv.symm_apply_apply] at hE
  change E (Eσ (σ' u' x)) = tensorPowerRepresentation (σ₀.comp μ.symm.toMonoidHom) e
    (φ' u') (E (Eσ x))
  rwa [hσ, hEσ, hφ', htarget]

private theorem isPairIsomorphic_transport_identity {G : Type*} [Group G]
    {J K J' K' : Subgroup G} {W X : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ J W} {σ : Representation ℂ K X}
    {ρ' : Representation ℂ J' W} {σ' : Representation ℂ K' X}
    (h : IsPairIsomorphic ρ σ) (hJ : J' = J) (hK : K' = K)
    (a : J' →* J) (b : K' →* K) (ha : ∀ j, (a j : G) = j) (hb : ∀ k, (b k : G) = k)
    (hρ : ∀ j, ρ' j = ρ (a j)) (hσ : ∀ k, σ' k = σ (b k)) : IsPairIsomorphic ρ' σ' := by
  obtain ⟨hJK, ⟨E⟩⟩ := h
  let h' := hJ.trans (hJK.trans hK.symm)
  refine ⟨h', ⟨equivOfPullback E b (fun x => ?_) hσ⟩⟩
  change ρ' ((MulEquiv.subgroupCongr h').symm x) = ρ ((MulEquiv.subgroupCongr hJK).symm (b x))
  rw [hρ]
  apply congrArg ρ
  apply Subtype.ext
  simp only [ha, hb, MulEquiv.subgroupCongr_symm_apply]

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

local notation "G" => (Module.End F V)ˣ
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "U[" S "]" => relativeUnitFiltration (Stratum.chain S) (Stratum.b S) 0
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0

set_option maxHeartbeats 1800000 in
/-- The same representation realizes simple type data in either presentation of a
common simple character on an order. -/
private theorem isSimpleTypeDataOver_of_characterPair_eq [FiniteDimensional F V]
    (ψF : AddChar F ℂ) (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
    (q' : T.DefiningSequenceChoice) {e : ℕ} (hr' : T.r = 0) (hT : T.IsSimple)
    (ho : S.chain.order = T.chain.order) (hn : S.n = T.n)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ' : θ' ∈ C[ψF,T,q'])
    (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩)
    {J : Subgroup G} {ρ : Representation ℂ J W} (h : IsSimpleTypeDataOver ψF S q e θ ρ) :
    IsSimpleTypeDataOver ψF T q' e θ' ρ := by
  obtain ⟨hψ, hr, hP, hS, he, hθ, dη, η, hη, dκ, κ, hκ, f, d, σ₀, hirr, hcusp, b, φ, hred,
    dσ, σ, hσsm, hσtriv, ⟨Eσ⟩, hpair⟩ := h
  obtain ⟨hJ, hJ₁⟩ := simpleJ_eq_of_characterPair_eq ψF hψ S T q q' hr hr' hS hT ho hθ hθ' hp
  have hJc : J[T,q'] = conjugateSubgroup 1 J[S,q] := by
    simpa only [conjugateSubgroup_one] using hJ.symm
  have hJ₁c : J₁[T,q'] = conjugateSubgroup 1 J₁[S,q] := by
    simpa only [conjugateSubgroup_one] using hJ₁.symm
  let pJ := (conjEquivOfEq 1 hJc).symm
  have hpJ (j : J[T,q']) : (pJ j : G) = j := by
    simp only [pJ, coe_conjEquivOfEq_symm, inv_one, one_mul, mul_one]
  let η' := η.comp (conjEquivOfEq 1 hJ₁c).symm.toMonoidHom
  let κ' := κ.comp pJ.toMonoidHom
  let σ' := σ.comp pJ.toMonoidHom
  obtain ⟨hη', hκ'⟩ := extensions_of_characterPair_eq ψF hψ S T q q' hr hr' hS hT
    hθ hθ' hp hJc hJ₁c hη hκ
  have hσtriv' (j : J[T,q']) (hj : (j : G) ∈ J₁[T,q']) : σ' j = 1 := by
    apply hσtriv
    change (pJ j : G) ∈ J₁[S,q]
    rwa [hpJ, hJ₁]
  let := hS.1.1.fst.toField
  let := hT.1.1.fst.toField
  let E := elementAlgebra S.b
  let E' := elementAlgebra T.b
  have : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have : FiniteDimensional F E' := T.chain.finiteDimensional_subfield E'
  have := subfieldIntegers_isDiscreteValuationRing F E
  have := subfieldIntegers_isDiscreteValuationRing F E'
  let k := ResidueField (subfieldIntegers F E)
  let k' := ResidueField (subfieldIntegers F E')
  have : Finite k := S.chain.finite_subfieldResidueField E
  have : Finite k' := T.chain.finite_subfieldResidueField E'
  obtain ⟨he', γ, s, b', φ', hred', hquot⟩ :=
    exists_layerReduction_of_characterPair_eq ψF hψ S T q q' hr hr' hS hT ho hn hP hθ hθ' hp
      he b φ hred
  let μ := generalLinearMapEquiv γ f
  let σ₀' := σ₀.comp μ.symm.toMonoidHom
  let ι : U[S] →* J[S,q] := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _)
  let ι' : U[T] →* J[T,q'] := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _)
  have hmatch (u' : U[T]) : ∃ u : U[S], (σ'.comp ι') u' = (σ.comp ι) u ∧
      ∀ i, φ' u' i = μ (φ u (s i)) := by
    obtain ⟨u, y, hy, huy⟩ := exists_relativeUnit_mul_simpleJOne S T q q' hr hS hJ u'
    let jy : J[S,q] := ⟨y, simpleJGroup_one_le_simpleJ _ _ _ _ hy⟩
    have hmul : pJ (ι' u') = ι u * jy := Subtype.ext ((hpJ (ι' u')).trans huy.symm)
    refine ⟨u, ?_, hquot u u' hy huy⟩
    change σ (pJ (ι' u')) = σ (ι u)
    rw [hmul, map_mul, hσtriv jy hy, mul_one]
  refine ⟨hψ, hr', ho ▸ hP, hT, he', hθ', dη, η', hη', dκ, κ', hκ', f, d, σ₀',
    isIrreducible_comp_mulEquiv σ₀ μ.symm hirr, GeneralLinear.isCuspidal_comp_fieldEquiv γ hcusp,
    b', φ', hred', dσ, σ', hσsm.conj 1 hJc, hσtriv', ?_, ?_⟩
  · exact tensorPowerRestriction_of_matched_actions s μ σ₀ (σ.comp ι) (σ'.comp ι')
      φ φ' Eσ hmatch
  · exact isPairIsomorphic_transport_identity hpair rfl hJ.symm (MonoidHom.id J) pJ.toMonoidHom
      (fun _ => rfl) hpJ (fun _ => rfl) (fun _ => rfl)

private theorem isSimpleTypeDataOver_comp_subgroupCongr
    (ψF : AddChar F ℂ) (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) {e : ℕ}
    {θ : H[S,q] →* ℂˣ} {J J' : Subgroup G} {ρ : Representation ℂ J W}
    (hJ : J' = J) (h : IsSimpleTypeDataOver ψF S q e θ ρ) :
    IsSimpleTypeDataOver ψF S q e θ (ρ.comp (MulEquiv.subgroupCongr hJ).toMonoidHom) := by
  subst J'
  exact h

/-- **Transport of types over conjugate simple characters** (BK94 (3.4)). -/
theorem simpleTypesOverCharacterConjugation :
    SimpleTypesOverCharacterConjugationStatement.{uF, uV, uW} := by
  intro F _ _ _ _ V _ _ _ ψF hψ _hdim S T q q' hS hT hr hr' hn ho hP θ hθ θ' hθ' G₀ J₁ J₂ u hp
  have hJ : J₂ = conjugateSubgroup (u : G₀)⁻¹ J₁ :=
    simpleJ_eq_conjugate_of_characterPair_eq ψF hψ S T q q' hr hr' hS hT ho hθ hθ' u hp
  refine ⟨hJ, fun W _ _ ρ ⟨e, h⟩ => ?_⟩
  let g : G₀ := (u : G₀)⁻¹
  obtain ⟨Sg, qg, θg, hchain, hng, _, _, hpg, hg⟩ := isSimpleTypeDataOver_conj ψF g ρ S q e θ h
  have hl (i : ℤ) : Sg.chain.lattice i = S.chain.lattice i := by
    rw [hchain]
    exact S.chain.map_lattice_of_mem_unitFiltration_zero (inv_mem u.property) i
  have hog : Sg.chain.order = S.chain.order := by
    ext x
    simp only [LatticeChain.mem_order, hl]
  have hp' : (⟨_, θg⟩ : CharacterPair G₀) = ⟨_, θ'⟩ := by
    rw [hpg, hp]
    simp only [g, inv_inv]
  have h' := isSimpleTypeDataOver_of_characterPair_eq ψF Sg T qg q' hr' hT (hog.trans ho)
    (hng.trans hn) hθ' hp' hg
  exact ⟨e, isSimpleTypeDataOver_comp_subgroupCongr ψF T q' hJ h'⟩

end Langlands.BushnellKutzko

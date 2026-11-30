import Langlands.BushnellKutzko.SimpleCharacterRestrictionLow
import Langlands.BushnellKutzko.BetaExtensionAlgebra
import Langlands.BushnellKutzko.CorestrictionLatticeDual
import Langlands.BushnellKutzko.StratumEquivalenceCritical
import Langlands.BushnellKutzko.StratumEquivalenceOrder
import Langlands.Topology.ComplexCharacterExtension

/-! # Beta-extension existence for a scalar stratum -/

noncomputable section

set_option autoImplicit false

open ValuativeRel Representation

namespace Langlands.BushnellKutzko

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F]
  {V : Type uV} [AddCommGroup V] [Module F V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

local notation "G" => (Module.End F V)ˣ

section Terminal

variable (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : Module.End F V)

/-- The scalar terminal lattices give `H^m = U^m(𝔄)`. -/
theorem simpleHGroup_scalar_nil (hβ : elementAlgebra β = ⊥) (m : ℕ) :
    simpleHGroup L n β [] m = L.unitFiltration m := by
  apply le_antisymm (simpleHGroup_le_unitFiltration L n β [] m)
  intro x hx
  apply Subgroup.subset_closure
  refine ⟨hx, Submodule.mem_sup_left ?_⟩
  rw [StratumEquivalence.centralizerLattice_zero_of_bot L hβ]
  exact L.mem_order_iff_mem_endFiltration.mp hx.1

/-- The scalar terminal lattices give `J^m = U^m(𝔄)`. -/
theorem simpleJGroup_scalar_nil (hβ : elementAlgebra β = ⊥) (m : ℕ) :
    simpleJGroup L n β [] m = L.unitFiltration m :=
  le_antisymm (simpleJGroup_le_unitFiltration L n β [] m)
    ((simpleHGroup_scalar_nil L n β hβ m) ▸ simpleHGroup_le_simpleJGroup L n β [] m)

end Terminal

section ScalarDeterminant

variable {β : Module.End F V}

omit [ValuativeRel F] in
/-- When `F[β]` is scalar, every `F`-linear endomorphism is `F[β]`-linear. -/
private def scalarEnd (hβ : elementAlgebra β = ⊥) :
    Module.End F V →+* Module.End (elementAlgebra β) V where
  toFun t :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun a v => by
        have ha : (a : Module.End F V) ∈ (⊥ : Subalgebra F (Module.End F V)) := by
          rw [← hβ]
          exact a.property
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha
        change t ((a : Module.End F V) v) = (a : Module.End F V) (t v)
        rw [← hc]
        exact t.map_smul c v }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

omit [ValuativeRel F] in
/-- A character satisfying the scalar simple-character determinant condition
extends to a character on the ambient group. -/
private theorem exists_global_character_of_scalar {H : Subgroup G} (χ : H →* ℂˣ)
    (hβ : elementAlgebra β = ⊥) (hχ : factorsThroughCentralizerDet β χ) :
    ∃ χG : G →* ℂˣ, χG.comp H.subtype = χ := by
  obtain ⟨hE, hχ⟩ := hχ
  let := hE.toField
  let E := elementAlgebra β
  let pre := H.comap (relativeEndUnits E)
  let detE := Units.map (LinearMap.det : Module.End E V →* E)
  let d := detE.comp (Subgroup.subtype pre)
  obtain ⟨χ₀, hχ₀⟩ := hχ
  obtain ⟨χE, hχE⟩ := Langlands.Topology.exists_complex_character_extension
    (Subgroup.subtype d.range) Subtype.val_injective χ₀
  let ι := Units.map (scalarEnd hβ).toMonoidHom
  refine ⟨χE.comp (detE.comp ι), MonoidHom.ext fun g => ?_⟩
  have hg : relativeEndUnits E (ι g) = (g : G) := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    rfl
  let x : pre := ⟨ι g, show relativeEndUnits E (ι g) ∈ H from hg ▸ g.2⟩
  change χE (detE (ι g)) = χ g
  calc
    χE (detE (ι g)) = χ₀ (d.rangeRestrict x) := DFunLike.congr_fun hχE (d.rangeRestrict x)
    _ = χ ⟨relativeEndUnits E x, x.2⟩ := (hχ₀ x).symm
    _ = χ g := congrArg χ (Subtype.ext hg)

end ScalarDeterminant

section Existence

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem equiv_of_nonzero_intertwiner_from_line {Q : Type*} [Group Q]
    {ρ : Representation ℂ Q ℂ} {σ : Representation ℂ Q W} (hσ : σ.IsIrreducible)
    (T : ρ.IntertwiningMap σ) (hT : T ≠ 0) : Nonempty (Representation.Equiv ρ σ) := by
  let := hσ
  have hscalar (c : ℂ) : T.toLinearMap c = c • T 1 := by
    simpa using T.toLinearMap.map_smul c 1
  have hT1 : T 1 ≠ 0 := by
    intro h
    apply hT
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    simp [hscalar, h]
  have hinj : Function.Injective T := fun z w h => by
    apply smul_left_injective ℂ hT1
    change T.toLinearMap z = T.toLinearMap w at h
    simpa only [hscalar] using h
  exact ⟨T.ofBijective ⟨hinj, (IsIrreducible.surjective_or_eq_zero T).resolve_right hT⟩⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem character_extension_equiv {H J₁ J : Subgroup G}
    (hH : H = J₁) (hHJ : H ≤ J₁) (hJ : J₁ ≤ J)
    (θ : H →* ℂˣ) (η : Representation ℂ J₁ W) (hη : η.IsIrreducible)
    (hθ : ∃ T : (characterRepresentation θ).IntertwiningMap
      (η.comp (Subgroup.inclusion hHJ)), T ≠ 0)
    (χG : G →* ℂˣ) (hχG : χG.comp H.subtype = θ) :
    Nonempty (Representation.Equiv
      ((characterRepresentation (χG.comp J.subtype)).comp (Subgroup.inclusion hJ)) η) := by
  let i := Subgroup.inclusion hJ
  let ι := Subgroup.inclusion hHJ
  let κ := characterRepresentation (χG.comp J.subtype)
  have hκH : (κ.comp i).comp ι = characterRepresentation θ := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro z
    change (χG (x : G) : ℂ) * z = (θ x : ℂ) * z
    rw [show χG (x : G) = θ x from DFunLike.congr_fun hχG x]
  have hsurj : Function.Surjective ι := fun j => ⟨⟨j, hH.ge j.2⟩, Subtype.ext rfl⟩
  have hηH : IsIrreducible (η.comp ι) :=
    Langlands.Induction.isIrreducible_comp_of_surjective η ι hsurj hη
  obtain ⟨T, hT⟩ := hθ
  obtain ⟨e⟩ := equiv_of_nonzero_intertwiner_from_line hηH T hT
  rw [← hκH] at e
  exact ⟨compRepresentationEquiv e (Subgroup.inclusion hH.ge)⟩

private theorem scalar_extension_smooth
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (L : LatticeChain 𝒪[F] F V) (n : ℤ) (hn : 0 < n) (β : Module.End F V)
    (hβ : elementAlgebra β = ⊥) (hval : L.valuation β = ((-n : ℤ) : WithTop ℤ))
    (θ : simpleHGroup L n β [] 1 →* ℂˣ) (hθ : θ ∈ simpleCharacters ψF L n β [] 0)
    (χG : G →* ℂˣ) (hχG : χG.comp (simpleHGroup L n β [] 1).subtype = θ) :
    IsSmoothRepresentation (characterRepresentation (χG.comp (simpleJ L n β []).subtype)) := by
  let k := (n + 1).toNat
  have hk : (k : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  have h1 : 1 ≤ k := by omega
  have hcut : (simpleHCutoff n).toNat ≤ k := by
    dsimp [simpleHCutoff, k]
    omega
  refine ⟨L, k, fun g hg => ?_⟩
  have hg₁ : (g : G) ∈ simpleHGroup L n β [] 1 := by
    rw [simpleHGroup_scalar_nil L n β hβ 1]
    exact L.unitFiltration_antitone h1 hg
  let g₁ : simpleHGroup L n β [] 1 := ⟨g, hg₁⟩
  have hx : β * ((g : G) : Module.End F V) - β ∈ L.endFiltration 1 := by
    have hb : β ∈ L.endFiltration (-n) := (StratumEquivalence.mem_of_valuation_eq hval).1
    have hm := L.mul_mem_endFiltration hb hg.2.2
    rwa [hk, neg_add_cancel_left, mul_sub, mul_one] at hm
  obtain ⟨a, ha, he⟩ := L.trace_mem_maximalIdealInField hx
  have haψ : ψF (algebraMap 𝒪[F] F a) = 1 := hψ.1 a ha
  have hvalθ := hθ.1 g₁ (L.unitFiltration_antitone hcut hg)
  rw [elementCharacter_apply, traceCharacter_apply, mul_sub, mul_one, ← he, haψ] at hvalθ
  have hvalκ : (χG g : ℂ) = 1 :=
    (congrArg Units.val (DFunLike.congr_fun hχG g₁)).trans hvalθ
  change (χG g : ℂ) • LinearMap.id = 1
  rw [hvalκ, one_smul, Module.End.one_eq_id]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem global_character_self_intertwines (K : Subgroup G) (χG : G →* ℂˣ) (y : G) :
    y ∈ representationSelfIntertwining (characterRepresentation (χG.comp K.subtype)) := by
  apply (mem_representationIntertwining_characterRepresentation_iff _ _ y).mpr
  intro g hg
  change χG (y * g * y⁻¹) = χG g
  rw [map_mul, map_mul, map_inv, mul_comm (χG y), mul_assoc, mul_inv_cancel, mul_one]

private theorem betaExtension_scalar_nil
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (L : LatticeChain 𝒪[F] F V) (n : ℤ) (hn : 0 < n) (β : Module.End F V)
    (hβ : elementAlgebra β = ⊥) (hval : L.valuation β = ((-n : ℤ) : WithTop ℤ))
    (θ : simpleHGroup L n β [] 1 →* ℂˣ) (hθ : θ ∈ simpleCharacters ψF L n β [] 0)
    (η : Representation ℂ (simpleJGroup L n β [] 1) W)
    (hη : IsHeisenbergRepresentation L n β [] θ η) :
    ∃ (d : ℕ) (κ : Representation ℂ (simpleJ L n β []) (Fin d → ℂ)),
      IsBetaExtension L n β [] η κ := by
  obtain ⟨χG, hχG⟩ := exists_global_character_of_scalar θ hβ hθ.2
  apply betaExtension_on_coordinates
    (κ := characterRepresentation (χG.comp (simpleJ L n β []).subtype))
  have hH := (simpleHGroup_scalar_nil L n β hβ 1).trans (simpleJGroup_scalar_nil L n β hβ 1).symm
  exact ⟨inferInstance, scalar_extension_smooth ψF hψ L n hn β hβ hval θ hθ χG hχG,
    character_extension_equiv hH (simpleHGroup_le_simpleJGroup L n β [] 1)
      (simpleJGroup_one_le_simpleJ L n β []) θ η hη.2.2.1 hη.2.2.2 χG hχG,
    fun y _ => global_character_self_intertwines (simpleJ L n β []) χG y⟩

/-- A scalar simple stratum admits a beta extension of every Heisenberg
representation above its simple character. This is the scalar case of BK93 (5.2.2)(i). -/
theorem betaExtension_exists_of_scalar
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hS : S.IsSimple)
    (hβ : elementAlgebra S.b = ⊥) (q : S.DefiningSequenceChoice)
    (θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ)
    (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0)
    (η : Representation ℂ (simpleJGroup S.chain S.n S.b q.tail 1) W)
    (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η) :
    ∃ (d : ℕ) (κ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin d → ℂ)),
      IsBetaExtension S.chain S.n S.b q.tail η κ := by
  have hn : 0 < S.n := hr ▸ S.r_lt_n
  have htail := q.tail_eq_nil_of_scalar hβ
  revert θ η
  rw [htail]
  intro θ hθ η hη
  exact betaExtension_scalar_nil ψF hψ S.chain S.n hn S.b hβ hS.1.2 θ hθ η hη

end Existence

end Langlands.BushnellKutzko

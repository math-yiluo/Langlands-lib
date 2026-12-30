import Langlands.Endoscopy.Classification.ProperUnitQuotient
import Langlands.ClassFieldTheory.Local.OpenFiniteIndexSeparationProof
import Langlands.HarmonicAnalysis.CharacterSeparation

/-! # Testing a Weil quotient by characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification.UnitChart
open Parameter Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w f l b
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {V : Type l} [Group V] [TopologicalSpace V] {G : Type u} [Group G]

/-- The characters with continuous pullback detect the identity in the quotient,
and every finite-image continuous character descends to the quotient. -/
structure CharacterTests (a : V →* G) : Prop where
  separate : ∀ x, (∀ η : G →* ℂˣ, Continuous (η.comp a) → η x = 1) → x = 1
  descend : ∀ χ : V →ₜ* ℂˣ, (Set.range χ).Finite → ∃ η : G →* ℂˣ, η.comp a = χ.toMonoidHom

theorem CharacterTests.pull {a : V →* G} (h : CharacterTests a)
    {H : Type b} [Group H] [TopologicalSpace H] (j : H ≃ₜ* V) :
    CharacterTests (a.comp j.toMonoidHom) where
  separate x hx := h.separate x fun η hη => hx η (hη.comp j.continuous)
  descend χ hf := by
    let χ' : V →ₜ* ℂˣ := ⟨χ.toMonoidHom.comp j.symm.toMonoidHom,χ.continuous.comp j.symm.continuous⟩
    have hf' : (Set.range χ').Finite := hf.subset fun _ ⟨v,hv⟩ => ⟨j.symm v,hv⟩
    obtain ⟨η,hη⟩ := h.descend χ' hf'
    refine ⟨η,MonoidHom.ext fun x => ?_⟩
    have he := DFunLike.congr_fun hη (j x)
    change η (a (j x)) = χ (j.symm (j x)) at he
    rw [j.symm_apply_apply] at he
    exact he

private theorem detects (x : F.Carrierˣ) (hx : x ≠ 1) :
    letI := F.canonicalTopologicalData.topology
    ∃ χ : F.Carrierˣ →ₜ* ℂˣ, (Set.range χ).Finite ∧ χ x ≠ 1 := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  obtain ⟨N,hN,hf,hn⟩ := T.exists_open_finiteIndex_excluding x hx
  let : DiscreteTopology (F.Carrierˣ ⧸ N) := QuotientGroup.discreteTopology hN
  let q : F.Carrierˣ →ₜ* F.Carrierˣ ⧸ N :=
    { QuotientGroup.mk' N with continuous_toFun := QuotientGroup.continuous_mk }
  have hq : q x ≠ 1 := fun h => hn ((QuotientGroup.eq_one_iff x).mp h)
  obtain ⟨χ,hχ⟩ := HarmonicAnalysis.CharacterSeparation.exists_discrete_character (q x) hq
  refine ⟨χ.comp q,?_,hχ⟩
  exact (Set.finite_range χ).subset fun _ ⟨y,hy⟩ => ⟨q y,hy⟩

variable (e : ReciprocityCandidate F) (a : localWeilGroup F →* G)

theorem CharacterTests.kernel (h : CharacterTests a) : (reciprocityHom F e).ker = a.ker := by
  let := F.canonicalTopologicalData.topology
  ext z
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hz
    apply h.separate
    intro η hη
    let χ : localWeilGroup F →ₜ* ℂˣ := ⟨η.comp a,hη⟩
    let ξ := LocalFactor.RankOne.fieldCharacter F e χ
    change χ z = 1
    rw [← LocalFactor.RankOne.weilCharacter_fieldCharacter F e χ]
    change ξ (reciprocityHom F e z) = 1
    rw [hz,map_one]
  · intro hz
    by_contra hn
    obtain ⟨χ,hf,hχ⟩ := detects (F := F) _ hn
    let ξ := LocalFactor.RankOne.weilCharacter F e χ
    have hf' : (Set.range ξ).Finite := hf.subset fun _ ⟨w,hw⟩ => ⟨reciprocityHom F e w,hw⟩
    obtain ⟨η,hη⟩ := h.descend ξ hf'
    apply hχ
    change ξ.toMonoidHom z = 1
    rw [← hη,MonoidHom.comp_apply,hz,map_one]

theorem CharacterTests.intermediate_kernel (e : ReciprocityFamily F) {E : Extension F}
    {b : weilSubgroup F E →* G} (h : CharacterTests b) :
    letI := (fieldData F E).topology
    (reciprocityUnits F e E).toMonoidHom.ker = b.ker := by
  have hk := (h.pull (standaloneWeilEquiv F E)).kernel (F := E.asPadicField (p := p))
    (intermediateReciprocityCandidate F e E) _
  ext z
  obtain ⟨w,rfl⟩ := (standaloneWeilEquiv F E).surjective z
  exact SetLike.ext_iff.mp hk w

variable {D : ECR.Catalog.{u,v,w}} {a : localWeilGroup F →* D.U}

theorem Realizes.tests {U : UnitChart F D} (h : U.Realizes e a) : CharacterTests a := by
  let := F.canonicalTopologicalData.topology
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := U.units.surjective x
    by_contra hn
    have hy : y ≠ 1 := by rintro rfl; exact hn (map_one _)
    obtain ⟨χ,_,hχ⟩ := detects (F := F) y hy
    let η := χ.toMonoidHom.comp U.units.symm.toMonoidHom
    have he : η.comp a = (LocalFactor.RankOne.weilCharacter F e χ).toMonoidHom := by
      apply MonoidHom.ext
      intro z
      change χ (U.units.symm (a z)) = χ (reciprocityHom F e z)
      rw [← h z,U.units.symm_apply_apply]
    have hw := hx η (by rw [he]; exact (LocalFactor.RankOne.weilCharacter F e χ).continuous)
    change χ (U.units.symm (U.units y)) = 1 at hw
    rw [U.units.symm_apply_apply] at hw
    exact hχ hw
  · intro χ _
    let ξ := LocalFactor.RankOne.fieldCharacter F e χ
    refine ⟨ξ.toMonoidHom.comp U.units.symm.toMonoidHom, MonoidHom.ext fun z => ?_⟩
    change ξ (U.units.symm (a z)) = χ z
    rw [← h z,U.units.symm_apply_apply]
    exact DFunLike.congr_fun (LocalFactor.RankOne.weilCharacter_fieldCharacter F e χ) z

theorem existsUnique_iff_characters (hc : ∀ η, D.character η → Continuous (η.comp a)) :
    (∃! U : UnitChart F D, Realizes e a U) ↔ Function.Surjective a ∧ CharacterTests a := by
  have h := existsUnique_iff (D := D) e a hc
  exact ⟨fun k => ⟨(h.mp k).1,Realizes.tests e k.choose_spec.1⟩,
    fun k => h.mpr ⟨k.1,k.2.kernel e a⟩⟩

end Langlands.Endoscopy.Classification.UnitChart

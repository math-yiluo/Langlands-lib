import Langlands.Endoscopy.Classification.ProperTwistMatrix
import Langlands.Endoscopy.ECR.WeilReciprocity
import Langlands.LocalFactor.DeligneHenniartIntermediateGeometricProof

/-! # Unit coordinates determined by the Weil quotient -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i f r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}

namespace UnitChart
variable {D : ECR.Catalog.{u,v,w}} (e : ReciprocityCandidate F)
    (a : localWeilGroup F →* D.U)

/-- Compatibility of the unit coordinates with the given map from the Weil group. -/
def Realizes (U : UnitChart F D) : Prop := ∀ z, U.units (reciprocityHom F e z) = a z

/-- The character topology of the unit chart follows by descent. -/
theorem existsUnique_iff (hc : ∀ η, D.character η → Continuous (η.comp a)) :
    (∃! U : UnitChart F D, Realizes e a U) ↔
      Function.Surjective a ∧ (reciprocityHom F e).ker = a.ker := by
  constructor
  · rintro ⟨U,hu,_⟩
    constructor
    · intro x
      obtain ⟨y,rfl⟩ := U.units.surjective x
      obtain ⟨z,rfl⟩ := reciprocityHom_surjective F e y
      exact ⟨z,(hu z).symm⟩
    · ext z
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hu z,map_eq_one_iff _ U.units.injective]
  rintro ⟨ha,hk⟩
  let b := QuotientGroup.quotientKerEquivOfSurjective (reciprocityHom F e)
    (reciprocityHom_surjective F e)
  let d := QuotientGroup.quotientKerEquivOfSurjective a ha
  let j := b.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans d)
  have hj (z) : j (reciprocityHom F e z) = a z := by
    change d (QuotientGroup.quotientMulEquivOfEq hk (b.symm (b (QuotientGroup.mk z)))) = _
    rw [b.symm_apply_apply]
    rfl
  have cont : ∀ η, D.character η → letI := F.canonicalTopologicalData.topology
      Continuous (η.comp j.toMonoidHom) := by
    let := F.canonicalTopologicalData.topology
    intro η hη
    let χ : localWeilGroup F →ₜ* ℂˣ := ⟨η.comp a,hc η hη⟩
    let ξ := LocalFactor.RankOne.fieldCharacter F e χ
    have heq : η.comp j.toMonoidHom = ξ.toMonoidHom := by
      ext x
      obtain ⟨z,rfl⟩ := reciprocityHom_surjective F e x
      change (η (j (reciprocityHom F e z)) : ℂ) =
        (LocalFactor.RankOne.weilCharacter F e ξ z : ℂ)
      rw [hj, LocalFactor.RankOne.weilCharacter_fieldCharacter]
      rfl
    rw [heq]
    exact ξ.continuous
  refine ⟨⟨j,cont⟩,hj,?_⟩
  rintro ⟨k,hk'⟩ h
  have heq : k = j := by
    ext x
    obtain ⟨z,rfl⟩ := reciprocityHom_surjective F e x
    exact (h z).trans (hj z).symm
  subst k
  rfl

end UnitChart

namespace PacketTable.OrdinaryCatalog
variable {B : PacketTable.{f,v,w,i,f,max f r,o} (W := localWeilGroup F) none}
    (M : B.OrdinaryCatalog) (e : ReciprocityCandidate F)

theorem twists_of_units {U : UnitChart F B.C} (h : U.Realizes e M.toUnits) :
    B.ReciprocityTwists (F := F) M.rep e U := by
  intro η hη hs b
  obtain ⟨χ,hχ,he,hb⟩ := M.twist η hη hs b
  refine ⟨χ,hχ,he.trans ?_,hb⟩
  ext z
  change (η (M.toUnits z) : ℂ) = (η (U.units (reciprocityHom F e z)) : ℂ)
  rw [h z]

theorem units_of_quotient (ha : Function.Surjective M.toUnits)
    (hk : (reciprocityHom F e).ker = M.toUnits.ker) :
    ∃ U : UnitChart F B.C, U.Realizes e M.toUnits ∧ B.ReciprocityTwists (F := F) M.rep e U ∧
      ∀ x, B.C.conjugate x = x := by
  obtain ⟨U,hU,_⟩ := (UnitChart.existsUnique_iff (D := B.C) e M.toUnits M.continuous).mpr ⟨ha,hk⟩
  refine ⟨U,hU,M.twists_of_units e hU,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := ha x
  exact M.fixed z

end PacketTable.OrdinaryCatalog

namespace UnitChart
variable {D : ECR.Catalog.{u,v,w}} {E : Extension F} {s : QuadraticWeilLift F E}
    (R : ECR.WeilPullback D s) (e : ReciprocityFamily F)
local instance fieldTopology (K : PadicField.{f} p) (L : Extension K) : TopologicalSpace L.field :=
  (fieldData K L).topology
local notation "EP" => E.asPadicField (p := p)
local notation "eP" => intermediateReciprocityCandidate F e E

/-- Use the standalone Weil group of the quadratic field to compare kernels. -/
def standalone : localWeilGroup EP →* D.U :=
  R.toUnits.comp (standaloneWeilEquiv F E).toMonoidHom

theorem quadratic (he : NormalizedReciprocity F e) (ha : Function.Surjective R.toUnits)
    (hk : (reciprocityUnits F e E).toMonoidHom.ker = R.toUnits.ker) :
    IsGeometricReciprocity EP eP ∧
    ∃ U : UnitChart EP D, U.Realizes eP (standalone R) ∧
      (∀ z, U.units (reciprocityUnits F e E z) = R.toUnits z) ∧
      ∀ x, U.units (Units.map s.fieldAction.toMonoidHom x) = D.conjugate (U.units x) := by
  refine ⟨intermediateGeometricProof p F e he E,?_⟩
  have hc : ∀ η, D.character η → Continuous (η.comp (standalone R)) :=
    fun η hη => (R.continuous η hη).comp (standaloneWeilEquiv F E).continuous
  have ker : (reciprocityHom EP eP).ker = (standalone R).ker := by
    ext z
    exact SetLike.ext_iff.mp hk (standaloneWeilEquiv F E z)
  obtain ⟨U,hU,_⟩ := (existsUnique_iff (D := D) eP (standalone R) hc).mpr
    ⟨ha.comp (standaloneWeilEquiv F E).surjective,ker⟩
  have h (z) : U.units (reciprocityUnits F e E z) = R.toUnits z := by
    obtain ⟨w,rfl⟩ := (standaloneWeilEquiv F E).surjective z
    exact hU w
  refine ⟨U,hU,h,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := reciprocityUnits_surjective F e E x
  rw [← s.reciprocity_action e he,h,h,R.action]

end UnitChart
end Langlands.Endoscopy.Classification

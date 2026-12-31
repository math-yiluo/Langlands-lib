import Langlands.Endoscopy.Classification.ProperLineCoverage

/-! # The quotient detected by degree-one determinants -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind Langlands.Weil.Local Langlands.Correspondence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o l f
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} {q : V →* B.C.U}

/-- Simultaneous evaluation of the determinants of the blocks of size one. -/
def lineMap (B : PacketTable.{u,v,w,i,g,r,o} K) :
    B.C.U →* ({b // B.C.dim b = 1} → ℂˣ) where
  toFun x b := B.C.det {b.val} x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

abbrev lineKernel (B : PacketTable.{u,v,w,i,g,r,o} K) := B.lineMap.ker

theorem mem_lineKernel (x : B.C.U) :
    x ∈ B.lineKernel ↔ ∀ b, B.C.dim b = 1 → B.C.det {b} x = 1 := by
  rw [lineKernel,MonoidHom.mem_ker]
  exact ⟨fun h b hb => congrFun h ⟨b,hb⟩,fun h => funext fun b => h b.val b.property⟩

theorem lineKernel_eq_bot : B.lineKernel = ⊥ ↔
    ∀ x, (∀ b, B.C.dim b = 1 → B.C.det {b} x = 1) → x = 1 := by
  simp only [eq_bot_iff,IsConcreteLE.le_iff,mem_lineKernel,Subgroup.mem_bot]

/-- Only the singleton comparison in degree one is used for the unit group. -/
def LineDeterminants (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (q : V →* B.C.U) : Prop :=
  ∀ b, B.C.dim b = 1 → ∀ z, B.C.det {b} (q z) = Matrix.GeneralLinearGroup.det ((ρ b).val ((z,1),1))

theorem WeilDeterminants.lines (hd : B.WeilDeterminants ρ q) : B.LineDeterminants ρ q :=
  fun b _ => hd b

namespace LineDeterminants
variable (hd : B.LineDeterminants ρ q) (hl : B.BoundedLines ρ)
include hd hl

theorem tests : UnitChart.CharacterTests ((QuotientGroup.mk' B.lineKernel).comp q) := by
  have factors (b) (hb : B.C.dim b = 1) : B.lineKernel ≤ (B.C.det {b}).ker :=
    fun x hx => (mem_lineKernel x).mp hx b hb
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective B.lineKernel x
    apply (QuotientGroup.eq_one_iff y).mpr
    apply (mem_lineKernel y).mpr
    intro b hb
    apply hx (QuotientGroup.lift B.lineKernel (B.C.det {b}) (factors b hb))
    change Continuous fun z => B.C.det {b} (q z)
    simp_rw [hd b hb]
    exact Matrix.GeneralLinearGroup.continuous_det.comp (ρ b).property.1.2.1
  · intro χ hf
    obtain ⟨b,hb,e⟩ := hl χ hf.isCompact.closure
    exact ⟨QuotientGroup.lift B.lineKernel (B.C.det {b}) (factors b hb),
      MonoidHom.ext fun z => (hd b hb z).trans (e z)⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p} (e : ReciprocityCandidate F)
    (j : localWeilGroup F ≃ₜ* V)

/-- This exactness on Weil elements does not require surjectivity onto the catalogue. -/
theorem kernel (z : localWeilGroup F) :
    q (j z) ∈ B.lineKernel ↔ reciprocityHom F e z = 1 := by
  have h := ((hd.tests hl).pull j).kernel e _
  exact (QuotientGroup.eq_one_iff (q (j z))).symm.trans (SetLike.ext_iff.mp h.symm z)

variable (hs : Function.Surjective q)
include hs

theorem image : B.lineKernel = (reciprocityHom F e).ker.map (q.comp j.toMonoidHom) := by
  ext x
  constructor
  · obtain ⟨z,rfl⟩ := hs.comp j.surjective x
    exact fun h => ⟨z,(hd.kernel hl e j z).mp h,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact (hd.kernel hl e j z).mpr hz

/-- The quotient is the field unit group, with a uniquely specified isomorphism. -/
theorem quotient : ∃! A : B.C.U ⧸ B.lineKernel ≃* F.Carrierˣ,
    ∀ z, A (QuotientGroup.mk' B.lineKernel (q (j z))) = reciprocityHom F e z := by
  let a := ((QuotientGroup.mk' B.lineKernel).comp q).comp j.toMonoidHom
  have ha : Function.Surjective a := (QuotientGroup.mk'_surjective _).comp (hs.comp j.surjective)
  have hk : (reciprocityHom F e).ker = a.ker := ((hd.tests hl).pull j).kernel e _
  let b := QuotientGroup.quotientKerEquivOfSurjective a ha
  let d := QuotientGroup.quotientKerEquivOfSurjective _ (reciprocityHom_surjective F e)
  let A := b.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans d)
  have hA (z) : A (a z) = reciprocityHom F e z := by
    change d (QuotientGroup.quotientMulEquivOfEq hk.symm (b.symm (b (QuotientGroup.mk z)))) = _
    rw [b.symm_apply_apply]
    rfl
  refine ⟨A,hA,?_⟩
  intro D hD
  apply MulEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := ha x
  exact (hD z).trans (hA z).symm

include e j in
/-- Every character with continuous pullback kills the common kernel. -/
theorem trivial (η : B.C.U →* ℂˣ) (hη : Continuous (η.comp q)) : B.lineKernel ≤ η.ker := by
  let := F.canonicalTopologicalData.topology
  let χ : localWeilGroup F →ₜ* ℂˣ :=
    ⟨(η.comp q).comp j.toMonoidHom,hη.comp j.continuous⟩
  rw [hd.image hl e j hs]
  rintro _ ⟨z,hz,rfl⟩
  change χ z = 1
  rw [← LocalFactor.RankOne.weilCharacter_fieldCharacter F e χ]
  change LocalFactor.RankOne.fieldCharacter F e χ (reciprocityHom F e z) = 1
  rw [MonoidHom.mem_ker.mp hz,map_one]

omit hs in
theorem existsUnique_iff (hc : ∀ η, B.C.character η → Continuous (η.comp q)) :
    (∃! U : UnitChart F B.C, UnitChart.Realizes e (q.comp j.toMonoidHom) U) ↔
      Function.Surjective q ∧ B.lineKernel = ⊥ := by
  rw [UnitChart.existsUnique_iff (D := B.C) e _ (fun η hη => (hc η hη).comp j.continuous)]
  constructor
  · rintro ⟨ha,hk⟩
    refine ⟨fun x => ?_,eq_bot_iff.mpr ?_⟩
    · obtain ⟨z,rfl⟩ := ha x
      exact ⟨j z,rfl⟩
    intro x hx
    obtain ⟨z,rfl⟩ := ha x
    exact (SetLike.ext_iff.mp hk z).mp ((hd.kernel hl e j z).mp hx)
  rintro ⟨h,hn⟩
  refine ⟨h.comp j.surjective,?_⟩
  ext z
  rw [MonoidHom.mem_ker,← hd.kernel hl e j,hn,Subgroup.mem_bot]
  rfl

end LineDeterminants
end Langlands.Endoscopy.Classification.PacketTable

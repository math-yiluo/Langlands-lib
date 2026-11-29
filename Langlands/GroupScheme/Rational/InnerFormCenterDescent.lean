import Langlands.GroupScheme.Rational.QuasiSplitInnerForm
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Adjoint.LocalIsomorphism

/-! # Descent of the full centre of an inner form -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k]
  {G A : GroupScheme (Spec (CommRingCat.of k))} {q : G ⟶ A}

/-- The adjoint action fixes each point of the full scheme-theoretic centre. -/
theorem IsAdjointQuotient.innerAction_act_of_mem_center (hq : IsAdjointQuotient q)
    {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ A.X) (z : T ⟶ G.X)
    (hz : z ∈ (center G).carrier T) : hq.innerAction.act x z = z := by
  let W := Over.mk (pullback.fst x.left q.hom.hom.left ≫ T.hom)
  let p : W ⟶ T := Over.homMk (pullback.fst x.left q.hom.hom.left) rfl
  let g : W ⟶ G.X := Over.homMk (pullback.snd x.left q.hom.hom.left) (by
    change pullback.snd x.left q.hom.hom.left ≫ G.X.hom =
      pullback.fst x.left q.hom.hom.left ≫ T.hom
    rw [← Over.w q.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x])
  have hqg : g ≫ q.hom.hom = p ≫ x := Over.OverMorphism.ext pullback.condition.symm
  let : Flat q.hom.hom.left := hq.flat
  let : Surjective q.hom.hom.left := hq.surjective
  let : IsAffineHom G.X.hom := hq.isConnectedReductive.isAffineHom
  let : IsAffineHom A.X.hom := hq.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let : IsAffineHom q.hom.hom.left := isAffineHom_of_isAffine _
  let : EffectiveEpi p.left := inferInstanceAs (EffectiveEpi (pullback.fst x.left q.hom.hom.left))
  have h : p ≫ hq.innerAction.act x z = p ≫ z := by
    rw [hq.innerAction.naturality, ← hqg, hq.innerAction_act_lift]
    rw [(hz W p g).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
  apply Over.OverMorphism.ext
  exact (cancel_epi p.left).mp (congrArg (fun y => y.left) h)

namespace QuasiSplitInnerForm

variable (d : QuasiSplitInnerForm G) {Z : GroupScheme (Spec (CommRingCat.of k))}
  (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)

local notation "b" => algebraBaseMap k d.carrier
local notation "𝒰" => Over.mk b
local notation "C" => GroupScheme.baseChange b
local notation "j" => kernelι d.quotient

include hz

private theorem kernel_center_iso_baseChange :
    ∃ e : (C).obj (kernel d.quotient) ≅ (C).obj Z,
      e.hom ≫ (C).map z = (C).map j ≫ d.localIso.toBaseChangeIso.hom := by
  have hmodel := d.isQuasiSplit.isConnectedReductive
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension
    ((connectedReductiveFieldExtensionStatement k d.carrier d.model hmodel).of_iso
      d.localIso.toBaseChangeIso.symm)
  have hjE := schemeTheoreticCenterBaseChangeStatement k d.carrier d.model (kernel d.quotient)
    j hmodel d.isAdjointQuotient.kernelCenter
  have hzE := schemeTheoreticCenterBaseChangeStatement k d.carrier G Z z hG hz
  have hj' := hjE.comp_iso d.localIso.toBaseChangeIso
  have heq := hj'.2.trans hzE.2.symm
  exact ⟨IsClosedSubgroup.sourceIsoOfRangeEq hj'.1 hzE.1 heq,
    IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ heq⟩

/-- An inner twist of a quasi-split form has the same full centre as the
quasi-split model. The local centre comparison descends on the original cover. -/
theorem nonempty_kernelIsoCenter : Nonempty (kernel d.quotient ≅ Z) := by
  obtain ⟨e, he⟩ := d.kernel_center_iso_baseChange z hz
  let E : LocalGroupIso (kernel d.quotient) Z 𝒰 := LocalGroupIso.ofBaseChangeIso e
  have hlocal {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ 𝒰)
      (p : T ⟶ (kernel d.quotient).X) :
      E.toFun a p ≫ z.hom.hom = d.localIso.toFun a (p ≫ (j).hom.hom) := by
    have h := LocalGroupIso.ofBaseChangeIso_square (U := 𝒰) j z
      (show (baseChange (𝒰).hom).obj (kernel d.quotient) ≅ (baseChange (𝒰).hom).obj Z from e)
      d.localIso.toBaseChangeIso he.symm a p
    rw [LocalGroupIso.ofBaseChangeIso_toBaseChangeIso] at h
    exact h.symm
  let : IsClosedImmersion z.hom.hom.left := hz.1
  let : Mono z.hom.hom := Over.mono_of_mono_left _
  have hind : E.IsIndependent := by
    intro T a c p
    apply (cancel_mono z.hom.hom).mp
    change E.toFun a p ≫ z.hom.hom = E.toFun c p ≫ z.hom.hom
    rw [hlocal, hlocal]
    have h := d.hasDiscrepancy a c (p ≫ (j).hom.hom)
    rwa [d.isAdjointQuotient.innerAction_act_of_mem_center _ _
      (d.isAdjointQuotient.kernelCenter.isCentral T p)] at h
  obtain ⟨hb₁, hb₂, hb₃⟩ := fieldExtension_fpqc k d.carrier
  let : Surjective (𝒰).hom := hb₁
  let : Flat (𝒰).hom := hb₂
  let : QuasiCompact (𝒰).hom := hb₃
  exact ⟨E.descend hind⟩

end QuasiSplitInnerForm
end Langlands.GroupScheme

import Langlands.Ngo.Nonstandard.CameralCharacters
import Langlands.Ngo.Nonstandard.PicardPresentation

/-! # The local count comparison for corresponding cameral tori -/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard

open ToralTwist
universe u v i j y z

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  (g : M.space.bundle ≅ N.space.bundle)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle} {d : Over.mk r ⟶ N.base.bundle}
  (J : CameralTorus W c) (K : CameralTorus V d)
  (𝓙 : IntegralModel ↥𝒪[F] F J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[F] F K.group.toGrp)

/-- A comparison of counts formulated without Haar measures. The chart and the
morphism witnessing the index equation can both be chosen existentially. -/
def CameralCountComparison (m n : ℂ) : Prop :=
  ∃ (E : PairedCharts g J K) (l : ℕ) (p : J.group ⟶ K.group),
    (ringChar 𝓀[F]).Coprime l ∧ RepresentsMultiple E.left.char E.right.char ψ.pull l p ∧
    BalancedPicardCount 𝓙 𝓚 p m n

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cameral_locallyOfFiniteType : LocallyOfFiniteType J.group.X.hom :=
  J.torus.isTorus.isMultiplicativeType.locallyOfFiniteType

attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

variable {𝓙 𝓚} {mu : pointMeasure J.group} {nu : pointMeasure K.group}
  (P : PicardPresentation 𝓙 mu) (Q : PicardPresentation 𝓚 nu)

/-- Compatible measures give at least one simultaneous chart and one integral
representative in which equality of stable integrals implies the count comparison. -/
theorem cameralCountComparison_of_orbital (hm : CameralHaar ψ g J K mu nu)
    (he : P.orbital = Q.orbital) : CameralCountComparison ψ g J K 𝓙 𝓚 P.count Q.count := by
  obtain ⟨E, h⟩ := hm
  obtain ⟨l, p, hl, hp, _, hiff⟩ := balancedPicardCount_of_paired P Q ψ E.left.char E.right.char h
  exact ⟨E, l, p, hl, hp, hiff.mpr he⟩

section Corresponding

variable (h : M.base.bundle ≅ N.base.bundle) (K' : CameralTorus V (c ≫ h.hom))
  {𝓚' : IntegralModel ↥𝒪[F] F K'.group.toGrp} {nu' : pointMeasure K'.group}
  (Q' : PicardPresentation 𝓚' nu') (compat : CameralHaarStatement ψ g h c J K')
  (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
  (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤)
  (hm : CameralHaar ψ g J K' mu nu')

include compat good together paired reg hm in
/-- Under the cameral measure criterion, every eligible representative gives the
same test for the stable orbital identity. -/
theorem balancedPicardCount_iff_of_cameral (E : PairedCharts g J K')
    (l : ℕ) (p : J.group ⟶ K'.group) (hl : (ringChar 𝓀[F]).Coprime l)
    (hp : RepresentsMultiple E.left.char E.right.char ψ.pull l p) :
    BalancedPicardCount 𝓙 𝓚' p P.count Q'.count ↔ P.orbital = Q'.orbital := by
  have hmatch := ((compat good together paired reg).2.2 E mu nu').2 l p hl hp
  exact balancedPicardCount_iff P Q' p (hmatch.mp hm)

include compat good together paired reg hm in
/-- Thus the count comparison, with no prescribed chart or representative,
is equivalent to the stable orbital identity for these measures. -/
theorem cameralCountComparison_iff :
    CameralCountComparison ψ g J K' 𝓙 𝓚' P.count Q'.count ↔ P.orbital = Q'.orbital := by
  constructor
  · rintro ⟨E, l, p, hl, hp, he⟩
    exact (balancedPicardCount_iff_of_cameral ψ g J P h K' Q' compat good together paired reg hm
      E l p hl hp).mp he
  · exact cameralCountComparison_of_orbital ψ g J K' P Q' hm

end Corresponding
end Langlands.Ngo.Nonstandard

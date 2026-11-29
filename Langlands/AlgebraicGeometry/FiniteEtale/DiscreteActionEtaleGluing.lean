import Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionTestLifts
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.GroupScheme.SubgroupFunctor.EtaleLocality
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Étale gluing of maps to a geometric action realization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionRealization

variable {S : Scheme.{u}} [ConnectedSpace S] [IsLocallyNoetherian S]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {X : Type u} [MulAction (FundamentalGroup s hs) X]
  (R : DiscreteActionRealization s hs X)

private abbrev chartHom {T : Scheme.{u}} (b : T ⟶ S) : Over.mk b ⟶ Over.mk (𝟙 S) :=
  Over.homMk (U := Over.mk b) (V := Over.mk (𝟙 S)) b (Category.comp_id b)

private theorem overlapMaps_agree {T U : Scheme.{u}} [IsLocallyNoetherian T] [IsLocallyNoetherian U]
    (b : T ⟶ S) (c : U ⟶ S) [Etale c]
    (k : Over.mk b ⟶ R.over) (l : Over.mk c ⟶ R.over)
    (h : ∀ {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
      (a : Spec (.of Ω') ⟶ T) (d : Spec (.of Ω') ⟶ U), a ≫ b = d ≫ c →
      a ≫ k.left = d ≫ l.left) :
    pullback.fst b c ≫ k.left = pullback.snd b c ≫ l.left := by
  let Q := pullback b c
  let : Etale (pullback.fst b c) := inferInstance
  let : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst b c)
  apply Langlands.AlgebraicGeometry.component_hom_ext Q
  intro j
  let V := Langlands.AlgebraicGeometry.componentScheme Q j
  let a := Langlands.AlgebraicGeometry.componentι Q j ≫ pullback.fst b c
  let d := Langlands.AlgebraicGeometry.componentι Q j ≫ pullback.snd b c
  have had : a ≫ b = d ≫ c := by
    simp only [a, d, Category.assoc, pullback.condition]
  let k' : Over.mk (a ≫ b) ⟶ R.over :=
    Over.homMk (U := Over.mk (a ≫ b)) (V := Over.mk b) a rfl ≫ k
  let l' : Over.mk (a ≫ b) ⟶ R.over :=
    Over.homMk (U := Over.mk (a ≫ b)) (V := Over.mk c) d had.symm ≫ l
  let x := Classical.arbitrary V
  let Ω' := AlgebraicClosure (V.residueField x)
  let z : Spec (.of Ω') ⟶ V := Spec.algebraMap (V.residueField x) Ω' ≫ V.fromSpecResidueField x
  let t := z ≫ a ≫ b
  let p := Classical.choice (geometricPathExists s t hs (geometricFiberFinite t))
  let E := R.testHomEquiv (a ≫ b) z rfl (geometricFiberFinite z) p
  have he : k' = l' := by
    apply E.injective
    apply Subtype.ext
    change (R.testHomEquiv (a ≫ b) z rfl (geometricFiberFinite z) p k').val = _
    rw [R.testHomEquiv_val, R.testHomEquiv_val]
    apply congrArg (R.pointEquiv p)
    apply Over.OverMorphism.ext
    change z ≫ a ≫ k.left = z ≫ d ≫ l.left
    have hz : (z ≫ a) ≫ b = (z ≫ d) ≫ c :=
      (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) had).trans (Category.assoc _ _ _).symm)
    rw [← Category.assoc z a, ← Category.assoc z d]
    exact h (z ≫ a) (z ≫ d) hz
  have hleft : a ≫ k.left = d ≫ l.left :=
    congrArg (fun e : Over.mk (a ≫ b) ⟶ R.over => e.left) he
  simpa only [a, d, Category.assoc] using hleft

/-- Maps into an orbit-cover union glue along a jointly surjective étale family
if their geometric evaluations agree on the overlaps. -/
def glueTestMaps {J : Type u} {W : J → Scheme.{u}} [∀ j, IsLocallyNoetherian (W j)]
    (b : ∀ j, W j ⟶ S) (het : ∀ j, Etale (b j))
    (hcov : ∀ x : S, ∃ (j : J) (y : W j), b j y = x)
    (k : ∀ j, Over.mk (b j) ⟶ R.over)
    (hmatch : ∀ (i j : J) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
      (a : Spec (.of Ω') ⟶ W i) (c : Spec (.of Ω') ⟶ W j), a ≫ b i = c ≫ b j →
        a ≫ (k i).left = c ≫ (k j).left) :
    {l : Over.mk (𝟙 S) ⟶ R.over // ∀ j, chartHom (b j) ≫ l = k j} := by
  let 𝒰 : S.Cover (Scheme.precoverage @Etale) := Scheme.Cover.mkOfCovers J W b hcov het
  let : EffectiveEpiFamily W b := GroupScheme.SubgroupFunctor.effectiveEpiFamily_etaleCover 𝒰
  let k₀ (j : J) : W j ⟶ R.over.left := (k j).left
  have hc {Q : Scheme.{u}} (i j : J) (a : Q ⟶ W i) (c : Q ⟶ W j)
      (h : a ≫ b i = c ≫ b j) : a ≫ k₀ i = c ≫ k₀ j := by
    let : Etale (b j) := het j
    have hd := congrArg (pullback.lift a c h ≫ ·)
      (R.overlapMaps_agree (b i) (b j) (k i) (k j) (hmatch i j))
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using hd
  let l := EffectiveEpiFamily.desc W b k₀ hc
  have hl : l ≫ R.over.hom = 𝟙 S := by
    apply EffectiveEpiFamily.hom_ext W b
    intro j
    rw [← Category.assoc, EffectiveEpiFamily.fac]
    exact (Over.w (k j)).trans (Category.comp_id _).symm
  refine ⟨Over.homMk l hl, fun j => Over.OverMorphism.ext ?_⟩
  exact EffectiveEpiFamily.fac W b k₀ hc j

/-- Evaluation of a global section gives a monodromy-fixed element. -/
def baseFixedElement (l : Over.mk (𝟙 S) ⟶ R.over) :
    {x : X // ∀ g : FundamentalGroup s hs, g • x = x} := by
  let p := Iso.refl (fiberFunctor s hs)
  let x := R.testHomEquiv (𝟙 S) s (Category.comp_id s) hs p l
  refine ⟨x.val, ?_⟩
  intro g
  have hm : fundamentalGroupMap (𝟙 S) s s (Category.comp_id s) hs hs g = g :=
    DFunLike.congr_fun (fundamentalGroupMap_id s (Category.comp_id s) hs) g
  have he : Aut.autMulEquivOfIso p.symm g = g := by
    apply Aut.ext
    simp [p, Aut.autMulEquivOfIso]
  have hc := (congrArg (Aut.autMulEquivOfIso p.symm) hm).trans he
  exact (congrArg (fun a : FundamentalGroup s hs => a • x.val) hc).symm.trans (x.property g)

/-- Evaluation of a global section is independent of the field-valued point
and of the supplied isomorphism of fibre functors used to identify the value
in the reference action. -/
theorem baseFixedElement_val {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω') ⟶ S}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (l : Over.mk (𝟙 S) ⟶ R.over) :
    (R.baseFixedElement l).val = R.testValue (𝟙 S) t (Category.comp_id t) p l := by
  obtain ⟨⟨j, l'⟩, rfl⟩ := (R.homSumEquiv (𝟙 S)).symm.surjective l
  let l₀ : Over.mk (𝟙 S) ⟶ R.over := R.joinHom j l'
  change (R.testHomEquiv (𝟙 S) s (Category.comp_id s) hs (Iso.refl _) l₀).val = _
  rw [R.testHomEquiv_val]
  change R.testValue (𝟙 S) s (Category.comp_id s) (Iso.refl _) (R.joinHom j l') =
    R.testValue (𝟙 S) t (Category.comp_id t) p (R.joinHom j l')
  rw [R.testValue_joinHom, R.testValue_joinHom]
  let Y := R.coverAt j
  let I : Cover S := cover (𝟙 S)
  let m : I ⟶ Y := ObjectProperty.homMk l'
  let x : Fiber s I := chartHom s
  let y : Fiber t I := chartHom t
  have h : p.hom.app I x = y := by
    apply Over.OverMorphism.ext
    have he := Over.w (p.hom.app I x)
    change (p.hom.app I x).left ≫ 𝟙 S = t at he
    exact (Category.comp_id _).symm.trans he
  have he : p.hom.app Y (x ≫ m.hom) = y ≫ m.hom :=
    (ConcreteCategory.congr_hom (p.hom.naturality m) x).trans
      (congrArg (fun v : Fiber t I => v ≫ m.hom) h)
  have hc : x ≫ l' = p.inv.app Y (y ≫ l') := by
    change x ≫ m.hom = p.inv.app Y (y ≫ m.hom)
    rw [← he]
    exact (ConcreteCategory.congr_hom (p.hom_inv_id_app Y) _).symm
  exact congrArg (fun r : Fiber s Y => R.fiberEquiv ⟨j, r⟩) hc

end Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionRealization

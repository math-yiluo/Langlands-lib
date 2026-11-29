import Langlands.AlgebraicGeometry.FiniteEtale.GeometricContinuousActionEquivalenceProof
import Langlands.AlgebraicGeometry.FiniteEtale.PathPushforward

/-! # Lifts of connected tests to finite étale covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped FintypeCatDiscrete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.FiniteEtale

private def sectionFixedFiberEquiv
    {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ X) (ht : ∀ Y : Cover X, Finite (Fiber t Y))
    (Y : Cover X) :
    (Over.mk (𝟙 X) ⟶ Y.obj) ≃
      {y : Fiber t Y // ∀ g : FundamentalGroup t ht, g • y = y} := by
  letI : (continuousActionFunctor t ht).IsEquivalence :=
    geometricContinuousActionEquivalence t ht
  let I : Cover X := cover (𝟙 X)
  let e : Fiber t I := Over.homMk t (by
    change t ≫ 𝟙 X = t
    simp)
  have uniq : ∀ x : Fiber t I, x = e := by
    intro x
    apply Over.OverMorphism.ext
    simpa [I, cover, e] using (Over.w x)
  let ev : (Over.mk (𝟙 X) ⟶ Y.obj) →
      {y : Fiber t Y // ∀ g : FundamentalGroup t ht, g • y = y} :=
    fun k => ⟨e ≫ k, fun g => by
      calc
        g • (e ≫ k) = (g • e) ≫ k :=
          smul_naturality t ht (ObjectProperty.homMk k : I ⟶ Y) g e
        _ = e ≫ k := congrArg (fun x : Fiber t I => x ≫ k) (uniq (g • e))⟩
  refine Equiv.ofBijective ev ⟨?_, ?_⟩
  · intro k l hkl
    have eqC : (ObjectProperty.homMk k : I ⟶ Y) =
        ObjectProperty.homMk l := by
      apply (continuousActionFunctor t ht).map_injective
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      apply FintypeCat.hom_ext
      intro x
      change x ≫ k = x ≫ l
      rw [uniq x]
      exact congrArg Subtype.val hkl
    exact congrArg (fun f : I ⟶ Y => f.hom) eqC
  · intro y
    let k : (continuousActionFunctor t ht).obj I ⟶
        (continuousActionFunctor t ht).obj Y :=
      ObjectProperty.homMk
        { hom := FintypeCat.homMk (fun _ => y.val)
          comm := by
            intro g
            apply FintypeCat.hom_ext
            intro _
            exact (y.property g).symm }
    let c : I ⟶ Y := (continuousActionFunctor t ht).preimage k
    refine ⟨c.hom, Subtype.ext ?_⟩
    exact congrArg (fun f : (continuousActionFunctor t ht).obj I ⟶
      (continuousActionFunctor t ht).obj Y => f.hom.hom e)
        ((continuousActionFunctor t ht).map_preimage k)

private theorem sectionFixedFiberEquiv_apply
    {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ X) (ht : ∀ Y : Cover X, Finite (Fiber t Y))
    (Y : Cover X) (k : Over.mk (𝟙 X) ⟶ Y.obj) :
    (sectionFixedFiberEquiv t ht Y k).val.left = t ≫ k.left := rfl

private def testSectionEquiv {X Z : Scheme.{u}} (f : X ⟶ Z) (Y : Cover Z) :
    (Over.mk f ⟶ Y.obj) ≃
      (Over.mk (𝟙 X) ⟶ ((pullbackFunctor f).obj Y).obj) where
  toFun k := Over.homMk
    (pullback.lift k.left (𝟙 X) (by simp))
    (pullback.lift_snd _ _ _)
  invFun k := Over.homMk (k.left ≫ pullback.fst Y.obj.hom f) (by
    have hk : k.left ≫ pullback.snd Y.obj.hom f = 𝟙 X := Over.w k
    rw [Category.assoc, pullback.condition, ← Category.assoc, hk]
    simp)
  left_inv k := by
    apply Over.OverMorphism.ext
    simp
  right_inv k := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp
    · simpa using (Over.w k).symm

/-- Lifts of a connected test to a finite étale cover are its geometric fibre
points fixed by the test's fundamental group. -/
def testHomFixedFiberEquiv
    {X Z : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : X ⟶ Z) (t : Spec (.of Ω) ⟶ X) (s : Spec (.of Ω) ⟶ Z)
    (es : t ≫ f = s)
    (ht : ∀ Y : Cover X, Finite (Fiber t Y))
    (hs : ∀ Y : Cover Z, Finite (Fiber s Y)) (Y : Cover Z) :
    (Over.mk f ⟶ Y.obj) ≃
      {y : Fiber s Y //
        ∀ g : FundamentalGroup t ht, fundamentalGroupMap f t s es ht hs g • y = y} := by
  let pb := pullbackFiberEquiv f t s es Y
  refine ((testSectionEquiv f Y).trans
    ((sectionFixedFiberEquiv t ht ((pullbackFunctor f).obj Y)).trans ?_))
  refine
    { toFun := fun y => ⟨pb.symm y.val, ?_⟩
      invFun := fun y => ⟨pb y.val, ?_⟩
      left_inv := fun _ => Subtype.ext (pb.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (pb.symm_apply_apply _) }
  · intro g
    apply pb.injective
    rw [pullbackFiberEquiv_smul f t s es ht hs g Y,
      pb.apply_symm_apply, y.property g]
  · intro g
    rw [← pullbackFiberEquiv_smul f t s es ht hs g Y, y.property g]

/-- The correspondence evaluates a lift at the test's geometric point. -/
theorem testHomFixedFiberEquiv_apply
    {X Z : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : X ⟶ Z) (t : Spec (.of Ω) ⟶ X) (s : Spec (.of Ω) ⟶ Z)
    (es : t ≫ f = s)
    (ht : ∀ Y : Cover X, Finite (Fiber t Y))
    (hs : ∀ Y : Cover Z, Finite (Fiber s Y)) (Y : Cover Z)
    (k : Over.mk f ⟶ Y.obj) :
    (testHomFixedFiberEquiv f t s es ht hs Y k).val.left = t ≫ k.left := by
  change ((pullbackFiberEquiv f t s es Y).symm
    (sectionFixedFiberEquiv t ht ((pullbackFunctor f).obj Y)
      (testSectionEquiv f Y k)).val).left = _
  rw [pullbackFiberEquiv_symm_apply_left, sectionFixedFiberEquiv_apply]
  change (t ≫ pullback.lift k.left (𝟙 X) _) ≫ pullback.fst Y.obj.hom f = _
  simp

/-- A lift from a test to a finite étale cover evaluates to a point of the
fibre over the image of any geometric point of the test. -/
def testFiberPoint {X S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (b : X ⟶ S) (t : Spec (.of Ω) ⟶ X) {Y : Cover S} (k : Over.mk b ⟶ Y.obj) :
    Fiber (t ≫ b) Y :=
  Over.homMk (t ≫ k.left) ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (Over.w k)))

/-- Transport by a pushed path carries the evaluation of a test lift to its
evaluation at the new geometric point. -/
theorem pathPushforward_testFiberPoint {S X : Scheme.{u}} (b : X ⟶ S)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] {t : Spec (.of Ω) ⟶ X} {v : Spec (.of Ω') ⟶ X}
    {ht : ∀ Y : Cover X, Finite (Fiber t Y)} {hv : ∀ Y : Cover X, Finite (Fiber v Y)}
    (htb : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
    (hvb : ∀ Y : Cover S, Finite (Fiber (v ≫ b) Y))
    (p : fiberFunctor t ht ≅ fiberFunctor v hv) {Y : Cover S} (k : Over.mk b ⟶ Y.obj) :
    (pathPushforward b htb hvb p).hom.app Y (testFiberPoint b t k) = testFiberPoint b v k := by
  let I : Cover X := cover (𝟙 X)
  let x : Fiber t I := Over.homMk t (Category.comp_id t)
  have hp : (p.hom.app I x).left = v := by
    have he := Over.w (p.hom.app I x)
    change (p.hom.app I x).left ≫ 𝟙 X = v at he
    exact (Category.comp_id _).symm.trans he
  apply Over.OverMorphism.ext
  have hc : k.left ≫ Y.obj.hom = I.obj.hom ≫ b := (Over.w k).trans (Category.id_comp b).symm
  exact (pathPushforward_apply_left_of_comp b htb hvb p (testFiberPoint b t k) x k.left hc rfl).trans
    (congrArg (fun z : Spec (.of Ω') ⟶ X => z ≫ k.left) hp)

end Langlands.AlgebraicGeometry.FiniteEtale

import Langlands.Ngo.Hitchin.CameralComponentDual
import Langlands.Ngo.Hitchin.MarkedPicardModels
import Langlands.Ngo.Hitchin.PointedPicardExtension
import Langlands.Ngo.Hitchin.CocharacterInterpolationProof
import Langlands.GroupScheme.TorsorModificationProof

/-! # Passing the marked cocharacter formula to the full Picard stack -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry TopologicalSpace Representation
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section
variable {k : Type u} [Field k] (Y : Over (Spec (.of k)))
  {J K : CommGroupScheme Y.left} [Smooth J.X.hom] [Smooth K.X.hom]
  [IsAffineHom J.X.hom] [IsAffineHom K.X.hom] (i : J ⟶ K)

/-- On a modification square, any torsor with the image transition
represents the extension of the class with the original transition. -/
theorem class_map_modification (Q : ModificationSquare Y.left) (g : Q.K ⟶ J.X)
    {P : FppfTorsor J.toGrp} {F : FppfTorsor K.toGrp}
    (hP : IsModification Q.i Q.j g P)
    (hF : IsModification Q.i Q.j (g ≫ (CommGroupScheme.groupHom i).hom.hom) F) :
    picardClass Y K F = picardComponentsMap Y i (picardClass Y J P) := by
  let φ := CommGroupScheme.groupHom i
  obtain ⟨F', ⟨α⟩⟩ := Along.exists_extension twistedTorsorStatement φ P
  obtain ⟨s, t, ht⟩ := hP
  obtain ⟨a, b, hb⟩ := hF
  have he : Q.j ≫ t ≫ α.hom = (g ≫ φ.hom.hom) • (Q.i ≫ s ≫ α.hom) := by
    rw [← Category.assoc, ht, α.equivariant, Category.assoc]
  have : IsOpenImmersion (𝟙 K.toGrp : K.toGrp ⟶ K.toGrp).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 K.X.left))
  obtain ⟨f, _⟩ := ((torsorModificationStatement _ K.toGrp K.toGrp (𝟙 _) Q.U Q.D Q.K
    Q.i Q.j Q.overlap Q.excision (g ≫ φ.hom.hom)).2.1 F F' a b
      (s ≫ α.hom) (t ≫ α.hom) hb he).exists
  exact (picardClass_hom Y K f).trans (picardComponentsMap_class Y i α).symm

end

variable {B : Scheme.{u}} (X : Over B) {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J K : CommGroupScheme C.left}
  {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)
  {k : Type u} [Field k] {s : Spec (CommRingCat.of k) ⟶ B}
  (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
  (t : Spec (CommRingCat.of k) ⟶ T.left) (r : Spec (CommRingCat.of k) ⟶ P.left)

local notation "Y" => Over.mk (projection X (Over.mk s))
local notation "Jₐ" => centralizer X J a
local notation "Kₐ" => centralizer X K a

/-- The class of every modification with the given character values on
a framed square at a single mark. -/
def ComputesMarkedClasses (q : N → picardComponents Y Jₐ) : Prop :=
  ∀ (D : FramedModification X rs π P a x t r) (ν : N) (g : D.Q.K ⟶ (Jₐ).X)
    (F : Picard X J a), HasCocharacterValues X a x t r R H D ν g →
    IsModification D.Q.i D.Q.j g F → picardClass Y Jₐ F = q ν

variable {X R H a x t r} {L : RegularTorusChart rs π P K M} {i : J ⟶ K}

/-- Compatible charts determine the same transition after extension of
structure group. -/
theorem CompatibleTorusCharts.transition (h : CompatibleTorusCharts i H L)
    {D : FramedModification X rs π P a x t r} {ν : N}
    {g : D.Q.K ⟶ (Jₐ).X} {g' : D.Q.K ⟶ (Kₐ).X}
    (hg : HasCocharacterValues X a x t r R H D ν g)
    (hg' : HasCocharacterValues X a x t r R L D ν g') :
    g' = g ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange a.left).map i)).hom.hom := by
  let e := D.E.restrict ((Over.map a.left).map D.Q.j)
  have he : baseChangePointsEquiv a.left K.toGrp D.Q.K
        (g ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange a.left).map i)).hom.hom) =
      baseChangePointsEquiv a.left J.toGrp D.Q.K g ≫ (CommGroupScheme.groupHom i).hom.hom :=
    Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj a.left) g
      (CommGroupScheme.groupHom i).hom.hom
  apply (L.chart X a D.Q.K e).injective
  refine Eq.trans ?_ ((congrArg (L.ev e) he).trans (h e _)).symm
  exact MonoidHom.ext fun m => (hg' m.toAdd).trans (hg m.toAdd).symm

variable [Smooth J.X.hom] [Smooth K.X.hom]

theorem ComputesMarkedClasses.extend
    [IsAffineHom (centralizer X J a).X.hom] [IsAffineHom (centralizer X K a).X.hom]
    {q : N → picardComponents Y Jₐ}
    (hq : ComputesMarkedClasses X R H a x t r q) (h : CompatibleTorusCharts i H L) :
    letI := centralizer_smooth X J a
    letI := centralizer_smooth X K a
    ComputesMarkedClasses X R L a x t r
      (fun n => picardComponentsMap Y ((CommGroupScheme.baseChange a.left).map i) (q n)) := by
  have := centralizer_smooth X J a
  have := centralizer_smooth X K a
  intro D ν g F hg hF
  obtain ⟨g₀, h₀⟩ := D.exists_transitions R H
  obtain rfl := h.transition (h₀ ν) hg
  have : IsOpenImmersion (𝟙 (Jₐ).toGrp : (Jₐ).toGrp ⟶ (Jₐ).toGrp).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 (Jₐ).X.left))
  obtain ⟨F₀, hF₀⟩ := (torsorModificationStatement _ (Jₐ).toGrp (Jₐ).toGrp (𝟙 _)
    D.Q.U D.Q.D D.Q.K D.Q.i D.Q.j D.Q.overlap D.Q.excision (g₀ ν)).1
  rw [class_map_modification Y ((CommGroupScheme.baseChange a.left).map i) D.Q
    (g₀ ν) hF₀ hF, hq D ν _ F₀ (h₀ ν) hF₀]

/-- The two marked formulas for one curve. A computation for the smaller
group in coinvariant coordinates suffices once the dual image and
surjectivity for the composite are known. -/
theorem markedPicardFormulas
    [IsAffineHom (centralizer X J a).X.hom] [IsAffineHom (centralizer X K a).X.hom]
    (h : CompatibleTorusCharts i H L) {Γ : Type*} [Group Γ] (ρ : Representation ℤ Γ N)
    {F : Type z} [Field F] (U : Set (Multiplicative N →* Fˣ)) :
    letI := centralizer_smooth X J a
    letI := centralizer_smooth X K a
    ∀ E : picardComponents Y Jₐ ≃+ ρ.Coinvariants,
    ComputesMarkedClasses X R H a x t r (cocharacterProjection E) →
    let q := (picardComponentsMap Y ((CommGroupScheme.baseChange a.left).map i)).comp
      (cocharacterProjection E)
    (Function.Surjective q ∧
      {κ : Multiplicative N →* Fˣ | ∃ ψ : Multiplicative (picardComponents Y Kₐ) →* Fˣ,
        ψ.comp q.toMultiplicative = κ} = U) →
    SinglePicardFormula X R L a x t r U ∧
    SinglePicardFormula X R H a x t r
      (Local.fixedDualPoints ρ F : Set (Multiplicative N →* Fˣ)) := by
  let := centralizer_smooth X J a
  let := centralizer_smooth X K a
  intro E hE q hq
  constructor
  · intro _
    exact ⟨q, hq.1, hq.2, hE.extend h⟩
  · intro _
    exact ⟨cocharacterProjection E, cocharacterProjection_surjective E,
      Set.ext (cocharacterProjection_dual E), hE⟩

end Langlands.Ngo.Hitchin

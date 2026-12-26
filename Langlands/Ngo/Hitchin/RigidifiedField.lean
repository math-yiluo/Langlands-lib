import Langlands.Ngo.Hitchin.TorusEvaluationTest
import Langlands.Ngo.Hitchin.MarkedCoverBaseChange
import Langlands.Ngo.Hitchin.CameralMarkedEvaluation
import Langlands.Ngo.Hitchin.RegularTorusChartProof
import Langlands.Ngo.Hitchin.CameralReducedProof

/-! # Rigidity on all tests of a field-valued Hitchin parameter -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {B : Scheme.{u}} {X : Over B} {Ω : Type u} [Field Ω] {t : Spec (.of Ω) ⟶ B}
  {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
  {M : Type u} [AddCommGroup M] {a : Parameter X C (Over.mk t)}
  (e : TorusEvaluation X π P J M a) {H : RegularTorusChart rs π P J M} (he : e.Extends H)
  (x : Over.mk t ⟶ X) (hx : regularAt X rs a x = ⊤)
  [Smooth X.hom] [IsProper X.hom] [IsIntegral (family X (Over.mk t)).left]
  [IsFinite π.left] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
  [IsFinite P.hom] [Etale P.hom] [Surjective P.hom] [IsSeparated J.X.hom]

local notation "A" => Over.mk t

include he hx in
/-- On the fibre over a field, the value at a regular mark determines a
centralizer section on the curve over every test scheme. -/
theorem TorusEvaluation.field_injective (R : Over (Spec (.of Ω))) :
    Function.Injective (markedEvaluation X J a x R) := by
  let p : (family X A).left ⟶ Spec (.of Ω) := projection X A
  have : IsProper p := inferInstanceAs (IsProper (pullback.fst t X.hom))
  have : IsLocallyNoetherian (family X A).left := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of Ω)))
  have : Nonempty (A).left := ⟨s⟩
  have hs : s ∈ genericallyRegular X rs a := regularAt_le_genericallyRegular X rs a x
    (show s ∈ regularAt X rs a x by rw [hx]; trivial)
  obtain ⟨hd, _, hred⟩ := CameralReducedProof.cameralReduced X π rs a s hs
  have : IsDominant (regularOpen X rs a).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact hd
  have : IsSchemeTheoreticallyDominant (regularOpen X rs a).ι := .of_isDominant _
  let f := (testCurveMap X a R).left
  have hf : IsPullback f (projection X ((Over.map (A).hom).obj R)) p R.hom :=
    family_isPullback X (testProjection A R)
  have hflat : Flat R.hom := inferInstance
  have : Flat f := MorphismProperty.of_isPullback hf.flip hflat
  let U := regularOpen X rs (testParameter X a R)
  have hu : IsPullback (f ∣_ regularOpen X rs a) U.ι (regularOpen X rs a).ι f :=
    isPullback_morphismRestrict f (regularOpen X rs a)
  have : QuasiCompact U.ι := MorphismProperty.of_isPullback hu inferInstance
  have : IsSchemeTheoreticallyDominant U.ι := .of_isPullback hu
  let W := splitCameralCover X P π a
  have : Surjective W.hom := MarkedSplitCameralProof.split_surjective X a π
  let l : W ⟶ Over.mk (𝟙 W.left ≫ W.hom) := Over.homMk (𝟙 W.left) (by simp)
  let F := RegularTorusFrame.ofLift (π := π) (P := P) (a := a) (𝟙 W.left)
    (range_subset_regularOpen_top W) l
  let V := (Over.pullback f).obj W
  let Z := markedTest X (testProjection A R ≫ x)
  obtain ⟨hclosed, hz, _⟩ := regularTorusChart.{u,u} B X A T C rs π P J a x R
  have hz' : IsPullback R.hom Z.hom (mark X x) f := by
    change IsPullback R.hom (𝟙 _ ≫ mark X (testProjection A R ≫ x)) _ _
    rw [Category.id_comp]
    exact hz
  have hV : IsPullback (pullback.fst W.hom f) V.hom W.hom f := .of_hasPullback _ _
  have : Flat V.hom := MorphismProperty.of_isPullback hV inferInstance
  have : Surjective V.hom := MorphismProperty.of_isPullback hV inferInstance
  have hZ : Function.Injective (pullback.fst V.hom Z.hom).appTop :=
    (MarkedCover.testEmbedding p W.hom (mark X x) hf hV hz').injective
  exact (e.onTestParameter R).restriction_injective (V := V) (e.onTestParameter_extends R he)
    (F.restrict (testPieceMap X a W R)) Z hZ

include he hx in
/-- A frame at the mark leaves at most one arrow between two torsors. -/
theorem TorusEvaluation.field_thin [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
    (R : Over (Spec (.of Ω))) (D E : rigidifiedFiber X J a x R) : Subsingleton (D ⟶ E) :=
  (rigidified_thin_iff X J a x R).mpr (e.field_injective he x hx R) D E

/-- Supply the rigidity part of the representation using a cameral evaluation
at the field parameter. The smooth representation of classes and compatibility
with contracted products remain inputs. -/
def RigidifiedRepresentation.ofFieldEvaluation
    (G : CommGroupScheme (Spec (.of Ω))) (hG : Smooth G.X.hom)
    (i : rigidifiedClasses X J a x ≅ (schemeYoneda (Spec (.of Ω))).obj G.X)
    (hm : ∀ (R : Over (Spec (.of Ω))) (D E : rigidifiedFiber X J a x R),
      ∃ L : FppfTorsor.ContractedProduct D.torsor E.torsor,
        rigidifiedValue X J a x (P := G) i (D.product E L) =
          rigidifiedValue X J a x (P := G) i D * rigidifiedValue X J a x (P := G) i E) :
    RigidifiedRepresentation X J a x :=
  .ofEvaluation X J a x (e.field_injective he x hx) G hG i hm

end Langlands.Ngo.Hitchin

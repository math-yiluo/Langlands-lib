import Langlands.Ngo.Nonstandard.TransverseLisseOpen
import Langlands.Ngo.Nonstandard.SimpleTrace

/-! # Simple-fibre and marked models on the comparison base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting Geometry.Perverse Support Hitchin Hitchin.JetFlat
universe u

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft
  CameralChartData.finiteI CameralChartData.characters CameralChartData.cocharacters
  CameralChartData.group FlatNeighborhood.lft FlatNeighborhood.qc FlatNeighborhood.flat

variable {k : Type u} [Field k] {B : Over (sp k)} [SmoothOfRelativeDimension 1 B.hom]
  (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ) (D : LineBundle B.left)
  (Z : Over (sp k))

section
variable {E : Type u} [Field E] [Algebra k E]

/-- The canonical section on extending to the field of a parameter. -/
def parameterSection (x : Z.hom.fieldPoints E) : (parameterBase Z E).hom.fieldPoints E := by
  have eq : x.val ≫ Z.hom = 𝟙 _ ≫ Spec.algebraMap k E := x.property.trans (Category.id_comp _).symm
  refine ⟨pullback.lift x.val (𝟙 _) eq, ?_⟩
  change pullback.lift x.val (𝟙 _) eq ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap E E))
  rw [pullback.lift_snd, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

theorem parameterSection_fst (x : Z.hom.fieldPoints E) :
    (parameterSection Z x).val ≫ pullback.fst Z.hom (Spec.algebraMap k E) = x.val :=
  pullback.lift_fst _ _ _

variable [Finite E]

def parameterPoint (x : Z.hom.fieldPoints E) : (parameterBase Z E).left.finitePoints :=
  ⟨_, (parameterBase Z E).hom.base_mem_finitePoints_of_fieldPoints E (parameterSection Z x)
    (IsLocalRing.closedPoint _)⟩

end

variable [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  {A : Type u} [CommRing A] {s : sp A ⟶ sp k}
  (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base B (J.E.twistedBase D))
  (e' : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base B (J'.E.twistedBase D))
  (π : Z ⟶ Over.mk s)

section
variable (E : Type u) [Field E] [Algebra k E]
local instance : LocallyOfFiniteType (parameterBase Z E).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd Z.hom (Spec.algebraMap k E)))
local instance : QuasiCompact (parameterBase Z E).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd Z.hom (Spec.algebraMap k E)))
local instance : IsSeparated (parameterBase Z E).hom :=
  inferInstanceAs (IsSeparated (pullback.snd Z.hom (Spec.algebraMap k E)))

/-- The two complexes on the extended comparison space have torsor models
at simple parameters and bounded marked models around every point. -/
def CameralChartData.HasFiberModels [Fintype E] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar E ≠ ℓ)]
    (C F : Db ℓ (parameterBase Z E).left) : Prop :=
  let f := pullback.fst Z.hom (Spec.algebraMap k E) ≫ π.left
  J.HasSimpleTorsors J' e e' (Z := parameterBase Z E) f f C F ∧
  ∃ (K : Type u) (_ : Field K) (_ : IsFiniteOrGeometric K) (_ : ringChar K ≠ ℓ),
    ∀ x : (parameterBase Z E).left, ∃ (N : FlatNeighborhood ℓ K x) (m : J.Marked D) (m' : J'.Marked D)
      (a : N.Y ⟶ m.Q.toScheme) (b : N.Y ⟶ m'.Q.toScheme),
      m.defect (a N.y) ≤ r ∧ m'.defect (b N.y) ≤ r' ∧
      m.Realizes.{u,u,u,u,u,u} a
        (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading (parameterBase Z E).hom C i)) ∧
      m'.Realizes.{u,u,u,u,u,u} b
        (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading (parameterBase Z E).hom F i))

variable {G H : CommGroupScheme (sp k)} [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {X Y : Over (sp k)} {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}

namespace TracePair
attribute [local instance] field algebra finite left_qc right_qc left_lft right_lft
  left_compact right_compact left_sep right_sep isFinite onto prime different

variable (T : TracePair k G H a b)
local instance : Fintype T.E := Fintype.ofFinite _
local instance : Fact (ringChar T.E).Prime := ⟨CharP.char_is_prime T.E _⟩
local instance : Fact (ringChar (AlgebraicClosure T.E)).Prime := by
  rw [← Algebra.ringChar_eq T.E (AlgebraicClosure T.E)]
  infer_instance
local instance : Fact (ringChar (AlgebraicClosure T.E) ≠ T.ℓ) := by
  rw [← Algebra.ringChar_eq T.E (AlgebraicClosure T.E)]
  infer_instance

/-- At the specified rational parameter the two stable stalks come from
these products. The torsor tests are imposed separately on simple fibres. -/
def HasFiberModels (x : Z.hom.fieldPoints T.E) : Prop :=
  ∃ C F : Db T.ℓ (parameterBase Z T.E).left,
    J.HasFiberModels J' r r' D Z e e' π T.E C F ∧
    IsStableFiber T.ℓ (parameterBase Z T.E) (parameterPoint Z x) C T.L.seq.P T.L.action ∧
    IsStableFiber T.ℓ (parameterBase Z T.E) (parameterPoint Z x) F T.R.seq.P T.R.action

/-- The bound is chosen before the extension field or the trace pair. -/
theorem parameterFiberThreshold [Finite k] [IsProper B.hom] [GeometricallyConnected B.hom] :
    ∃ d : ℤ, ∀ D : LineBundle B.left, d ≤ Curve.degree B D →
      ∀ (Z : Over (sp k)) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
        [GeometricallyIntegral Z.hom] {A : Type u} [CommRing A] [IsLocallyNoetherian (sp A)]
        {s : sp A ⟶ sp k} (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base B (J.E.twistedBase D))
        (e' : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base B (J'.E.twistedBase D))
        (π : Z ⟶ Over.mk s) [Flat π.left] (T : TracePair k G H a b) (x : Z.hom.fieldPoints T.E),
        T.HasFiberModels J J' r r' D Z e e' π x → T.IsParameterFiber J J' r r' D Z x.val := by
  obtain ⟨d, hd⟩ := CameralChartData.simplePointwiseThreshold.{u,u,u,u,u,u,u,u,u,u,u} J J'
  refine ⟨d, ?_⟩
  intro D high Z _ _ _ _ A _ _ s e e' π _ T x models
  obtain ⟨C, F, ⟨tor, K, _, hk, diff, marks⟩, left, right⟩ := models
  refine ⟨parameterSection Z x, C, F, parameterSection_fst Z x, ?_, left, right⟩
  have : Flat (Spec.algebraMap k T.E) :=
    Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField k) _)
  have : IsIntegral (parameterBase Z T.E).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd Z.hom (Spec.algebraMap k T.E))
  let f := pullback.fst Z.hom (Spec.algebraMap k T.E) ≫ π.left
  exact hd D high e e' (parameterBase Z T.E) f f C F r r' K hk diff tor marks

end TracePair
end
end Langlands.Ngo.Nonstandard

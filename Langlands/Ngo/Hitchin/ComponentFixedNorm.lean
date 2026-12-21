import Langlands.Ngo.Hitchin.FixedNormComparison
import Langlands.Ngo.Hitchin.MarkedComparison

/-! # The norm on the marked cameral component -/

noncomputable section
universe u w d e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.SplitComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)

local notation "ρ" => MonoidHom.comp (cameralRepresentation δ) (Subgroup.subtype (Prod.snd L))
local notation "Y" => Over.mk (Hitchin.projection X (Over.mk s))

/-- The stabilizer acts on the restricted torus by inverse deck pullback
combined with the cameral action on cocharacters. -/
def fixedAction : L.2 →* CategoryTheory.End K := E.inducedAction A.deck U b ρ

theorem fixedAction_relations :
    Q.actionRelations (A.fixedAction δ E U b) = A.relations E U b Q ρ := rfl

variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
  {B' : CommGroupScheme (family X (Over.mk s)).left}
  (j : centralizer X J₀ a ⟶ B') (q : K ⟶ B') (inc : B' ⟶ K)
  [Mono (CommGroupScheme.groupHom inc).hom.hom]
  (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
  (hT : T₀.RespectsDeck δ F α hπ)
  (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ inc))
  (hn : q ≫ inc = Q.fixedNorm (A.fixedAction δ E U b) ≫ Q.fixedInclusion (A.fixedAction δ E U b))

include hα hF hT hc hn in
/-- A factorization of the fixed norm through the common model has the
required comparison on every framed lift over the regular locus. -/
theorem fixedNorm_comparison [Smooth X.hom] :
    E.IsNormComparison A.toSplit A.deck U b R ρ T₀ j q := by
  have : Etale ((A.toSplit ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a) := A.etale rs
  have ht : DeckTransitive A.deck (regularOpen X rs a) :=
    fun Ω _ _ y z he hu => (A.torsor hα hF Ω y z he hu).exists
  intro V₀ S l hl y
  exact E.comparison_of_chartMap A.toSplit δ F α hπ L.2.subtype A.deck A.deck_comm U b T₀ hT ht
    j q inc hc (hn.trans (Q.fixedNorm_inclusion _)) S l hl y

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [IsAffineHom V.X.hom] [Smooth V.X.hom] [IsAffineHom B'.X.hom] [Smooth B'.X.hom]
  [IsAffineHom (centralizer X J₀ a).X.hom] [Smooth (centralizer X J₀ a).X.hom]

include hα hF hT hc hn in
/-- Exactness of the norm presentation on components identifies the marked
modifications with the coinvariant projection. -/
theorem computes_of_fixedNorm (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    (he : (picardComponentsMap Y q).ker =
      (picardComponentsMap Y (Q.actionRelations (A.fixedAction δ E U b))).range)
    (hs : Function.Surjective (picardComponentsMap Y q))
    (hj : Function.Bijective (picardComponentsMap Y j)) :
    ComputesMarkedClasses X R T₀ a x t r
      (cocharacterProjection ((AddEquiv.ofBijective (picardComponentsMap Y j) hj).trans
        ((A.degreeRelations E U b Q ρ ht).equiv he hs))) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  exact A.computes_of_comparison E U b Q ρ R T₀ j q hα hF
    (A.fixedNorm_comparison δ E U b Q T₀ j q inc hα hF hT hc hn) ht x he hs hj

include hα hF hT hc hn in
/-- Lifted charts for the norm and for the map onto the neutral part of
its kernel give a marked coinvariant identification. -/
theorem exists_of_fixedNorm (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    {H' L' : CommGroupScheme (family X (Over.mk s)).left}
    [IsAffineHom H'.X.hom] [Smooth H'.X.hom] [IsAffineHom L'.X.hom] [Smooth L'.X.hom]
    {f : H' ⟶ K} [Mono (CommGroupScheme.groupHom f).hom.hom] {i : L' ⟶ H'} {p : V ⟶ L'}
    (Aq : ReductionAtlas Y q) (Ap : ReductionAtlas Y p)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (CommGroupScheme.groupHom f))
      (CommGroupScheme.groupHom q)) (hi : NeutralInclusion i)
    (hp : Q.actionRelations (A.fixedAction δ E U b) = p ≫ i ≫ f)
    (hj : Function.Bijective (picardComponentsMap Y j)) :
    ∃ e : picardComponents Y (centralizer X J₀ a) ≃+ Representation.Coinvariants ρ,
      ComputesMarkedClasses X R T₀ a x t r (cocharacterProjection e) := by
  let Y₀ : Over (Spec (.of k)) := Y
  have : SmoothOfRelativeDimension 1 Y₀.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : GeometricallyConnected Y₀.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have : IsProper Y₀.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have : Smooth Y₀.hom := SmoothOfRelativeDimension.smooth 1 Y₀.hom
  have : ConnectedSpace Y₀.left := GeometricallyConnected.connectedSpace_of_subsingleton Y₀.hom
  have : IrreducibleSpace Y₀.left := irreducibleSpace_of_smooth_connected Y₀.hom
  have : AlgebraicGeometry.IsNoetherian Y₀.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y₀.hom
      __ := QuasiCompact.compactSpace_of_compactSpace Y₀.hom }
  have he := DegreeRelations.exact_of_neutral Aq Ap hq hi hp
  exact ⟨_, A.computes_of_fixedNorm δ E U b Q T₀ j q inc hα hF hT hc hn ht x he Aq.surjective hj⟩

end Langlands.Ngo.Hitchin.SplitComponent

import Langlands.Ngo.Hitchin.ComponentFixedNorm
import Langlands.Ngo.Hitchin.NeutralNorm

/-! # Marked classes via the two neutral norm presentations -/

noncomputable section
universe u w d e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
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


open Langlands.GroupScheme.RelativeIdentityComponent

omit [Fintype L.2] in
include A in
theorem regular_nonempty {rs : C.left.Opens} (ht : Set.range (t ≫ π.left) ⊆ rs) :
    (regularOpen X rs a : Set (family X (Over.mk s)).left).Nonempty := by
  let f := A.z ≫ A.ν ≫ splitCameralFst X P π a ≫ (cameralCover X π a).hom
  have e : f ≫ a.left = t ≫ π.left := by
    rw [← A.marked.2.1]
    simp only [f, Category.assoc, (cameral_isPullback X π a).w]
  let x := IsLocalRing.closedPoint k
  exact ⟨f x, ht ⟨x, congrArg (fun g => g x) e.symm⟩⟩

variable [IsAffineHom J.X.hom] [Smooth J.X.hom]

/-- Apply the smooth presentations to the marked component. It suffices to
check invertibility in the field of the geometric parameter. -/
def neutralNorm [GeometricallyConnected J.X.hom] (hn : IsUnit (Fintype.card L.2 : k)) :
    Q.NeutralNorm (A.fixedAction δ E U b) := by
  have := U.affine
  have := U.smooth
  have := U.connected
  refine Q.neutralNorm (A.fixedAction δ E U b) ?_
  let f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Hitchin.projection X (Over.mk s)).appTop
  let g : k →+* Γ((family X (Over.mk s)).left, ⊤) := f.hom
  simpa only [map_natCast] using hn.map g

variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
  (Z : Q.NeutralNorm (A.fixedAction δ E U b))
  (j : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b))
  [GeometricallyConnected (centralizer X J₀ a).X.hom]
  (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
  (hT : T₀.RespectsDeck δ F α hπ)
  (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ Q.fixedInclusion (A.fixedAction δ E U b)))

omit [IsAffineHom J.X.hom] [Smooth J.X.hom] [Etale (π.left ∣_ rs)] [Etale P.hom]
    [AlgebraicGeometry.IsNoetherian (splitCameralCover X P π a).left] in
include hc in
theorem chartMap_neutral : E.IsChartMap (R := R) A.toSplit U b T₀ (Z.fixed.factor j ≫ Z.inc) := by
  rw [PowerCoordinates.NeutralNorm.inc, ← Category.assoc, Z.fixed.factor_inclusion]
  exact hc

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
  [IsAffineHom (centralizer X J₀ a).X.hom] [Smooth (centralizer X J₀ a).X.hom]

include hα hF hT hc in
/-- The neutral norm presentation computes the marked classes once the two
regular connectedness conditions, the lifted charts and the comparison
on components for the neutral centralizer are given. -/
theorem exists_of_neutralNorm (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    (hf : ∀ y ∈ regularOpen X rs a, ConnectedSpace (residueFiber (Q.fixedGroup (A.fixedAction δ E U b)).toGrp y).X.left)
    (hk : ∀ y ∈ regularOpen X rs a, ConnectedSpace (residueFiber (Q.normKernel (A.fixedAction δ E U b)).toGrp y).X.left)
    (Aq : ReductionAtlas Y Z.norm) (Ap : ReductionAtlas Y Z.diff)
    (hj : ∀ [IsAffineHom Z.fixed.group.X.hom],
      Function.Bijective (picardComponentsMap Y (Z.fixed.factor j))) :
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
  have hdim : topologicalKrullDim Y₀.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Y₀.hom 1
  have hne := regular_nonempty δ A ht
  have hF₀ := Z.neutral_fixed hdim hne hf
  have hK₀ := Z.neutral_kernel hdim hne hk
  have := U.affine
  have := U.smooth
  have := Q.affine
  have := Q.smooth
  have := Q.normKernel_affine (A.fixedAction δ E U b)
  have := Z.kernel_smooth
  have : IrreducibleSpace (family X (Over.mk s)).left := inferInstanceAs (IrreducibleSpace Y₀.left)
  have : NoetherianSpace (family X (Over.mk s)).left := inferInstanceAs (NoetherianSpace Y₀.left)
  have := hF₀.affine
  have := hK₀.affine
  have : Mono (CommGroupScheme.groupHom (CommGroupScheme.kernelι (Q.fixedNorm (A.fixedAction δ E U b)))).hom.hom :=
    inferInstanceAs (Mono (kernelι (CommGroupScheme.groupHom (Q.fixedNorm (A.fixedAction δ E U b)))).hom.hom)
  exact A.exists_of_fixedNorm δ E U b Q T₀ (Z.fixed.factor j) Z.norm Z.inc hα hF hT
    (A.chartMap_neutral δ E U b Q T₀ Z j hc) Z.norm_inc ht x Aq Ap Z.norm_quotient hK₀
    Z.relations hj

end Langlands.Ngo.Hitchin.SplitComponent

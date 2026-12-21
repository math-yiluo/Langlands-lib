import Langlands.Stabilization.Geometric.Frame
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Localizations and the local product structure of a global K-group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]

/-- An embedding of the chosen algebraic closures over the ground field,
and restriction of Galois automorphisms along that embedding. -/
structure ClosureMap (F K : Type u) [Field F] [Field K] [Algebra F K] where
  embed : (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ barSpec F
  res : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup F
  commutes : ∀ σ, (Over.map (algebraBaseMap F K)).map (galArrow σ) ≫ embed =
    embed ≫ galArrow (res σ)

/-- A test point over the larger closure viewed over the original closure. -/
def ClosureMap.test (b : ClosureMap F K) {T : Over (Spec (CommRingCat.of K))}
    (a : T ⟶ barSpec K) : (Over.map (algebraBaseMap F K)).obj T ⟶ barSpec F :=
  (Over.map (algebraBaseMap F K)).map a ≫ b.embed

/-- The local group and its simply connected cover identify with the corresponding
base changes over `K`. -/
structure ComponentLocalization (C : Component F) (D : Component K) where
  iso : (GroupScheme.baseChange (algebraBaseMap F K)).obj C.G ≅ D.G
  isoSC : (GroupScheme.baseChange (algebraBaseMap F K)).obj C.sc ≅ D.sc
  lift : isoSC.hom ≫ D.π ≫ D.d =
    (GroupScheme.baseChange (algebraBaseMap F K)).map (C.π ≫ C.d) ≫ iso.hom

variable {C : Component F} {D : Component K}

/-- Forget the changed base of a local test point through the specified isomorphism. -/
def ComponentLocalization.forget (l : ComponentLocalization C D)
    {T : Over (Spec (CommRingCat.of K))} (x : T ⟶ D.G.X) :
    (Over.map (algebraBaseMap F K)).obj T ⟶ C.G.X :=
  baseChangePointsEquiv (algebraBaseMap F K) C.G T (x ≫ l.iso.inv.hom.hom)

/-- The same comparison for the simply connected cover. -/
def ComponentLocalization.forgetSC (l : ComponentLocalization C D)
    {T : Over (Spec (CommRingCat.of K))} (x : T ⟶ D.sc.X) :
    (Over.map (algebraBaseMap F K)).obj T ⟶ C.sc.X :=
  baseChangePointsEquiv (algebraBaseMap F K) C.sc T (x ≫ l.isoSC.inv.hom.hom)

/-- A map over `K` from a global multiple group to a local one.
Several components may have the same image. -/
structure Localization (G : MultipleGroup F) (H : MultipleGroup K) where
  closure : ClosureMap F K
  index : G.Index → H.Index
  component : ∀ i, ComponentLocalization (G.component i) (H.component (index i))
  compatible : ∃ f ∈ G.frames, ∃ h ∈ H.frames,
    (∀ i j {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ barSpec K)
      (x : T ⟶ (H.component (index j)).G.X),
      (component i).forget ((h.ψ (index i) (index j)).toFun a x) =
        (f.ψ i j).toFun (closure.test a) ((component j).forget x)) ∧
    ∀ i j σ, (component i).forgetSC (h.u (index i) (index j) σ) =
      closure.embed ≫ f.u i j (closure.res σ)

/-- The map from the original group of rational points to the local one. -/
def ComponentLocalization.onPoints (l : ComponentLocalization C D) :
    C.points →* D.points :=
  (rationalPoints.map l.iso.hom).comp (GaloisPointComparison.rationalExtend F K C.G)

/-- The topology from evaluation of regular functions on a component. -/
@[instance_reducible]
def Component.pointTopology [TopologicalSpace F] (C : Component F) :
    TopologicalSpace C.points :=
  letI := C.reductive.isAffineHom
  letI := isAffine_of_isAffineHom C.G.X.hom
  Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F C.G.X

section Places

variable (F : Type u) [Field F] [NumberField F]

/-- The completion, keeping the native field structures in both cases. -/
def AtPlace : Place F → Type u
  | .inl w => w.Completion
  | .inr v => FiniteCompletion F v

namespace AtPlace

instance field : (v : Place F) → Field (AtPlace F v)
  | .inl w => inferInstanceAs (Field w.Completion)
  | .inr v => inferInstanceAs (Field (FiniteCompletion F v))

instance algebra : (v : Place F) → Algebra F (AtPlace F v)
  | .inl w => inferInstanceAs (Algebra F w.Completion)
  | .inr v => inferInstanceAs (Algebra F (FiniteCompletion F v))

instance charZero (v : Place F) : CharZero (AtPlace F v) :=
  charZero_of_injective_algebraMap (algebraMap F (AtPlace F v)).injective

instance topology : (v : Place F) → TopologicalSpace (AtPlace F v)
  | .inl w => inferInstanceAs (TopologicalSpace w.Completion)
  | .inr v => inferInstanceAs (TopologicalSpace (FiniteCompletion F v))

/-- Comparison with the bundled coefficient algebra at the same place. -/
def equiv : (v : Place F) → AtPlace F v ≃ₐ[F] placeCompletion F v
  | .inl _ => AlgEquiv.refl
  | .inr _ => AlgEquiv.refl

/-- The actual coordinate of the adele ring. -/
def projection : (v : Place F) → Adeles F →ₐ[F] AtPlace F v
  | .inl w => adeleProjection F (.inl w)
  | .inr v => adeleProjection F (.inr v)

abbrev base (v : Place F) : Spec (CommRingCat.of (AtPlace F v)) ⟶
    Spec (CommRingCat.of (Adeles F)) :=
  Spec.map (CommRingCat.ofHom (projection F v).toRingHom)

/-- The canonical comparison of direct base change with base change through the adeles. -/
def throughAdeles (v : Place F) (H : GroupScheme (Spec (CommRingCat.of F))) :
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj H ≅
    (GroupScheme.baseChange (base F v)).obj
      ((GroupScheme.baseChange (algebraBaseMap F (Adeles F))).obj H) :=
  let h : algebraBaseMap F (AtPlace F v) =
      base F v ≫ algebraBaseMap F (Adeles F) := by
    unfold base algebraBaseMap
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (projection F v).comp_algebraMap.symm
  eqToIso (congrArg (fun b => (GroupScheme.baseChange b).obj H) h) ≪≫
    baseChangeCompIso _ _ H

end AtPlace

end Places

section Global

variable {F : Type u} [Field F] [NumberField F]

/-- The coordinate map on actual adelic points, followed by the local identification. -/
def ComponentLocalization.atPlace {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    AdelicGroupPoints F C.G →* D.points :=
  (rationalPoints.map l.iso.hom).comp
    ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).symm.toMonoidHom.comp
      (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.projection F v))))

/-- Product of local component indices over the indicated finite set. -/
abbrev LocalIndices (H : ∀ v : Place F, LocalKGroup (AtPlace F v))
    (V : Finset (Place F)) := ∀ v : V, (H v.val).Index

/-- A model over the adele ring with the specified local fibres on one tuple of indices. -/
structure RestrictedComponent (D : ∀ v : Place F, Component (AtPlace F v)) where
  model : GroupScheme (Spec (CommRingCat.of (Adeles F)))
  fiber : ∀ v, (GroupScheme.baseChange (AtPlace.base F v)).obj model ≅ (D v).G

/-- Compatibility of the adelic scheme isomorphism with each localization
and with the restricted product of groups of points. -/
structure ProductIdentification (C : Component F)
    {D : ∀ v : Place F, Component (AtPlace F v)}
    (l : ∀ v, ComponentLocalization C (D v)) (R : RestrictedComponent D)
    (U : ∀ v : FinitePlace F, Subgroup (D (.inr v)).points) where
  iso : (GroupScheme.baseChange (algebraBaseMap F (Adeles F))).obj C.G ≅ R.model
  specializes : ∀ v, (l v).iso = AtPlace.throughAdeles F v C.G ≪≫
    (GroupScheme.baseChange (AtPlace.base F v)).mapIso iso ≪≫ R.fiber v
  injective : Function.Injective (fun y v => (l v).atPlace y)
  restricted : ∀ x : ∀ v, (D v).points,
    (∃ y : AdelicGroupPoints F C.G, ∀ v, (l v).atPlace y = x v) ↔
      ∀ᶠ v : FinitePlace F in Filter.cofinite, x (.inr v) ∈ U v

/-- A global K-group with local product structure. -/
structure GlobalKGroup (F : Type u) [Field F] [NumberField F] extends KFamily F where
  localGroup : ∀ v : Place F, LocalKGroup (AtPlace F v)
  localization : ∀ v, Localization toMultipleGroup (localGroup v).toMultipleGroup
  components : Function.Bijective (fun i v => (localization v).index i)
  onto : ∀ V : Finset (Place F), Function.Surjective
    (fun i => (fun v : V => (localization v.val).index i) : Index → LocalIndices localGroup V)
  oneToOne : ∀ V : Finset (Place F), (∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    Function.Injective
      (fun i => (fun v : V => (localization v.val).index i) : Index → LocalIndices localGroup V)
  integral : ∀ (v : FinitePlace F) (j : (localGroup (.inr v)).Index),
    Subgroup ((localGroup (.inr v)).component j).points
  compactOpen : ∀ (v : FinitePlace F) (j : (localGroup (.inr v)).Index),
    letI := ((localGroup (.inr v)).component j).pointTopology
    IsCompact (integral v j : Set ((localGroup (.inr v)).component j).points) ∧
      IsOpen (integral v j : Set ((localGroup (.inr v)).component j).points)
  product : ∀ j : ∀ v, (localGroup v).Index,
    RestrictedComponent (fun v => (localGroup v).component (j v))
  identification : ∀ i, ProductIdentification (component i)
    (fun v => (localization v).component i) (product (fun v => (localization v).index i))
    (fun v => integral v ((localization (.inr v)).index i))

namespace GlobalKGroup

variable (G : GlobalKGroup F)

/-- Tuples of components at the places in `V`. -/
abbrev Indices (V : Finset (Place F)) := LocalIndices G.localGroup V

/-- The tuple attached to a global component. -/
def indices (V : Finset (Place F)) (i : G.Index) : G.Indices V :=
  fun v => (G.localization v.val).index i

/-- The actual group on one tuple of local components. -/
abbrev ComponentPoints (V : Finset (Place F)) (j : G.Indices V) :=
  ∀ v : V, ((G.localGroup v.val).component (j v)).points

/-- The disjoint union `G_V(F_V)` over tuples of components. -/
abbrev Points (V : Finset (Place F)) := Σ j, G.ComponentPoints V j

/-- Rational points of a global component viewed at all places in `V`. -/
def rationalAt (V : Finset (Place F)) (i : G.Index) :
    (G.component i).points →* G.ComponentPoints V (G.indices V i) :=
  MonoidHom.pi fun v : V => ((G.localization v.val).component i).onPoints

/-- Adelic points with the global component retained. -/
abbrev AdelicPoints := Σ i, AdelicGroupPoints F (G.component i).G

end GlobalKGroup

end Global

end Langlands.Stabilization.Geometric

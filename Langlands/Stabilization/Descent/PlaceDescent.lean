import Langlands.Stabilization.Descent.AdjointLocalization
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.Lie.BaseChange

/-! # The descent square at all places of a number field -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
open Langlands.Galois Langlands.Endoscopy.TwistedConjugacy Langlands.Endoscopy.StableOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent.PlaceDescent

open GroupScheme NumberFieldHasseKernel Global DescentInclusion AdjointLocalization
open Endoscopy.LocalDuality

variable {F : Type} [Field F] [NumberField F]

/-- The field underlying the adelic completion at a place. -/
def completion (v : Place F) : Type := placeCompletion F v

instance : (v : Place F) → Field (completion v)
  | .inl w => inferInstanceAs (Field w.Completion)
  | .inr v => inferInstanceAs (Field (v.adicCompletion F))

instance : (v : Place F) → Algebra F (completion v)
  | .inl w => inferInstanceAs (Algebra F w.Completion)
  | .inr v => inferInstanceAs (Algebra F (v.adicCompletion F))

/-- Fix the same embeddings as the Galois Hasse kernel at each place. -/
def embedding : (v : Place F) → AlgebraicClosure F →ₐ[F] AlgebraicClosure (completion v)
  | .inl w => (PlaceEmbeddings.standard F).infinite w
  | .inr v => (PlaceEmbeddings.standard F).finite v

abbrev galois (v : Place F) := Gal(AlgebraicClosure (completion v)/completion v)

abbrev points (A : GroupScheme (Spec (CommRingCat.of F))) (v : Place F) :=
  ClosurePoints A (completion v)

local notation "Γ" => Gal(AlgebraicClosure F/F)

variable {I G : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ G)

/-- The map of geometric points of the global groups. -/
abbrev geomMap : GeometricPoints I →* GeometricPoints G :=
  I.affinePointsTarget i (CommAlgCat.of F (AlgebraicClosure F))

/-- The map of geometric points of the groups at a completion. -/
abbrev localMap (v : Place F) : points I v →* points G v :=
  I.affinePointsTarget i (CommAlgCat.of F (AlgebraicClosure (completion v)))

omit [NumberField F] in
theorem geom_equivariant (σ : Γ) (x : GeometricPoints I) :
    geomMap i (σ • x) = σ • geomMap i x :=
  Category.assoc _ x i.hom.hom

theorem local_equivariant (v : Place F) (σ : galois v) (x : points I v) :
    localMap i v (σ • x) = σ • localMap i v x :=
  Category.assoc _ x i.hom.hom

theorem square (v : Place F) (x : GeometricPoints I) :
    localMap i v (Lie.affineMap I (embedding v) x) =
      Lie.affineMap G (embedding v) (geomMap i x) :=
  Category.assoc _ x i.hom.hom

/-- Localization of classes is natural for all group scheme morphisms. -/
theorem localize_map (v : Place F) (x : LocallyConstantH1 Γ (GeometricPoints I)) :
    AdjointLocalization.localize G (embedding v)
        (mapContinuousH1 (geomMap i) (geom_equivariant i) x) =
      mapContinuousH1 (localMap i v) (local_equivariant i v)
        (AdjointLocalization.localize I (embedding v) x) := by
  obtain ⟨c, z, _, hz⟩ := x
  subst c
  apply Subtype.ext
  change Quotient.mk (cohomologySetoid (galois v) (points G v))
      (restrictCocycle (decompositionMonoidHom _ (embedding v)) (Lie.affineMap G (embedding v))
        (extend_smul G (embedding v)) (mapCocycle (geomMap i) (geom_equivariant i) z)) =
    Quotient.mk _ (mapCocycle (localMap i v) (local_equivariant i v)
      (restrictCocycle (decompositionMonoidHom _ (embedding v)) (Lie.affineMap I (embedding v))
        (extend_smul I (embedding v)) z))
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
    (square i v (z.val (decompositionMonoidHom _ (embedding v) σ))).symm))

/-- For an adjoint group, neutral restrictions at all places imply global neutrality. -/
theorem neutral_of_places (A : GroupScheme (Spec (CommRingCat.of F))) (hA : IsAdjoint A)
    (x : LocallyConstantH1 Γ (GeometricPoints A))
    (hx : ∀ v : Place F, (AdjointLocalization.localize A (embedding v) x).val =
      neutral (galois v) (points A v)) : x.val = neutral Γ (GeometricPoints A) :=
  adjoint A hA x (fun v => hx (.inr v)) (fun w _ => hx (.inl w))

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [NumberField F] in
/-- Local constancy on points over the closure of an extension field follows by
base changing the group before applying the geometric orbit theorem. -/
theorem local_orbit (L : Type) [Field L] [Algebra F L] (x : ClosurePoints G L) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure L/L) => σ • x) := by
  let H := (GroupScheme.baseChange (algebraBaseMap F L)).obj G
  let : IsAffineHom H.X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F L))
    infer_instance
  let : Smooth H.X.hom := by
    change Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F L))
    infer_instance
  let e := Lie.affineBaseChangeEquiv F L G (AlgebraicClosure L)
  obtain ⟨y, rfl⟩ := e.surjective x
  have he (σ : Gal(AlgebraicClosure L/L)) : e (σ • y) = σ • e y :=
    Lie.affineBaseChangeEquiv_naturality F L G σ.toAlgHom y
  simp_rw [← he]
  exact (TwistedElliptic.StableIndexCount.smul_locallyConstant H y).comp e

variable [Mono i.hom.hom]

/-- The global descent inclusion induced by a subgroup scheme. -/
def globalInclusion : DescentInclusion Γ (GeometricPoints I) (GeometricPoints G) where
  j := geomMap i
  inj _ _ h := (cancel_mono i.hom.hom).mp h
  equivariant := geom_equivariant i
  lc := TwistedElliptic.StableIndexCount.smul_locallyConstant G

/-- The descent inclusion induced by the same subgroup scheme at a place. -/
def localInclusion (v : Place F) : DescentInclusion (galois v) (points I v) (points G v) where
  j := localMap i v
  inj _ _ h := (cancel_mono i.hom.hom).mp h
  equivariant := local_equivariant i v
  lc := local_orbit (completion v)

/-- The localization used for selecting the descent classes. -/
def restriction (v : Place F) : (globalInclusion i).Localization (localInclusion i v) where
  ρ := decompositionMonoidHom (completion v) (embedding v)
  continuous := (decompositionHom (completion v) (embedding v)).continuous
  i := Lie.affineMap I (embedding v)
  g := Lie.affineMap G (embedding v)
  hi := extend_smul I (embedding v)
  hg := extend_smul G (embedding v)
  square := square i v

theorem locI_eq (v : Place F) (x : LocallyConstantH1 Γ (GeometricPoints I)) :
    (restriction i v).locI x = AdjointLocalization.localize I (embedding v) x := rfl

theorem locG_eq (v : Place F) (x : LocallyConstantH1 Γ (GeometricPoints G)) :
    (restriction i v).locG x = AdjointLocalization.localize G (embedding v) x := rfl

end Langlands.Stabilization.Descent.PlaceDescent

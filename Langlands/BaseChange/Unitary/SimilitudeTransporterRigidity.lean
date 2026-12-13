import Langlands.BaseChange.Unitary.SimilitudeSplitRigidity
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity
import Langlands.GroupScheme.AffineWeilUnit

/-! # Descent of transporter rigidity from a splitting field -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "testF" => CommAlgCat.of F F

/-- Every geometric or infinitesimal transporter of `x` to `y` commutes with `g`. -/
def SimilitudeTransporterRigidity (g x y : G.affinePoints testF) : Prop :=
  ∀ (A : CommAlgCat (CommRingCat.of F)) (c : G.affinePoints A),
    let f := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A))
    f x * c = c * f y → f g * c = c * f g

variable (E : Type) [Field E] [Algebra F E]
local notation "Q" => CommAlgCat.of E E
local notation "bchg" => GroupScheme.baseChange (Spec.algebraMap F E)
local notation "bc" => affinePointsBaseChangeMulEquiv F E
local notation "liftE" => MonoidHom.comp (MulEquiv.toMonoidHom (bc E G))
  (GroupScheme.affinePointMap G (CommAlgCat.ofHom (Algebra.ofId F E)))

theorem bc_test (A : Type) [CommRing A] [Algebra F A] [Algebra E A]
    [IsScalarTower F E A] (x : G.affinePoints testF) :
    ((bchg).obj G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId E A)) (liftE x) =
      bc A G (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x) := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    affinePointsBaseChangeMulEquiv_naturality, ← MonoidHom.comp_apply, ← affinePointMap_comp]
  have he : CommAlgCat.ofHom (Algebra.ofId F E) ≫
      CommAlgCat.ofHom ((Algebra.ofId E A).restrictScalars F) = CommAlgCat.ofHom (Algebra.ofId F A) := by
    ext
  rw [he]

private theorem descent [IsAffine G.X.left] {g x y : G.affinePoints testF}
    (h : SimilitudeTransporterRigidity (G := (bchg).obj G) (liftE g) (liftE x) (liftE y)) :
    SimilitudeTransporterRigidity g x y := by
  intro A c f hc
  let R := E ⊗[F] A
  let i : A ⟶ CommAlgCat.of F R := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let j := G.affinePointMap i
  have hj : Function.Injective j := by
    intro a b hab
    apply G.affinePointEvaluation_injective A
    funext u
    have he := congrArg (fun z => G.affinePointEvaluation (CommAlgCat.of F R) z u) hab
    dsimp only [j] at he
    rw [affinePointEvaluation_map, affinePointEvaluation_map] at he
    exact Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap F E).injective he
  let e := (bc R G).toMonoidHom.comp j
  have hf (a : G.affinePoints testF) :
      ((bchg).obj G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId E R)) (liftE a) = e (f a) := by
    rw [bc_test E R]
    dsimp only [e, f, j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have he : CommAlgCat.ofHom (Algebra.ofId F A) ≫ i = CommAlgCat.ofHom (Algebra.ofId F R) := by
      ext
    have he' := DFunLike.congr_fun (G.affinePointMap_comp (CommAlgCat.ofHom (Algebra.ofId F A)) i) a
    rw [he] at he'
    exact congrArg (bc R G) he'
  have hh := h (CommAlgCat.of E R) (e c)
  dsimp only at hh
  rw [hf, hf, hf] at hh
  apply (bc R G).injective.comp hj
  change e _ = e _
  rw [map_mul, map_mul]
  exact hh (by simpa only [map_mul] using congrArg e hc)

variable [TopologicalSpace F] [TopologicalSpace E] [T2Space E] [IsTopologicalRing E]
local instance originalTopology : TopologicalSpace (G.affinePoints testF) :=
  G.affinePointsTopologicalSpace testF
local instance extendedTopology : TopologicalSpace (G.affinePoints (CommAlgCat.of F E)) :=
  G.affinePointsTopologicalSpace _
local instance changedTopology : TopologicalSpace (((bchg).obj G).affinePoints Q) :=
  ((bchg).obj G).affinePointsTopologicalSpace _

/-- Descent gives a single neighbourhood working on every test algebra. -/
theorem exists_similitudeTransporterNeighborhood [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAlgClosed E] (hE : Continuous (algebraMap F E)) {g : G.affinePoints testF}
    {t : T.toGrp ⟶ G} (ht : IsSimilitudeCentralizerTorus g t) :
    ∃ U ∈ 𝓝 g, ∀ x ∈ U, Commute x g → ∀ y ∈ U, Commute y g →
      SimilitudeTransporterRigidity g x y := by
  let T' := (CommGroupScheme.baseChange (Spec.algebraMap F E)).obj T
  let t' : T'.toGrp ⟶ (bchg).obj G := (bchg).map t
  have hT : IsTorus T'.toGrp := ht.1.baseChange (K := E)
  have hs := hT.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have : IsAffineHom G.X.hom := inferInstance
  have : IsAffineHom ((bchg).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  have : LocallyOfFiniteType ((bchg).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  have hm (x : G.affinePoints testF) (hx : Commute x g) :
      liftE x ∈ (GroupScheme.affinePointsTarget T'.toGrp t' Q).range := by
    let f := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F E))
    have he : f x ∈ (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F E)).range := by
      rw [ht.2.2, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
      exact (hx.map f).eq
    obtain ⟨a, ha⟩ := he
    refine ⟨bc E T.toGrp a, ?_⟩
    exact (affinePointsBaseChangeMulEquiv_comp (L := E) t a).symm.trans (congrArg (bc E G) ha)
  have hcont : Continuous liftE :=
    (isHomeomorph_affinePointsBaseChangeMulEquiv F E E G).continuous.comp
      (G.continuous_affinePointMap (CommAlgCat.ofHom (Algebra.ofId F E)) hE)
  obtain ⟨V, hV, hv⟩ := exists_splitTransporterNeighborhood (T := T') t' hs _ (hm g (.refl _))
  exact ⟨liftE ⁻¹' V, hcont.continuousAt hV, fun x hx hxg y hy hyg =>
    descent E (hv _ hx (hm x hxg) _ hy (hm y hyg))⟩

end Langlands.BaseChange.Unitary

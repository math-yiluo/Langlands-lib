import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.Stabilization.Geometric.MultipleHom

/-! # Localization of Levi subgroups, central tori and quasi-split twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [CharZero F]

/-- The multiple group obtained by adjoining the quasi-split component. -/
def QuasiSplitTwist.enlarged {G : MultipleGroup F} (t : QuasiSplitTwist G) :
    MultipleGroup F where
  Index := Option G.Index
  nonempty := ⟨none⟩
  finite := letI := G.finite; inferInstance
  component := G.adjoin t.star
  frames := t.frames
  isClass := t.isClass

section Global

variable {F : Type u} [Field F] [NumberField F] {G M : GlobalKGroup F}

/-- Localization commutes with the map of indices and with the maps of group
schemes, using the actual base change to the completion. -/
def ComponentMap.Localizes
    (θ : ComponentMap M.toMultipleGroup G.toMultipleGroup) (v : Place F)
    (θv : ComponentMap (M.localGroup v).toMultipleGroup (G.localGroup v).toMultipleGroup) :
    Prop :=
  ∀ i, ∃ e : θv.index ((M.localization v).index i) = (G.localization v).index (θ.index i),
    ((M.localization v).component i).iso.hom ≫ θv.map ((M.localization v).index i) ≫
      eqToHom (congrArg (fun j => ((G.localGroup v).component j).G) e) =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map (θ.map i) ≫
      ((G.localization v).component (θ.index i)).iso.hom

/-- A Levi inclusion with compatible local Levi inclusions. -/
structure GlobalLeviEmbedding (M G : GlobalKGroup F)
    extends LeviEmbedding M.toMultipleGroup G.toMultipleGroup where
  localLevi : ∀ v, LeviEmbedding (M.localGroup v).toMultipleGroup (G.localGroup v).toMultipleGroup
  localizes : ∀ v, toComponentMap.Localizes (M := M) (G := G) v (localLevi v).toComponentMap

/-- A central induced torus identified with its local models, compatibly with
the embeddings in the local components. -/
structure GlobalCentralTorus (G : GlobalKGroup F) extends CentralTorus G.toMultipleGroup where
  localTorus : ∀ v, CentralTorus (G.localGroup v).toMultipleGroup
  identify : ∀ v, (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj Z.toGrp ≅
    (localTorus v).Z.toGrp
  localizes : ∀ v i, (identify v).hom ≫ (localTorus v).embed ((G.localization v).index i) =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map (embed i) ≫
      ((G.localization v).component i).iso.hom

/-- An isomorphism between the tori in a Levi and its ambient group respecting
all central inclusions over the global and local fields. -/
structure GlobalLeviEmbedding.Center (m : GlobalLeviEmbedding M G)
    (Z : GlobalCentralTorus G) (W : GlobalCentralTorus M) where
  iso : W.Z.toGrp ≅ Z.Z.toGrp
  respects : m.toLeviEmbedding.RespectsCenter Z.toCentralTorus W.toCentralTorus iso
  localRespects : ∀ v, (m.localLevi v).RespectsCenter (Z.localTorus v) (W.localTorus v)
    ((W.identify v).symm ≪≫
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).mapIso iso ≪≫ Z.identify v)

/-- A quotient by a central induced torus, with the localizations of the same
torus as kernels at the places. -/
structure GlobalCentralExtension (H G : GlobalKGroup F)
    extends CentralExtension H.toMultipleGroup G.toMultipleGroup where
  globalKernel : GlobalCentralTorus H
  kernel_eq : globalKernel.toCentralTorus = kernel
  localExtension : ∀ v,
    CentralExtension (H.localGroup v).toMultipleGroup (G.localGroup v).toMultipleGroup
  localKernel_eq : ∀ v, (localExtension v).kernel = globalKernel.localTorus v
  localizes : ∀ v, toComponentMap.Localizes (M := H) (G := G) v
    (localExtension v).toComponentMap

/-- The localization on the enlarged family must preserve the added component
and extend the original localization. -/
structure GlobalQuasiSplitTwist (G : GlobalKGroup F)
    extends QuasiSplitTwist G.toMultipleGroup where
  localTwist : ∀ v, QuasiSplitTwist (G.localGroup v).toMultipleGroup
  enlargedMap : ∀ v, Localization toQuasiSplitTwist.enlarged (localTwist v).enlarged
  closure_eq : ∀ v, (enlargedMap v).closure = (G.localization v).closure
  star_index : ∀ v, (enlargedMap v).index none = none
  extends_map : ∀ v i, ∃ e : (enlargedMap v).index (some i) = some ((G.localization v).index i),
    ((enlargedMap v).component (some i)).iso.hom ≫
      eqToHom (congrArg (fun j => ((localTwist v).enlarged.component j).G) e) =
        ((G.localization v).component i).iso.hom ∧
    ((enlargedMap v).component (some i)).isoSC.hom ≫
      eqToHom (congrArg (fun j => ((localTwist v).enlarged.component j).sc) e) =
        ((G.localization v).component i).isoSC.hom

end Global

end Langlands.Stabilization.Geometric

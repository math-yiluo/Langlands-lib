import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.SimilitudeTorusCompact
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Compact normalization on actual ordinary centralizers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open AlgebraicGeometry CategoryTheory NumberField Topology
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

private theorem largestCompact_range {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] (f : X →* Y) (hf : IsEmbedding f)
    (hX : HasLargestCompactOpenSubgroup X) : HasLargestCompactOpenSubgroup f.range := by
  let e := MonoidHom.ofInjective hf.injective
  have he : f ∘ e.symm = (Subtype.val : f.range → Y) := by
    funext y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have h : IsEmbedding e.symm := hf.of_comp_iff.mp (by rw [he]; exact IsEmbedding.subtypeVal)
  exact hX.of_isClosedEmbedding e.symm.toMonoidHom
    ⟨h, by change IsClosed (Set.range e.symm); rw [e.symm.surjective.range_eq]; exact isClosed_univ⟩

private local instance pointsTopology {F : Type} [Field F] [TopologicalSpace F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F F)) :=
  G.affinePointsTopologicalSpace (CommAlgCat.of F F)

private theorem largestCompact_torusCentralizer {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {g : G.affinePoints (CommAlgCat.of F F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
    (ht : IsSimilitudeCentralizerTorus g t) :
    HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id _) g) := by
  let : IsAffineHom T.toGrp.X.hom := ht.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let : IsClosedImmersion t.hom.hom.left := ht.2.1
  have h := ht.2.2 (CommAlgCat.of F F)
  have hid : CommAlgCat.ofHom (Algebra.ofId F F) = 𝟙 (CommAlgCat.of F F) := by ext
  rw [hid, affinePointMap_id, MonoidHom.id_apply] at h
  rw [← h]
  exact largestCompact_range _ (GroupScheme.isEmbedding_affinePointsTarget T.toGrp G (CommAlgCat.of F F) t)
    (largestCompact_torusPoints ht.1)

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
  (v : Langlands.Global.FinitePlace k)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k Fv)) G

/-- The torus condition on all affine tests supplies a canonical compact subgroup
of the actual centralizer at the given finite place. -/
theorem largestCompact_of_isSimilitudeRegularAt {g : Gv} {elliptic : Bool}
    (hg : IsSimilitudeRegularAt i v elliptic g) :
    HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id Gv) g) := by
  obtain ⟨_, T, t, ht, _⟩ := hg
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  let : IsAffine (B).X.left := by
    change IsAffine (Limits.pullback G.X.hom (Spec.algebraMap k Fv))
    infer_instance
  let c := affinePointsBaseChangeContinuousMulEquiv k Fv Fv G
  let e := twistedCentralizerEquiv c (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) g
  exact (largestCompact_torusCentralizer ht).of_isClosedEmbedding e.toMonoidHom
    e.toHomeomorph.isClosedEmbedding

end Langlands.BaseChange.Unitary

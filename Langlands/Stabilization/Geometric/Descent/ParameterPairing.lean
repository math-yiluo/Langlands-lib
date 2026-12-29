import Langlands.Stabilization.Geometric.Descent.ParameterOrder
import Langlands.Stabilization.Singular.EllipticMultiplicity
import Langlands.Stabilization.Singular.CentreTransportProof
import Langlands.Stabilization.Elliptic.RegularClassCountProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof

/-! # Characters attached to rational classes in the adelic fibre -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Galois Langlands.ProfiniteCohomology Langlands.Endoscopy.LocalDuality
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular

variable {F : Type} [Field F] [NumberField F]
  {I G D H : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

/-- Pullback on the localization kernels is contravariantly functorial. -/
theorem sha_comp (hH : IsConnectedReductive H) (q : G ⟶ H) (x : DualCentreSha hH) :
    dualCentreShaMap hI hH (i ≫ q) x = dualCentreShaMap hI hG i (dualCentreShaMap hG hH q x) := by
  have hc : dualCentreMap hI hH (i ≫ q) = dualCentreMap hG hH q ≫ dualCentreMap hI hG i := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro y
    let z' : fundamentalGroup F H (AlgebraicClosure F) hH →ₗ[ℤ] Additive ℂˣ := z
    exact congrArg z'
      (LinearMap.congr_fun ((algebraicFundamentalGroupFunctor F (AlgebraicClosure F)).2
        I G H hI hG hH (chosenChoice F I hI) (chosenChoice F G hG)
          (chosenChoice F H hH) i q) y).symm
  apply Subtype.ext
  change (coeffMap (dualCentreMap hI hH (i ≫ q)) 1).hom x.val =
    (coeffMap (dualCentreMap hI hG i) 1).hom ((coeffMap (dualCentreMap hG hH q) 1).hom x.val)
  rw [hc, coeffMap_comp, ModuleCat.comp_apply]

/-- An isomorphism on integral fundamental groups induces a bijection on Sha. -/
theorem sha_bijective (hp : Function.Bijective
    (fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i)) :
    Function.Bijective (dualCentreShaMap hI hG i) := by
  let L : (Singular.centreAction hI).Equiv (Singular.centreAction hG) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective _ hp)
      fun g => LinearMap.ext (piMap_galois hI hG i g)
  let c : dualCentreRep hG ≅ dualCentreRep hI := Rep.mkIso (centreRepEquiv L)
  exact (absoluteShaEquiv (PlaceEmbeddings.standard F) c 1).bijective

/-- Dualities on the three Hasse kernels. Naturality is required only for the
maps to the torus quotient by the simply connected derived group. -/
structure HasseData where
  derived : D ⟶ G
  isDerived : IsDerivedSubgroup derived
  simplyConnected : IsSimplyConnected D
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  isTorus : IsTorus torus.toGrp
  projection : G ⟶ torus.toGrp
  isQuotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range derived) projection
  ambient : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ
  centralizer : NumberFieldHasseKernel F I ≃ AddChar (DualCentreSha hI) ℂ
  abelian : NumberFieldHasseKernel F torus.toGrp ≃
    AddChar (DualCentreSha isTorus.isConnectedReductive_of_fieldSplitting) ℂ
  duality : TorusTargetHasseDuality hG hI isTorus i projection ambient centralizer abelian

namespace HasseData

variable {hI hG i}

theorem nonempty {d : D ⟶ G} (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    (h : CocenterHasseDuality hG hI i d) : Nonempty (HasseData (D := D) hI hG i) := by
  obtain ⟨T, q, _, hq, hT, _⟩ := cocenterQuotientExistence F G D d hG hd
  obtain ⟨eG, eI, eT, he⟩ := h T q hT hq
  exact ⟨⟨d, hd, hD, T, hT, q, hq, eG, eI, eT, he⟩⟩

variable (U : HasseData (D := D) hI hG i)

/-- Recover the square for the inclusion from the two torus-target squares. -/
theorem naturality (a : NumberFieldHasseKernel F I) (b : DualCentreSha hG) :
    U.ambient (NumberFieldHasseKernel.map i a) b = U.centralizer a (dualCentreShaMap hI hG i b) := by
  obtain ⟨_, _, _, _, _, _, hg, hi⟩ := U.duality
  have hp := (cocenterClasses torusFundamental F (AlgebraicClosure F) G D hG U.derived
    U.isDerived U.simplyConnected U.torus U.isTorus U.projection U.isQuotient).1
  obtain ⟨c, rfl⟩ := (sha_bijective _ _ _ hp).surjective b
  rw [← hg, ← Elliptic.hasseKernel_map_comp, hi, sha_comp hI hG i]

theorem relative_iff (a : NumberFieldHasseKernel F I) :
    NumberFieldHasseKernel.map i a = NumberFieldHasseKernel.trivial ↔
      ∀ b, U.centralizer a (dualCentreShaMap hI hG i b) = 1 := by
  have h := U.duality.2.2.2.1
  constructor
  · intro ha b
    rw [← U.naturality, ha, h]
    rfl
  · intro ha
    apply U.ambient.injective
    rw [h]
    exact DFunLike.ext _ _ fun b => (U.naturality a b).trans (ha b)

/-- Restrict duality to the relative Hasse kernel and descend the resulting
characters through the image of the ambient localization kernel. -/
def relative : NumberFieldHasseKernel.Relative (F := F) i ≃
    AddChar (Obstruction (dualCentreMap hI hG i)) ℂ :=
  (U.centralizer.subtypeEquiv U.relative_iff).trans
    (Elliptic.charactersTrivialOnRange (dualCentreShaMap hI hG i))

theorem relative_apply (a : NumberFieldHasseKernel.Relative (F := F) i)
    (b : DualCentreSha hI) : U.relative a
      (QuotientAddGroup.mk' (Coefficient.shaMap (dualCentreMap hI hG i)).range b) = U.centralizer a.val b := rfl

variable {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
  (hi : (G.pointCentralizer x).IsRepresentedBy i)
  [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]

/-- The character of the obstruction group attached to a rational conjugacy
class in the adelic class of `x`, through its transporter class. -/
def pairing : AdelicallyConjugateClasses (F := F) x ≃
    AddChar (Obstruction (dualCentreMap hI hG i)) ℂ :=
  (adelicallyConjugateClassesEquivRelativeHasseKernel hi).trans U.relative

theorem pairing_apply (c : AdelicallyConjugateClasses (F := F) x) (b : DualCentreSha hI) :
    U.pairing hi c (QuotientAddGroup.mk' (Coefficient.shaMap (dualCentreMap hI hG i)).range b) =
      U.centralizer (adelicallyConjugateClassesEquivRelativeHasseKernel hi c).val b := rfl

end HasseData

end Langlands.Stabilization.Geometric.Descent.Parameter

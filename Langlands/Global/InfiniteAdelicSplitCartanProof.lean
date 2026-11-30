import Langlands.Global.InfiniteAdelicSplitCartanAssembly
import Langlands.GroupScheme.Lie.SplitMaximalTorusCartan
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.RCLikeLeviIwasawa

/-! # A maximal torus gives a split Cartan subalgebra at infinity -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme InfiniteAdelicGroupPoints Langlands.Algebra.HarishChandra

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The complexified image of a maximal torus gives the required split Cartan
subalgebra and parabolic element at infinity. -/
theorem infiniteAdelicSplitCartan : InfiniteAdelicSplitCartanStatement.{u} := by
  apply infiniteAdelicSplitCartan_of_placeRanges
  intro F _ _ G _ T _ j hG hj v
  let K := ULift.{u} ℂ
  let : Algebra F K := complexifiedPlaceAlgebra F v
  let : Smooth G.X.hom := hG.smooth
  let b := algebraBaseMap F K
  let GK := (GroupScheme.baseChange b).obj G
  let TK := (CommGroupScheme.baseChange b).obj T
  let jK : TK.toGrp ⟶ GK := (GroupScheme.baseChange b).map j
  have hGK : IsConnectedReductive GK := connectedReductiveFieldExtensionStatement F K G hG
  have hjK : IsMaximalTorus jK := (maximalTorusBaseChange F K G T j hj.1 hj.2.1).mp hj
  let : IsAffineHom GK.X.hom := hGK.isAffineHom
  let : Smooth GK.X.hom := hGK.smooth
  let : IsAffineHom TK.toGrp.X.hom := complexifiedPlaceGroup_isAffineHom F T.toGrp v
  let : Mono jK.hom.hom := hjK.2.1.mono_overHom
  let : IsAlgClosed K := Langlands.Analytic.isAlgClosed_of_ringEquiv K ULift.ringEquiv.symm
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hsurj : Function.Surjective (algebraMap ℂ K) := fun z => ⟨ULift.down z, rfl⟩
  change IsSplitCartan (LieHom.range (Lie.targetMapComplexLieHom jK))
  exact Lie.isSplitCartan_complexTorusRange jK hGK hjK hsurj

end Langlands.Global

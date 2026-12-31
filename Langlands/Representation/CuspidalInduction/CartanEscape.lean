import Langlands.Representation.CuspidalInduction.CartanTest
import Langlands.Representation.CuspidalInduction.StandardWall
import Langlands.Representation.CuspidalInduction.PointTopology
import Langlands.Representation.CuspidalSupport.RationalCenterAlmostFG
import Langlands.Representation.Aubert.General.RationalJacquetCartanDatum
import Langlands.Representation.Aubert.General.RationalEndpoint
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! Cartan escape for the full inverse image. No splitting over
the center, nor any restriction on the order of the kernel, is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Cover
open Langlands Langlands.GroupScheme Langlands.Aubert.General
open Langlands.Aubert.General.RationalPointFamily Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* rationalPoints G}

theorem escape_standard (hG : IsConnectedReductive G) (ext : Extension q)
    (S : StandardParabolicSystem (rationalPoints G)) [Finite S.Δ]
    (I : Finset S.Δ) (top : S.levi I = ⊤)
    (rad : ∀ J : {J : Finset S.Δ // J ⊂ I}, ProperPair G (S.parabolic J.val) (S.unipotent J.val)) :
    Escape q (radicals (ProperPair G)) := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact escape_of_cartan ext (CuspidalSupport.GeneralCoefficients.rationalCenterAlmostFG F G hG)
    (U := fun J : {J : Finset S.Δ // J ⊂ I} => S.unipotent J.val)
    (fun J => ⟨_,rad J⟩) top (S.isCompact_cartanCompact I) (S.cartan I) (S.contraction I)

theorem escape_rational (joint : JointSpecialCompactBasisExistenceStatement.{u})
    (hG : IsConnectedReductive G) (ext : Extension q) : Escape q (radicals (ProperPair G)) := by
  obtain ⟨S,i,ν,hi,hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨D,x,Z,j,s,_,hrep,hsj,_,_,hsc,_,hP,_,_,hcompat,hbasis⟩ :=
    joint F G hG S i hi ν hν
  obtain ⟨F0,hF0⟩ := exists_isFiniteLatticeTransversal D x ν hcompat
  let R := rationalStandardParabolicSystem hG hi hν standardCocharacter standardParabolicOrder
    D x hrep hsj hsc hP hcompat hbasis hF0
  have : Finite (SimpleRoot i ν) := finite_simpleRoot hG hi ν
  let _ : Fintype (SimpleRoot i ν) := Fintype.ofFinite _
  let _ : Finite R.Δ := inferInstanceAs (Finite (SimpleRoot i ν))
  apply escape_standard hG ext R (Finset.univ : Finset (SimpleRoot i ν))
    (levi_univ_eq_top i ν standardCocharacter hG hi hν)
  intro J
  exact RootMotion.standard_pair hG hi hν (show J.val ≠ (Finset.univ : Finset (SimpleRoot i ν))
    from ne_of_lt J.property)

end CuspidalInduction.Cover

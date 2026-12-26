import Langlands.Endoscopy.Weighted.DiagramConjugateTorus.Model
import Langlands.Endoscopy.Weighted.DiagramConjugateTorus
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorusProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # Proof of the conjugate torus of an unramified diagram

`diagramConjugateTorus` proves `DiagramConjugateTorusStatement`. The torus `S` is the Galois
descent of the conjugate of `T` by the conjugator (`exists_conjugate_torus`), its model `P`
is the schematic closure of `S` in `M`, and `P` is reductive because the conjugacy is
realized over the maximal unramified extension by an integral point
(`exists_iso_conj_of_tower`, `isReductive_of_conj`). -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable GaloisPointComparison

universe u

namespace DiagramConjugateTorus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

omit [CharZero F] in
/-- A torus with a reductive integral model splits over the maximal unramified extension.
This repeats the private lemma `split_unramified` of `DiagramEpsilonTorusProof`. -/
theorem split_unramified {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group) :
    IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) := by
  have := Q.isCommMonObj_group
  let U : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := Q.group }
  have hU : RelativeTorus.IsTorus Q.group := relativeTorus_of_commutative_reductive U hQ
  have hT := IsConnectedReductive.of_iso Q.genericIso.symm (hQ.isConnectedReductive_algebraMap F)
  have hs := (hU.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).isTorus
  obtain ⟨I, hI, j, -, hj⟩ := Q.exists_isIso_genericSplitTorusHom_baseChangeUnramified hT hs
  exact ⟨I, hI, ⟨(asIso (Q.baseChangeUnramified.genericSplitTorusHom j)).symm⟩⟩

end DiagramConjugateTorus

open DiagramConjugateTorus in
/-- The conjugate torus of an unramified diagram. -/
theorem diagramConjugateTorus : DiagramConjugateTorusStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM T t ht Q hQ K A U B g hg hU
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨S, s, c, hs, hc⟩ := exists_conjugate_torus M T t ht g hg hU
  obtain ⟨P, eP, heP⟩ := integralModelSchematicClosure ↥𝒪[F] F G M S.toGrp s hs.2.1
  obtain ⟨hQred, ⟨eQ, heQ⟩, -, -⟩ := hQ
  obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hg
  obtain ⟨w, rfl⟩ := hy
  have hgz : g = GaloisPoint.relativeExtend F (inertiaFixedField F) (SeparableClosure F) G
      (baseChangeCoeffEquiv F (inertiaFixedField F) G
        (M.baseChangeUnramified.integralPointMap w)) :=
    hyg.symm
  have hc' := hc
  rw [hgz] at hc'
  obtain ⟨cL, hcL⟩ := exists_iso_conj_of_tower (inertiaFixedField F) (SeparableClosure F)
    s t hs.2.1 ht.2.1 _ c hc'
  have hPred : IsReductive P.group := isReductive_of_conj M eP heP.1 eQ heQ hQred w cL hcL
  refine ⟨S, s, P, c, hs, ⟨hPred, ⟨eP, heP.1⟩, eP.integralPoints_eq_comap heP.1,
    unramifiedUnit_eq_comap M P eP heP.1⟩, split_unramified P hPred, hc, ?_⟩
  intro θ α hθα hθg
  exact exists_aut_restrict s t hs.2.1 g c hc θ α hθα hθg

end Langlands.Endoscopy.Weighted

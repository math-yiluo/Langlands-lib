import Langlands.GroupScheme.RelativeLevi.BlockDiagramBaseChange
import Langlands.GroupScheme.RelativeLevi.BlockFactorDescent
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Torus.SelfCentralizingConjugacyUniversallyClosedReduction

/-! # The unipotent radical of a Borel given by split block factors -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open BlockPointModel SelfCentralizingConjugacyUniversallyClosedReduction

variable {X : CommRingCat.{u}} {G H : GroupScheme (Spec X)}
  {T : CommGroupScheme (Spec X)} {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}

/-- A common étale splitting cover for the two inclusions and the diagonal projection. -/
structure BlockBorelCover {X : CommRingCat.{u}} {G H : GroupScheme (Spec X)}
    {T : CommGroupScheme (Spec X)} (t : T.toGrp ⟶ G) (p : H ⟶ G) (δ : H ⟶ T.toGrp) where
  R : CommRingCat.{u}
  b : Spec R ⟶ Spec X
  [etale : Etale b]
  [surjective : Surjective b]
  J : Type
  [finite : Finite J]
  n : ℕ
  factors : ClosedFactors J n (T := (CommGroupScheme.baseChange b).obj T)
    ((GroupScheme.baseChange b).map t) ((GroupScheme.baseChange b).map p)
    ((GroupScheme.baseChange b).map δ)

attribute [instance] BlockBorelCover.etale BlockBorelCover.surjective BlockBorelCover.finite

namespace BlockBorelCover

variable (C : BlockBorelCover (T := T) t p δ)

include C in
theorem pair : IsBlockBorelPair (T := T) t p := ClosedFactors.descend C.b C.factors

variable {k : Type u} [Field k] (a : Spec (CommRingCat.of k) ⟶ Spec X)

local notation "A" => GroupScheme.baseChange a
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure k)

/-- The factor diagram on the geometric fibre, by lifting the geometric point. -/
def geometricDiagram : Diagram C.J C.n
    (T := (CommGroupScheme.baseChange (toAlgebraicClosure k)).obj
      ((CommGroupScheme.baseChange a).obj T))
    ((B).map ((A).map t)) ((B).map ((A).map p)) ((B).map ((A).map δ)) :=
  Diagram.pullbackSquare C.b (algClosedPointLift C.b (toAlgebraicClosure k ≫ a)) a
    (toAlgebraicClosure k) (algClosedPointLift_comp C.b _) C.factors.toFactors.diagram

include C in
/-- The diagonal projection on any field fibre has geometric unipotent radical as kernel. -/
theorem radical : LeviSubgroup.IsGeometricUnipotentRadical (kernelι ((A).map δ)) := by
  classical
  let := Fintype.ofFinite C.J
  obtain ⟨hG,ht,hp,-⟩ := C.pair
  have hGA := hG.baseChange a
  have hta := ht.baseChange a
  have hpa := hp.baseChange a
  have : IsAffineHom ((A).obj G).X.hom := hGA.isAffineHom
  have : IsClosedImmersion ((A).map t).hom.hom.left := hta
  have : IsClosedImmersion ((A).map p).hom.hom.left := hpa
  have : IsAffineHom ((A).obj H).X.hom := by
    rw [← Over.w ((A).map p).hom.hom]
    infer_instance
  have : IsAffineHom ((A).obj T.toGrp).X.hom := by
    rw [← Over.w ((A).map t).hom.hom]
    infer_instance
  have hr : IsClosedSubgroup (kernelι ((A).map δ)) :=
    inferInstanceAs (IsClosedImmersion (kernelι ((A).map δ)).hom.hom.left)
  let D := C.geometricDiagram a
  have hu : D.model.Unitriangular ((B).map ((A).map p)) ((B).map (kernelι ((A).map δ))) := by
    intro V y
    rw [SubgroupFunctor.range_baseChangeHom, ← kernel_range_baseChange]
    exact D.unipotent V y
  have h := (D.model.radical (hta.baseChange (toAlgebraicClosure k))
    (hpa.baseChange (toAlgebraicClosure k)) D.diagonal D.triangular
    (hGA.isConnectedReductive_baseChange (toAlgebraicClosure k))
    (hr.baseChange (toAlgebraicClosure k)) hu).1
  exact ⟨IsUnipotentRadical.of_baseChange (K := AlgebraicClosure k) h hr, h⟩

end BlockBorelCover
end Langlands.GroupScheme

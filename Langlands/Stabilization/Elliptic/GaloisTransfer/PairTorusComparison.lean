import Langlands.Stabilization.Elliptic.PairDatum
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer
import Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable

/-! # Stable geometric torus comparison inside the endoscopic dual group -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- If the datum contains the ambient dual torus with lifts of its Galois
 action, the two tori admit a geometric identification whose dual comparison
 lies inside the endoscopic dual group and whose inverse gives a stable
 conjugacy class of embeddings in the endoscopic group. -/
def PairTorusComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L)
    (a : Choice F G) (A : GaloisEllipticTriple F L),
    (M.embed a).range ≤ A.D.dual →
    (∀ σ : Gal(AlgebraicClosure F/F), ∃ g : ComplexGL L.n, (g, σ) ∈ A.D.group ∧
      ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)) →
    ∀ b : Choice F A.H,
    let T := CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
    ∃ (f : T.obj b.torus ≅ T.obj a.torus) (x : ComplexGL L.n),
      x ∈ A.D.dual ∧ AdmissibleVia M A b a f x ∧
      ∀ σ : Gal(AlgebraicClosure F/F), ∃ n,
        b.IsConjugationComparison (AlgebraicClosure F) b n (f ≪≫ (GaloisConj.iso σ f).symm)

end Langlands.Stabilization.Elliptic.GaloisTransfer

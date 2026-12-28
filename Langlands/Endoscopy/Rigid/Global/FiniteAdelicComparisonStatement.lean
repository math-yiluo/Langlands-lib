import Langlands.Endoscopy.Rigid.Global.AdelicLevel
import Langlands.Endoscopy.Rigid.Global.LocalCanonical
import Langlands.Endoscopy.Rigid.Global.TateCanonical

/-! # Finite-stage comparison of the two adelic images

The equality at each finite index in the proof of Kaletha, *Global rigid
inner forms*, Proposition 3.5.2. The inverse-limit adjustment is separate.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The component of the adelic class of the local extensions at a finite index. -/
def LocalExtensions.adelicLevel (W : LocalExtensions F)
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) : AdelicLevel.H2 ι i :=
  (AdelicLevel.ofBand
    (AdelicShapiro.cocycle (decompositionSection ι) (LocalExtensions.representatives W)) i).toClass

/-- The finite component is calculated by projecting the same Shapiro cocycle. -/
theorem LocalExtensions.adelic_atStage (W : LocalExtensions F)
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F) (n : ℕ) :
    (W.adelic ι S).atStage n = W.adelicLevel ι (S.stage n) := rfl

/-- At each admissible index the principal image of a distinguished finite
class equals the adelic image assembled from canonical local extensions. -/
def FiniteAdelicComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (hi : i.Admissible ι) (x : LevelH2 ι i), x.IsDistinguished hi →
    ∀ (W : LocalExtensions F), W.IsCanonical → x.adelicImage = W.adelicLevel ι i

end Langlands.Endoscopy.Rigid.Global

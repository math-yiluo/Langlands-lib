import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Global.AdelicGroupProduct

/-! # Naturality of the infinite and finite adelic factors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

/-- The finite adelic part commutes with the adelic map of a group-scheme homomorphism. -/
theorem finite_map {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    (f : G ⟶ H) (g : AdelicGroupPoints F G) :
    finite F H (map F G H f g) =
      G.affinePointsTarget f (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) (finite F G g) :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (AlgHom.snd F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) g

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
  (f : H ⟶ G)

/-- The infinite part commutes with the adelic map of a homomorphism. -/
theorem infinite_map' (g : AdelicGroupPoints F H) :
    infinite F G (map F H G f g) =
      H.affinePointsTarget f (CommAlgCat.of F (InfiniteAdeleRing F)) (infinite F H g) :=
  DFunLike.congr_fun (H.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) g

end Langlands.Global

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]

/-- The adelic point map acts separately on the infinite and finite factors. -/
theorem map_pair (j : M ⟶ G) (a : InfiniteAdelicGroupPoints F M)
    (b : FiniteAdelicGroupPoints F M) :
    map F M G j (pair F M a b) =
      pair F G (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) a)
        (M.affinePointsTarget j (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) b) := by
  have hi (x : AdelicGroupPoints F M) : infinite F G (map F M G j x) =
      M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) (infinite F M x) :=
    DFunLike.congr_fun (M.affinePointsTarget_naturality j (CommAlgCat.ofHom
      (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) x
  apply (split F G).injective
  simp only [split_apply, hi, finite_map, infinite_pair, finite_pair]

end Langlands.Automorphic.GroupSchemeFunctions

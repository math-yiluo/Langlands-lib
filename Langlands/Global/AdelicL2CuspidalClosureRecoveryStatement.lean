import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Unitary.DiscretePart

/-! # Finite vectors of the closure of a stable module of finite cuspidal vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- In an irreducible closed invariant subspace `V` of the cuspidal part of `L²([G])`,
a subspace `M` of finite vectors of `V` that is stable under the archimedean maximal
compact subgroup and under `G(𝔸_f)` consists of all finite vectors of its closure. -/
def AdelicL2CuspidalClosureRecoveryStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    SmoothOfRelativeDimension d G.X.hom →
    let R := canonicalL2BoundedRightAction hG
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    ∀ (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      V ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG →
    ∀ (M : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      M ≤ V ⊓ canonicalL2FiniteSubmodule hG K →
      (∀ k : Kinf, ∀ x ∈ M, R (ofInfinite F G k.val) x ∈ M) →
      (∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M, R (ofFinite F G l) x ∈ M) →
      M.topologicalClosure ⊓ canonicalL2FiniteSubmodule hG K = M

end Langlands.Global

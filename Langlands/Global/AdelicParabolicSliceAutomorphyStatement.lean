import Langlands.Global.AdelicStandardBruhatPiece
import Langlands.Global.AdelicIntertwiningLeviQuotient

/-! # The slice criterion for automorphic forms on `U(𝔸) M(F) \ G(𝔸)`

For a standard parabolic `P_J = M_J U_J` and `k ∈ K`, the normalized slice of a function `f`
on `G(𝔸)` is `m ↦ δ_{P_J}(m)^{-1/2} f(m k)` on `M_J(𝔸)` (`normalizedLeviValue`).
Mœglin–Waldspurger (I.2.17) show that a function on `U_J(𝔸) M_J(F) \ G(𝔸)` is automorphic if
and only if it is smooth, `K`-finite, and all its normalized slices are automorphic on
`M_J(F) \ M_J(𝔸)`. The statement of this module is the "if" direction, with smoothness replaced
by continuity and invariance under an open subgroup of `G(𝔸_f)`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

/-- **Slice criterion for automorphy on `U_J(𝔸) M_J(F) \ G(𝔸)`** (Mœglin–Waldspurger I.2.17,
"if" direction). Let `fam` be a standard parabolic family of `G` over a number field, `J` a
standard index, and `K` a maximal compact subgroup of `G(𝔸)` with the Iwasawa property for the
minimal standard parabolic and with maximal compact inverse images in all standard Levi
subgroups. Let `rho` be a closed matrix embedding of `G`. Let `f` be a continuous function on
`G(𝔸)`, left invariant under `U_J(𝔸) M_J(F)`, right invariant under an open subgroup of
`G(𝔸_f)`, whose right translates under `K_∞ = K ∩ G(𝔸_∞)` span a finite-dimensional space.
Suppose that for every `k ∈ K` the normalized slice `m ↦ δ_{P_J}(m)^{-1/2} f(m k)` is
automorphic on `M_J(F) \ M_J(𝔸)` for the inverse image of `K_∞` in `M_J(𝔸_∞)` and the
restriction of `rho`. Then `f` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for `K_∞` and `rho`. -/
def ParabolicSliceAutomorphyCriterionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    (K : Subgroup (AdelicGroupPoints F G)),
    IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K →
    IsMaximalCompactSubgroup F G K →
    (∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ f : AdelicGroupPoints F G → ℂ,
      IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) f →
      Continuous f →
      (∃ L : Subgroup (FiniteAdelicGroupPoints F G),
        IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
          ∀ l ∈ L, ∀ g : AdelicGroupPoints F G, f (g * ofFinite F G l) = f g) →
      IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      (∀ k : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
        (rationalSubgroup F (fam.M J))
        ((K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom).comap
          (ofInfinite F (fam.M J)).toMonoidHom)
        (rho.restrict (fam.l J ≫ fam.p J))
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k.val)) →
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J f

end Langlands.Global

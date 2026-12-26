import Langlands.Global.AdelicGroupPointTopology
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Torus.Maximal

/-! # Products of the simply connected cover and a maximal torus near `1` in `G(𝔸)`

For a connected reductive group `G` over a number field `F`, the adelic points
`π d(X) · t(s)`, with `X` an adelic point of the simply connected cover `C` of the derived
group `D` and `s` an adelic point of a maximal torus `T`, form a neighbourhood of `1` in
`G(𝔸_F)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Global

open GroupScheme

/-- Let `F` be a number field, `d : D ⟶ G` the inclusion of the derived group of a connected
reductive group `G` over `F`, `π : C ⟶ D` a simply connected central cover, and
`t : T ⟶ G` a maximal torus. Then the adelic points `π d(X) · t(s)`, with `X ∈ C(𝔸_F)` and
`s ∈ T(𝔸_F)`, form a neighbourhood of `1` in `G(𝔸_F)`. The connected reductivity of `G` is
part of `IsSimplyConnectedDerivedCover d π`. -/
def AdelicCoverTorusProductNhdsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G D C : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (d : D ⟶ G) (π : C ⟶ D) (t : T.toGrp ⟶ G),
    IsSimplyConnectedDerivedCover d π → IsMaximalTorus t →
      {g : AdelicGroupPoints F G | ∃ (X : AdelicGroupPoints F C)
          (s : AdelicGroupPoints F T.toGrp),
        C.affinePointsTarget (π ≫ d) (CommAlgCat.of F (AdeleRing (𝓞 F) F)) X *
          GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F (AdeleRing (𝓞 F) F)) s =
            g} ∈
        𝓝 (1 : AdelicGroupPoints F G)

end Langlands.Global

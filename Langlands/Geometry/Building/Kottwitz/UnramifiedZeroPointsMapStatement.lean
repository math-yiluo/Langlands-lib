import Langlands.Geometry.Building.KPZeroSubgroups

/-!
# Homomorphisms preserve the subgroups `G(K)^0`

`UnramifiedZeroPointsMapStatement`: over the maximal unramified extension `K` of a
nonarchimedean local field, every homomorphism `f : G → H` of `K`-groups maps the subgroup
`G(K)^0` of KP Definition 2.6.23(1) into `H(K)^0`, for every choice of the data defining
the two subgroups (`UnramifiedZeroDatum.zeroPoints`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **Functoriality of `G(K)^0`.** Let `F` be a nonarchimedean local field and `K = F^ur`. For
every homomorphism `f : G → H` of group schemes over `K` and all data `E_G`, `E_H` of KP
Definition 2.6.23(1) for `G` and `H`, the image of `G(K)^0` under `f : G(K) → H(K)` lies in
`H(K)^0`. (Such data exist only for connected reductive groups; by KP Proposition 11.5.4,
`G(K)^0` is the kernel of the Kottwitz homomorphism, which is functorial by KP
Lemma 11.5.1.) -/
def UnramifiedZeroPointsMapStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) (f : G ⟶ H)
    (EG : UnramifiedZeroDatum F G) (EH : UnramifiedZeroDatum F H),
    EG.zeroPoints.map (rationalPoints.map f) ≤ EH.zeroPoints

end Langlands.Geometry.Building

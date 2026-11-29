import Langlands.Global.AdelicIwasawaAssembly
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Hecke.Corner

/-!
# Commutativity of the Hecke corners of an integral family at almost all places

Let `F` be a number field and `G` a connected reductive group over `F`. Let `U v` be compact
open subgroups of `G(F_v)` at the finite places such that every regular function on `G` takes
integral values on `U v` for almost all `v` (`IsUniformlyIntegral`), and every point of
`G(𝔸_F)` has its `v`-component in `U v` for almost all `v`. The proposition
`IntegralFamilyCornerCommutativityStatement` asserts that, for any Haar measures `μp v` on
`G(F_v)`, the Hecke algebra `Corner (μp v) (U v)` of `U v`-bi-invariant locally constant
compactly supported functions under convolution is commutative for almost all `v`.

The two hypotheses force `U v` to be the group of integral points of an integral model of `G`
for almost all `v`. These are hyperspecial for almost all `v` (Getz–Hahn, Proposition 2.4.8;
Tits, 3.9.1), and the Hecke algebra of a hyperspecial subgroup is commutative (Getz–Hahn,
Theorem 5.5.2). The module contains no proof.
-/

noncomputable section

universe uF

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.Hecke

/-- **Commutativity of the Hecke corners of an integral family of compact open subgroups at
almost all places.**

Data: a number field `F`; an affine group scheme `G` over `F`, locally of finite type, with
`IsConnectedReductive G`; the total disconnectedness of `G(F_v)` at every finite place `v`;
compact open subgroups `U v` of `G(F_v)` at the finite places, such that
`IsUniformlyIntegral F G (extendFinite F G (U ·))` and, for every `g ∈ G(𝔸_F)`,
`g_v ∈ U v` for almost all `v`; Haar measures `μp v` on `G(F_v)`.

Conclusion: for almost all finite places `v`, any two elements of
`HeckeAlgebra.Corner (μp v) (U v) (hU v)` commute. -/
def IntegralFamilyCornerCommutativityStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ [∀ v : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
      (U : ∀ v : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
      (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))),
      IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup) →
      (∀ g : AdelicGroupPoints F G,
        ∀ᶠ v : FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v) →
      ∀ (μp : ∀ v : FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
        [∀ v, (μp v).IsHaarMeasure],
        ∀ᶠ v : FinitePlace F in Filter.cofinite,
          ∀ f g : HeckeAlgebra.Corner (μp v) (U v) (hU v), f * g = g * f

end Langlands.Hecke

import Langlands.Stabilization.Geometric.GlobalMaps
import Langlands.Stabilization.Elliptic.DualModel
import Langlands.Endoscopy.Data.LocalizationOut

/-! # The global setting and realizations of ordinary global endoscopic data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

/-- The global setting of Arthur, *A stable trace formula I*, §4: a K-group `G` over the
number field `F` with a quasi-split inner twist `G*`, a global Weil-type group `W` with a
continuous projection of dense image onto the absolute Galois group, local Weil-type groups
`Wv v` with their localization maps, compatible with the restriction maps of the local
closures of `G`, and the Galois form `galoisL` of the L-group of `G*` with its dual model and
the dual models of the local quasi-split inner forms. -/
structure Setting (F : Type) [Field F] [NumberField F] where
  G : GlobalKGroup F
  twist : GlobalQuasiSplitTwist G
  W : Type
  [groupW : Group W]
  [topologyW : TopologicalSpace W]
  [topologicalGroupW : IsTopologicalGroup W]
  projection : W →ₜ* Field.absoluteGaloisGroup F
  dense : DenseRange projection
  Wv : Place F → Type
  [groupWv : ∀ v, Group (Wv v)]
  [topologyWv : ∀ v, TopologicalSpace (Wv v)]
  [topologicalGroupWv : ∀ v, IsTopologicalGroup (Wv v)]
  localProjection : ∀ v, Wv v →ₜ* Field.absoluteGaloisGroup (AtPlace F v)
  localDense : ∀ v, DenseRange (localProjection v)
  localization : ∀ v, Wv v →ₜ* W
  commutes : ∀ v x, projection (localization v x) =
    (G.localization v).closure.res (localProjection v x)
  galoisL : MatrixLGroup (Field.absoluteGaloisGroup F)
  dualModel : DualModel F twist.star.G galoisL
  localDualModel : ∀ v, DualModel (AtPlace F v) (twist.localTwist v).star.G
    (galoisL.weilPullback (G.localization v).closure.res.toMonoidHom)

attribute [instance] Setting.groupW Setting.topologyW Setting.topologicalGroupW
  Setting.groupWv Setting.topologyWv Setting.topologicalGroupWv

namespace Setting

variable {F : Type} [Field F] [NumberField F] (S : Setting F)

/-- The Weil form `ᴸG = Ĝ ⋊ W` of the L-group, inflated from the Galois form. -/
abbrev L : MatrixLGroup S.W := S.galoisL.weilPullback S.projection.toMonoidHom

/-- The ambient dual group `Ĝ`. -/
abbrev dual : Subgroup (ComplexGL S.L.n) := S.L.dual

/-- Ordinary global endoscopic data for `G`, localized along the given local maps. -/
abbrev Datum := GlobalStandardEndoscopicDatum S.L S.localization

/-- The ordinary group case: the K-group has a single component. -/
def IsOrdinary : Prop := Subsingleton S.G.Index

theorem dual_eq_galois : S.dual = S.galoisL.dual :=
  dual_weilPullback S.galoisL S.projection.toMonoidHom

end Setting

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

/-- A realization of the global datum `D` by an actual quasi-split connected reductive group
`G'` over `F` (with derived subgroup and simply connected cover). The Galois form of the
L-group of `G'` is a closed subgroup of `GL_n(ℂ) × Gal(F̄/F)` with dual group `Ĝ' = D.dual`;
conjugation by the elements of `D.group` over `w ∈ W` induces on `Ĝ'`, up to an inner
automorphism, the action of the Galois form over the projection of `w`. The dual model
identifies the based root datum of `G'` with Galois action with that dual, and the local dual
models do so for the base changes of `G'` to the completions, with the restricted L-groups. -/
structure Realization (D : S.Datum) where
  group : Component F
  quasiSplit : IsQuasiSplit group.G
  galoisGroup : Subgroup (ComplexGL S.L.n × Field.absoluteGaloisGroup F)
  connected : _root_.IsConnected ((fun g : ComplexGL S.L.n => (g, (1 : Field.absoluteGaloisGroup F))) ⁻¹'
    (galoisGroup : Set (ComplexGL S.L.n × Field.absoluteGaloisGroup F)))
  dual_eq : (⟨S.L.n, galoisGroup, connected⟩ : MatrixLGroup _).dual = D.datum.dual
  outer : ∀ x : ComplexGL S.L.n × S.W, x ∈ D.datum.group →
    ∃ g : ComplexGL S.L.n, (g, S.projection x.2) ∈ galoisGroup ∧
    ∃ h : ComplexGL S.L.n, h ∈ D.datum.dual ∧ ∀ y : ComplexGL S.L.n, y ∈ D.datum.dual →
      x.1 * y * x.1⁻¹ = (g * h) * y * (g * h)⁻¹
  dualModel : DualModel F group.G ⟨S.L.n, galoisGroup, connected⟩
  localDualModel : ∀ v, DualModel (AtPlace F v)
    ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj group.G)
    ((⟨S.L.n, galoisGroup, connected⟩ : MatrixLGroup _).weilPullback
      (S.G.localization v).closure.res.toMonoidHom)

namespace Realization

variable {D : S.Datum} (R : Realization D)

/-- The Galois form `ᴸG'` of the L-group of the realizing group. -/
abbrev galoisL : MatrixLGroup (Field.absoluteGaloisGroup F) := ⟨S.L.n, R.galoisGroup, R.connected⟩

/-- The base change of the realizing group to the completion at `v`. -/
abbrev localGroup (v : Place F) : GroupScheme (Spec (CommRingCat.of (AtPlace F v))) :=
  (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj R.group.G

theorem dual_le : R.galoisL.dual ≤ S.dual := by
  rw [R.dual_eq]
  intro g hg
  exact D.datum.le hg

end Realization

end Langlands.Endoscopy.Global

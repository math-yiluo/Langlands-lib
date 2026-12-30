import Langlands.Ngo.Nonstandard.BoundedPointedChart

/-! # A common degree threshold and two pointed cap charts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z v' w' z' g c g' c'
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Hitchin Langlands.AlgebraicGeometry DeltaCodimension

attribute [local instance] finite_weylGroup

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

/-- The data fixed on a curve before varying the twisting line bundle. -/
structure CameralChartData where
  G : GroupScheme (Spec (.of k))
  [affine : IsAffineHom G.X.hom]
  pin : SplitPinning G
  good : GoodCharacteristic k pin.base
  I : Type v
  [finiteI : Finite I]
  M : Type u
  N : Type z
  [characters : AddCommGroup M]
  [cocharacters : AddCommGroup N]
  [freeM : Module.Free ℤ M]
  [finiteM : Module.Finite ℤ M]
  [freeN : Module.Free ℤ N]
  [finiteN : Module.Finite ℤ N]
  R : RootDatum I M N
  [red : R.IsReduced]
  i : RootPairing.Equiv pin.rootDatum R
  Θ : Type w
  [group : Group Θ]
  [finiteΘ : Finite Θ]
  τ : EtaleRightTorsor X.left Θ
  α : Θ →* R.Aut
  preserves : PreservesPinningBase pin i α
  U : ToralTwist X.hom τ α
  δ : ToralDilation k R
  E : U.Dilation δ
  W : U.Weyl
  P : Over X.left
  [finiteP : IsFinite P.hom]
  [etale : Etale P.hom]
  [onto : Surjective P.hom]
  s : τ.F.obj (op P)
  represents : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => τ.F.map t.op s

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto

variable {X} [SmoothOfRelativeDimension 1 X.hom] (H : CameralChartData.{u,v,w,z} X)

private local instance : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom

/-- Choose the representing scheme, mark and pointed open after the twist. -/
structure Marked (D : LineBundle X.left) where
  A : Over (Spec (.of k))
  [lft : LocallyOfFiniteType A.hom]
  [qc : QuasiCompact A.hom]
  e : (schemeYoneda _).obj A ≅ base X (H.E.twistedBase D)
  x : A ⟶ X
  Q : (pointedBase X (H.E.twistedRegular D) (evaluation X e) (H.E.twistedCover D) x).left.Opens

attribute [local instance] Marked.lft Marked.qc

namespace Marked
variable {H} {D : LineBundle X.left} (m : H.Marked D)

/-- The cameral defect, pulled back from the generically regular locus. -/
def defect (y : m.Q.toScheme) : ℕ :=
  let rs := H.E.twistedRegular D
  let π := H.E.twistedCover D
  let a := evaluation X m.e
  let Δ := cameralDelta X rs a (H.W.twistedAction H.E D) π (H.W.twistedAction_invariant H.E D)
    H.P (H.W.deckSections H.s H.represents) (deckCharacterAction H.α)
  deltaAtPoint (regularBase X rs a).left Δ ((m.Q.ι ≫ forgetToRegular X rs a π m.x) y)

/-- The geometric inputs on this particular pointed open. -/
def Realizes {I : Scheme.{u}} (q : I ⟶ m.Q.toScheme) {ℓ : ℕ} [Fact ℓ.Prime]
    (V : ℤ → Heart ℓ I) : Prop :=
  HasPointedPicardData.{u,v,w,z,g,c} H.E D (evaluation X m.e)
    (m.Q.ι ≫ forgetToRegular X (H.E.twistedRegular D) (evaluation X m.e) (H.E.twistedCover D) m.x) q V

end Marked

variable [Finite k] [IsProper X.hom] [GeometricallyConnected X.hom] (hx : StacksIsProjective X.hom)
include hx

/-- A single threshold for one pinned datum, uniform in the choice of mark. -/
theorem threshold (b : ℕ) : ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
    (n : ℤ) < Curve.degree X D → ∀ m : H.Marked D,
    ∃ h : HasDeltaLoci m.Q.toScheme m.defect,
      ∀ (I : Scheme.{u}) (q : I ⟶ m.Q.toScheme), Set.range q.base ⊆ defectAtMost h b →
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : ℤ → Heart ℓ I),
          m.Realizes.{u,v,w,z,g,c} q V → HasStableCapChart.{u,u} V := by
  obtain ⟨n, hn⟩ := boundedPointedChart.{u,v,w,z,g,c} k X hx H.G H.pin H.good H.i H.preserves
    H.U H.E H.W H.P H.s H.represents b
  exact ⟨n, fun D hD hd m => hn D hD hd m.A m.e m.x m.Q⟩

/-- On every domain mapping into the common bounded open, obtain both
stable cap charts from the two sets of pointed realizations. -/
theorem pairedThreshold (H' : CameralChartData.{u,v',w',z'} X) (b b' : ℕ) :
    ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
      (n : ℤ) < Curve.degree X D → ∀ (m : H.Marked D) (m' : H'.Marked D),
      ∃ (h : HasDeltaLoci m.Q.toScheme m.defect) (h' : HasDeltaLoci m'.Q.toScheme m'.defect),
        ∀ (Z : Scheme.{u}) (r : Z ⟶ m.Q.toScheme) (r' : Z ⟶ m'.Q.toScheme)
          (I : Scheme.{u}) (j : I ⟶ Z), Set.range j.base ⊆ commonDefectOpen r r' h h' b b' →
          ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V V' : ℤ → Heart ℓ I),
            m.Realizes.{u,v,w,z,g,c} (j ≫ r) V → m'.Realizes.{u,v',w',z',g',c'} (j ≫ r') V' →
            HasStableCapChart.{u,u} V ∧ HasStableCapChart.{u,u} V' := by
  obtain ⟨n, hn⟩ := threshold.{u,v,w,z,g,c} H hx b
  obtain ⟨n', hn'⟩ := threshold.{u,v',w',z',g',c'} H' hx b'
  refine ⟨max n n', ?_⟩
  intro D hD hd m m'
  obtain ⟨h, left⟩ := hn D hD (lt_of_le_of_lt (by exact_mod_cast le_max_left n n') hd) m
  obtain ⟨h', right⟩ := hn' D hD (lt_of_le_of_lt (by exact_mod_cast le_max_right n n') hd) m'
  refine ⟨h, h', ?_⟩
  intro Z r r' I j hj ℓ _ V V' l t
  obtain ⟨hl, ht⟩ := (commonDefectOpen_iff r r' h h' b b' j).mp hj
  exact ⟨left I _ hl ℓ V l, right I _ ht ℓ V' t⟩

end CameralChartData
end Langlands.Ngo.Nonstandard

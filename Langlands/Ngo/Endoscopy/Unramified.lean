import Langlands.Ngo.Endoscopy.Forms
import Mathlib.RingTheory.LaurentSeries
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.IsSepClosed

/-! Unramified endoscopic data and the associated integral group schemes. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard GroupScheme EtaleRightTorsor
open Langlands.AlgebraicGeometry.FiniteEtale

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] {X X' : Scheme.{u}}
  {D : BasedDatum.{u,u,u}} {x : Spec (.of Ω) ⟶ X}
  {ρG : endoscopicPiOne x →* basedAutomorphisms D.datum D.base}

namespace PointedDatum

/-- A simultaneous realization of a pointed datum by two quasi-split forms. -/
structure Model (d : SchemePointedDatum x D ρG) (f : X ⟶ Spec (.of k)) where
  G : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)
  q : G.Frame x
  monodromy : G.HasMonodromy x q ρG
  lift : d.Realization q
  forms : lift.torsor.Forms f
  quasiSplitG : IsRelativeQuasiSplit forms.ambient.bundle
  quasiSplitH : IsRelativeQuasiSplit forms.endoscopic.bundle

variable (d : SchemePointedDatum x D ρG) (f : X ⟶ Spec (.of k))

/-- Existence from the étale monodromy, induction and pinned descent assertions. -/
theorem nonempty_model [ConnectedSpace X] [IsLocallyNoetherian X]
    (m : MonodromyStatement.{u,u}) (I : InductionStatement.{u,u})
    (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) (P : PinnedFormStatement.{u}) : Nonempty (d.Model f) := by
  obtain ⟨G,q,hq,⟨r⟩⟩ := d.exists_realization m
  obtain ⟨B,hB⟩ := PinnedForm.exists_quasiSplit D f A M H P G
  let F := r.torsor.forms B I A M H
  exact ⟨⟨G,q,hq,r,F,hB,(F.quasiSplit P).2⟩⟩

namespace Model

variable {d f} (L : d.Model f)

/-- The monodromy of the endoscopic model in the frame induced by the lift. -/
theorem endoscopic_monodromy : L.forms.outer.Q.HasMonodromy x
    (L.forms.outer.overH.map.app (op (Over.mk x)) L.lift.p) d.ρH :=
  L.lift.associated_monodromy L.forms.outer

/-- The same finite étale cover splits the two groups and lifts the given point. -/
theorem split_cover [ConnectedSpace X] :
    ∃ (Y : Cover X) (y : Fiber x Y) (e : L.lift.P.F.obj (op Y.obj)),
      Surjective Y.obj.hom ∧ L.lift.P.F.map y.op e = L.lift.p ∧
      Nonempty ((GroupScheme.baseChange (Y.obj.hom ≫ f)).obj (splitGroup D k) ≅
        (GroupScheme.baseChange Y.obj.hom).obj L.forms.ambient.bundle) ∧
      Nonempty ((GroupScheme.baseChange (Y.obj.hom ≫ f)).obj (splitGroup d.H k) ≅
        (GroupScheme.baseChange Y.obj.hom).obj L.forms.endoscopic.bundle) :=
  L.lift.common_cover L.forms

/-- Pullback at a compatible geometric point. -/
def pullback (P : PinnedFormStatement.{u}) (g : X' ⟶ X) (t : Spec (.of Ω) ⟶ X')
    {σ : endoscopicPiOne (t ≫ g) →* basedAutomorphisms D.datum D.base}
    {d : SchemePointedDatum (t ≫ g) D σ} (L : d.Model f) :
    (SchemePointedDatum.pullback _ d g t rfl).Model (g ≫ f) where
  G := L.G.pullback g
  q := L.q
  monodromy := L.monodromy.pullback g t
  lift := L.lift.pullback g t
  forms := L.forms.pullback g
  quasiSplitG := ((L.forms.pullback g).quasiSplit P).1
  quasiSplitH := ((L.forms.pullback g).quasiSplit P).2

end Model
end PointedDatum

namespace Unramified

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

/-- The generic inclusion for a domain with fraction field `K`. -/
abbrev genericMap : Spec (.of K) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- Geometric point over the fraction field. -/
abbrev geometricPoint : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

/-- Geometric generic point on the integral base. -/
abbrev point := geometricPoint K ≫ genericMap R K

/-- The point from the separable closure used for the local datum. -/
abbrev separablePoint : Spec (.of (SeparableClosure K)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))) ≫ genericMap R K

/-- The algebraically closed point is obtained by extending this separably closed point. -/
theorem point_eq :
    point R K =
      Spec.map (CommRingCat.ofHom (algebraMap (SeparableClosure K) (AlgebraicClosure K))) ≫
        separablePoint R K := by
  unfold point geometricPoint separablePoint
  conv_rhs => rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Restriction from the generic point to finite étale covers extending over the base. -/
abbrev restriction : endoscopicPiOne (geometricPoint K) →* endoscopicPiOne (point R K) :=
  fundamentalGroupMap (genericMap R K) _ _ rfl (geometricFiberFinite _) (geometricFiberFinite _)

variable {R K} {σ : endoscopicPiOne (point R K) →* basedAutomorphisms D.datum D.base}
  (d : SchemePointedDatum (point R K) D σ)

/-- The pointed datum on the generic fibre. -/
abbrev generic : SchemePointedDatum (geometricPoint K) D (σ.comp (restriction R K)) :=
  SchemePointedDatum.pullback _ d (genericMap R K) (geometricPoint K) rfl

/-- Loops trivial on integral covers act trivially in every coordinate of the datum. -/
theorem trivial_on_kernel (γ : endoscopicPiOne (geometricPoint K))
    (hγ : γ ∈ (restriction R K).ker) :
    (generic d).ρκ γ = 1 ∧ (σ.comp (restriction R K)) γ = 1 ∧
      (generic d).ρH γ = 1 ∧ (generic d).θ γ = 1 := by
  change (restriction R K) γ = 1 at hγ
  change d.ρκ (restriction R K γ) = 1 ∧ σ (restriction R K γ) = 1 ∧
    d.ρH (restriction R K γ) = 1 ∧ d.θ (restriction R K γ) = 1
  simp only [hγ, map_one, and_self]

/-- The two generic groups are base changes of the specified integral groups. -/
def genericModel {f : Spec (.of R) ⟶ Spec (.of k)} (P : PinnedFormStatement.{u})
    (L : d.Model f) : (generic d).Model (genericMap R K ≫ f) :=
  PointedDatum.Model.pullback P (genericMap R K) (geometricPoint K) L

theorem generic_groups {f : Spec (.of R) ⟶ Spec (.of k)} (P : PinnedFormStatement.{u})
    (L : d.Model f) :
    (genericModel d P L).forms.ambient.bundle =
      (GroupScheme.baseChange (genericMap R K)).obj L.forms.ambient.bundle ∧
    (genericModel d P L).forms.endoscopic.bundle =
      (GroupScheme.baseChange (genericMap R K)).obj L.forms.endoscopic.bundle :=
  ⟨rfl,rfl⟩

/-- Existence over a discrete valuation ring, including complete ones. -/
theorem exists_model [IsDomain R] [IsDiscreteValuationRing R] (f : Spec (.of R) ⟶ Spec (.of k))
    (m : MonodromyStatement.{u,u}) (I : InductionStatement.{u,u})
    (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) (P : PinnedFormStatement.{u}) : Nonempty (d.Model f) :=
  d.nonempty_model f m I A M H P

/-- The disc and punctured disc in equal characteristic. -/
theorem powerSeries_model (k : Type u) [Field k]
    {σ : endoscopicPiOne (point (PowerSeries k) (LaurentSeries k)) →*
      basedAutomorphisms D.datum D.base}
    (d : SchemePointedDatum (point (PowerSeries k) (LaurentSeries k)) D σ)
    (m : MonodromyStatement.{u,u}) (I : InductionStatement.{u,u})
    (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) (P : PinnedFormStatement.{u}) :
    Nonempty (d.Model (Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k))))) :=
  exists_model d _ m I A M H P

end Unramified
end Langlands.Ngo

import Langlands.Geometry.EtaleFrobeniusContractingStalk
import WeilConjectures.TraceFormula.ContractingGraph

/-! # The mate of a trace on a point fibre -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem baseChange_homEquiv_comp {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C}
    {v : B ⥤ D} {u : A ⥤ C}
    (a : L ⊣ R) (b : L' ⊣ R') (e : L ⋙ v ≅ u ⋙ L')
    {K : A} {M : B} (t : L.obj K ⟶ M) :
    u.map (a.homEquiv K M t) ≫
        b.homEquiv (u.obj (R.obj M)) (v.obj M)
          (e.inv.app (R.obj M) ≫ v.map (a.counit.app M)) =
      b.homEquiv (u.obj K) (v.obj M) (e.inv.app K ≫ v.map t) := by
  have hn := e.inv.naturality (a.homEquiv K M t)
  dsimp only [Functor.comp_map] at hn
  rw [← b.homEquiv_naturality_left, ← Category.assoc, hn, Category.assoc, ← v.map_comp,
    ← a.homEquiv_counit, Equiv.symm_apply_apply]

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "U[" f "]" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "HAdj[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f

/-- On a point fibre, the mate of a trace induces the pullback of that trace via the
compact-support base-change and identity comparisons. -/
def PointFibreTraceMateStatement {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (z : RationalPoint Y.base)
    (sq : IsPullback z (𝟙 (point Ω)) g (z ≫ g))
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[g]).obj K ⟶ M) : Prop :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  (U[z]).map ((HAdj[g]).homEquiv K M t) ≫
      pointFibreCounit (ℓ := ℓ) (X := X) (Y := Y) g z sq M =
    (boundedConstructibleLowerShriekId ℓ (point Ω)).inv.app ((U[z]).obj K) ≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).inv.app K ≫
      (U[z ≫ g]).map t

set_option maxHeartbeats 650000 in
/-- The point-fibre trace calculation is the naturality of the two adjunction equivalences. -/
theorem pointFibreTraceMate {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (z : RationalPoint Y.base)
    (sq : IsPullback z (𝟙 (point Ω)) g (z ≫ g))
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[g]).obj K ⟶ M) :
    PointFibreTraceMateStatement (ℓ := ℓ) (X := X) (Y := Y) g z sq t := by
  unfold PointFibreTraceMateStatement pointFibreCounit
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  dsimp only [Functor.id_obj]
  rw [← Category.assoc]
  rw [baseChange_homEquiv_comp (HAdj[g]) (HAdj[𝟙 (point Ω)])
    (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq))]
  rw [Correspondence.boundedConstructibleUpperShriekAdjunction_id_homEquiv_comp]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

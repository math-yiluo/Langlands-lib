import Langlands.Representation.Aubert.Twisted.SignedChart

/-! # Composing functors in connected coordinates with their component operators -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open CategoryTheory
universe u v

namespace Langlands.Aubert.Twisted.IndexTwo

variable {M G N B X Y : Type u} [Group M] [TopologicalSpace M] [Group G] [TopologicalSpace G]
    [Group N] [TopologicalSpace N] [Group B] [TopologicalSpace B] [Group X] [TopologicalSpace X]
    [Group Y] [TopologicalSpace Y] {L : Subgroup M} {H : Subgroup G} {K : Subgroup N}

/-- A full functor in connected coordinates, including its effect on the
operator representing the outside element. -/
structure ChartFunctor (d : IndexTwo L) (D : IndexTwo H) (c : B ≃ₜ* L) (e : X ≃ₜ* H)
    (σ : B ≃ₜ* B) (θ : X ≃ₜ* X) (F : SmoothRep.{0,u,v} ℂ M ⥤ SmoothRep.{0,u,v} ℂ G) (I : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ X) where
  input : ∀ b, c (σ b) = d.conjugation (c b)
  output : ∀ x, e (θ x) = D.conjugation (e x)
  transport : ∀ {A : SmoothRep.{0,u,v} ℂ B}, Transport σ A A → Transport θ (I.obj A) (I.obj A)
  square : ∀ {A A' : SmoothRep.{0,u,v} ℂ B} (S : Transport σ A A) (T : Transport σ A' A') (f : A ⟶ A'),
    (∀ x, T.lin (SmoothRep.hom f x) = SmoothRep.hom f (S.lin x)) →
    ∀ y, (transport T).lin (SmoothRep.hom (I.map f) y) = SmoothRep.hom (I.map f) ((transport S).lin y)
  iso : F ⋙ chartRestriction e ≅ chartRestriction c ⋙ I
  component : ∀ (A : SmoothRep.{0,u,v} ℂ M) (x : (chartRestriction e).obj (F.obj A)),
    (transport (d.chartTransport c σ input A)).lin (SmoothRep.hom (iso.app A).hom x) =
      SmoothRep.hom (iso.app A).hom ((D.chartTransport e θ output (F.obj A)).lin x)

namespace ChartFunctor

variable {d : IndexTwo L} {D : IndexTwo H} {d' : IndexTwo K}
    {c : B ≃ₜ* L} {e : X ≃ₜ* H} {b : Y ≃ₜ* K}
    {σ : B ≃ₜ* B} {θ : X ≃ₜ* X} {τ : Y ≃ₜ* Y}
    {F F' : SmoothRep.{0,u,v} ℂ M ⥤ SmoothRep.{0,u,v} ℂ G} {I I' : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ X}
    {J : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ N} {R : SmoothRep.{0,u,v} ℂ X ⥤ SmoothRep.{0,u,v} ℂ Y}
    (U : ChartFunctor d D c e σ θ F I)

/-- The chart of a composite first changes the coordinates of the outer functor. -/
def comp (V : ChartFunctor D d' e b θ τ J R) : ChartFunctor d d' c b σ τ (F ⋙ J) (I ⋙ R) where
  input := U.input
  output := V.output
  transport S := V.transport (U.transport S)
  square S T f h := V.square _ _ _ (U.square S T f h)
  iso := Functor.isoWhiskerLeft F V.iso ≪≫ Functor.isoWhiskerRight U.iso R
  component A x := by
    let W := D.chartTransport e θ V.input (F.obj A)
    let T := U.transport (d.chartTransport c σ U.input A)
    let y := SmoothRep.hom (V.iso.app (F.obj A)).hom x
    exact (V.square W T (U.iso.app A).hom (U.component A) y).trans
      (congrArg (SmoothRep.hom (R.map (U.iso.app A).hom)) (V.component (F.obj A) x))

/-- The coefficient property on full representations tested after chart restriction. -/
abbrev coefficients (c : B ≃ₜ* L) (P : ObjectProperty (SmoothRep.{0,u,v} ℂ B)) : ObjectProperty (SmoothRep.{0,u,v} ℂ M) :=
  fun A => P ((chartRestriction c).obj A)

variable (V : ChartFunctor d D c e σ θ F' I') (P : ObjectProperty (SmoothRep.{0,u,v} ℂ B))
    (a : P.ι ⋙ I ≅ P.ι ⋙ I')

local notation "W" => coefficients c P

/-- Transfer a connected comparison to the restrictions of the full functors. -/
def comparison : (W).ι ⋙ F ⋙ chartRestriction e ≅ (W).ι ⋙ F' ⋙ chartRestriction e :=
  let C := P.lift ((W).ι ⋙ chartRestriction c) (fun A => A.property)
  Functor.isoWhiskerLeft (W).ι U.iso ≪≫ Functor.isoWhiskerLeft C a ≪≫
    Functor.isoWhiskerLeft (W).ι V.iso.symm

variable (z : ℂ) (h : ∀ (A : P.FullSubcategory) (S : Transport σ A.obj A.obj)
    (y : I.obj A.obj), (V.transport S).lin (SmoothRep.hom (a.app A).hom y) =
      z • SmoothRep.hom (a.app A).hom ((U.transport S).lin y))

private theorem inv_component (A : SmoothRep.{0,u,v} ℂ M) (y : I.obj ((chartRestriction c).obj A)) :
    (F.obj A).representation D.ε (SmoothRep.hom (U.iso.app A).inv y) =
      SmoothRep.hom (U.iso.app A).inv ((U.transport (d.chartTransport c σ U.input A)).lin y) := by
  let j := SmoothRep.equivOfIso (U.iso.app A)
  let S := U.transport (d.chartTransport c σ U.input A)
  change (F.obj A).representation D.ε (j.symm y) = j.symm (S.lin y)
  have hy : S.lin (j (j.symm y)) = j ((F.obj A).representation D.ε (j.symm y)) :=
    U.component A (j.symm y)
  rw [j.apply_symm_apply] at hy
  exact j.injective (hy.symm.trans (j.apply_symm_apply _).symm)

include h in
/-- The two changes of chart contribute no additional component signs. -/
theorem comparison_component (A : (W).FullSubcategory) (x : F.obj A.obj) :
    (F'.obj A.obj).representation D.ε (SmoothRep.hom ((U.comparison V P a).app A).hom x) =
      z • SmoothRep.hom ((U.comparison V P a).app A).hom ((F.obj A.obj).representation D.ε x) := by
  let B₀ : P.FullSubcategory := ⟨_, A.property⟩
  let S := d.chartTransport c σ U.input A.obj
  let y := SmoothRep.hom (U.iso.app A.obj).hom x
  let f := SmoothRep.hom (a.app B₀).hom
  let g := SmoothRep.hom (V.iso.app A.obj).inv
  refine (V.inv_component A.obj (f y)).trans ?_
  refine (congrArg g (h B₀ S y)).trans ?_
  refine (map_smul g z _).trans ?_
  exact congrArg (fun w => z • g (f w)) (U.component A.obj x)

/-- A signed natural comparison on the connected coefficient property gives a
natural comparison on full coefficients, twisted on the target by that sign. -/
def lift (ho : IsOpen (H : Set G)) (hz : z * z = 1)
    (h : ∀ (A : P.FullSubcategory) (S : Transport σ A.obj A.obj)
      (y : I.obj A.obj), (V.transport S).lin (SmoothRep.hom (a.app A).hom y) =
        z • SmoothRep.hom (a.app A).hom ((U.transport S).lin y)) :
    (W).ι ⋙ F ≅ (W).ι ⋙ F' ⋙ D.signTwist z ho :=
  NatIso.ofComponents (fun A => D.signedChartLift z ho e
    (A := F.obj A.obj) (B := F'.obj A.obj) ((U.comparison V P a).app A) hz
    (U.comparison_component V P a z h A)) (fun {A A'} f =>
      D.signedChartLift_natural z ho e hz ((U.comparison V P a).app A)
        (U.comparison_component V P a z h A) ((U.comparison V P a).app A')
        (U.comparison_component V P a z h A') (F.map f.hom) (F'.map f.hom)
        ((U.comparison V P a).hom.naturality f))

end ChartFunctor
end Langlands.Aubert.Twisted.IndexTwo

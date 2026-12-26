import Langlands.GroupScheme.Loop.SpringerClosed
import Langlands.GroupScheme.AssociatedValue
import Langlands.GroupScheme.Loop.DiscExtension
import Langlands.Ngo.Grassmannian.ReductiveIndProjectiveProof

/-! # The extension ideal of a framed torsor -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor FppfTorsor.TwistBaseChange
variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

namespace SpringerDatum

variable (D : SpringerDatum G) (x : Framed G A)

local instance targetAction : ModObj (discGroup G A).X ((Over.pullback (discSpec A).hom).obj D.V) :=
  TwistBaseChange.action (discSpec A).hom G D.V

variable {Z : Over (discSpec A).left}
  (e : (Associated.sections x.P ((Over.pullback (discSpec A).hom).obj D.V)).RepresentableBy Z)

/-- The point on the puncture with the prescribed value in the chosen frame. -/
def puncturedPoint : Over.mk (puncture A).left ⟶ Z :=
  (Associated.eval e x.frame).symm
    ((point (discSpec A).hom D.V _).symm (toUnit _ ≫ D.gamma))

theorem value_puncturedPoint (f : A ⟶ B) :
    Associated.value e (discSpecMap f).left (discSpec B).hom (Over.w (discSpecMap f))
      (x.map f).frame (Framed.punctureMap f ≫ D.puncturedPoint x e) =
        toUnit _ ≫ D.gamma := by
  let h := Over.w (discSpecMap f)
  let W := Over.mk (puncture B).left
  let i := SectionMap.reindex (discSpecMap f).left (discSpec B).hom h W
  have hh : point (discSpec A).hom D.V _
      (Associated.eval e x.frame (D.puncturedPoint x e)) = toUnit _ ≫ D.gamma := by
    unfold puncturedPoint
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Eq.trans (b := i ≫ (Over.map (discSpec A).hom).map (Framed.punctureMap f) ≫
    point (discSpec A).hom D.V _ (Associated.eval e x.frame (D.puncturedPoint x e))) ?_ ?_
  · apply Over.OverMorphism.ext
    erw [Associated.value_left e (discSpecMap f).left (discSpec B).hom h (x.map f).frame]
    erw [Framed.point_frame]
    rw [Associated.eval_comp, Over.comp_left, Category.assoc]
    exact (Category.id_comp _).symm
  · rw [hh, comp_toUnit_assoc, comp_toUnit_assoc]

private theorem cancel_puncture {u v : (discSpec B).left ⟶ (discSpec A).left}
    (h : (puncture B).left ≫ u = (puncture B).left ≫ v) : u = v := by
  let E := CommRingCat.of (PowerSeries A)
  let F := CommRingCat.of (PowerSeries B)
  obtain ⟨u', rfl⟩ := Spec.map_surjective (show Spec F ⟶ Spec E from u)
  obtain ⟨v', rfl⟩ := Spec.map_surjective (show Spec F ⟶ Spec E from v)
  let i := CommRingCat.ofHom (algebraMap (PowerSeries B) (LaurentSeries B))
  change Spec.map i ≫ Spec.map u' = Spec.map i ≫ Spec.map v' at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro d
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := B)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) d

theorem sections_iff_extension (f : A ⟶ B) :
    Nonempty (D.Sections (x.map f)) ↔ DiscExtension (D.puncturedPoint x e).left f := by
  let b := (discSpecMap f).left
  let c := (discSpec B).hom
  let h : b ≫ (discSpec A).hom = c := Over.w (discSpecMap f)
  let W := Over.mk (puncture B).left
  let t : (Over.map b).obj W ⟶ Over.mk b := Over.homMk W.hom rfl
  constructor
  · rintro ⟨s⟩
    obtain ⟨z, hz⟩ := Associated.exists_point e b c h s.val
    have eq : t ≫ z = Framed.punctureMap f ≫ D.puncturedPoint x e := by
      apply (Associated.value e b c h (x.map f).frame).injective
      exact ((hz (x.map f).frame).trans s.property).trans (D.value_puncturedPoint x e f).symm
    exact ⟨z.left, congrArg CommaMorphism.left eq⟩
  · rintro ⟨y, hy⟩
    have hw : y ≫ Z.hom = b := by
      apply cancel_puncture (A := A) (B := B)
      rw [← Category.assoc, hy, Category.assoc, Over.w]
      exact (puncture_naturality f).symm
    let z : Over.mk b ⟶ Z := Over.homMk y hw
    have eq : t ≫ z = Framed.punctureMap f ≫ D.puncturedPoint x e :=
      Over.OverMorphism.ext hy
    obtain ⟨s, hs⟩ := Associated.exists_section e b c h z
    refine ⟨⟨s, (hs (x.map f).frame).trans ?_⟩⟩
    exact (congrArg (Associated.value e b c h (x.map f).frame) eq).trans
      (D.value_puncturedPoint x e f)

theorem closed_fibre [IsAffineHom G.X.hom] [IsAffineHom D.V.hom] :
    IsClosedImmersionOnAffines D.fibre.ι := by
  refine ⟨fun _ _ _ h => Subtype.ext h, ?_⟩
  intro A z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep (show Grassmannian G A from z)
  have : IsAffine (discSpec A).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries A))))
  have : IsAffineHom (discGroup G A).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ (inferInstance : IsAffineHom G.X.hom)
  have : IsAffineHom ((Over.pullback (discSpec A).hom).obj D.V).hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ (inferInstance : IsAffineHom D.V.hom)
  obtain ⟨Z, _, ⟨e⟩⟩ := Associated.affine x.P ((Over.pullback (discSpec A).hom).obj D.V)
  obtain ⟨I, hI⟩ := DiscExtension.affine (D.puncturedPoint x e).left
  refine ⟨I, fun B f => ?_⟩
  rw [← hI, ← D.sections_iff_extension x e, ← D.mem_fibre_iff]
  refine ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨w, hw⟩
  have hw' : w.val = (Quotient.mk _ (x.map f) : Grassmannian G B) := hw
  rw [← hw']
  exact w.property

end SpringerDatum

theorem springerClosed : SpringerClosedStatement.{u} := by
  refine ⟨fun {_ _} _ D _ => D.closed_fibre, ?_⟩
  intro k K _ _ _ _ _ G hG D _
  have := hG.isAffineHom
  have h := (affineImmersionExtendScalars k K D.fibre.ι).1 D.closed_fibre
  obtain ⟨P, hP⟩ := Ngo.reductiveGrassmannianIndProjective k K G hG
  obtain ⟨Q, i, hi, hn, hp, _⟩ := IndSchemePresentation.closedSubfunctorStatement _ h P
  exact ⟨h, P, Q, i, hP, hp hP, hi, hn⟩

end Langlands.GroupScheme.Loop

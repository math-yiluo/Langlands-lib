import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.Torus.DiagonalizablePower
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof

/-! # Cutting out components killed by an integer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ComponentPower
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint IdentityComponent
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u
variable {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (n : ℕ)
local notation "i₀" => finiteTypeIdentityComponentι G.toGrp
local notation "fₙ" => powerHom G.toGrp n
local notation "jₙ" => subgroupIntersectionFst (fₙ) (i₀)

private theorem open_fst : IsOpenImmersion (jₙ).hom.hom.left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (subgroupIntersection_isPullback_scheme (fₙ) (i₀)).flip inferInstance

/-- The inverse image of the neutral group under the power endomorphism. -/
def group : CommGroupScheme (Spec (.of k)) where
  toGrp := subgroupIntersection (fₙ) (i₀)
  comm := by
    have := open_fst G n
    have : Mono (jₙ).hom.hom := Over.mono_of_mono_left _
    exact isCommMonObj_of_mono (jₙ)

/-- Inclusion of the union of components annihilated by `n`. -/
def inclusion : (group G n).toGrp ⟶ G.toGrp := jₙ

instance inclusion_open : IsOpenImmersion (inclusion G n).hom.hom.left := open_fst G n

instance inclusion_closed : IsClosedImmersion (inclusion G n).hom.hom.left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (subgroupIntersection_isPullback_scheme (fₙ) (i₀)).flip inferInstance

instance inclusion_mono : Mono (inclusion G n).hom.hom := Over.mono_of_mono_left _

instance locallyFinite : LocallyOfFiniteType (group G n).X.hom := by
  rw [← Over.w (inclusion G n).hom.hom]
  infer_instance

instance smooth [Smooth G.X.hom] : Smooth (group G n).X.hom := by
  rw [← Over.w (inclusion G n).hom.hom]
  infer_instance

local notation "A" => CommAlgCat.of k (AlgebraicClosure k)

/-- The inclusion on geometric points. -/
def points : geometricPoints k (group G n) →* geometricPoints k G :=
  affinePointsTarget _ (inclusion G n) (A)

theorem points_injective : Function.Injective (points G n) := by
  intro x y h
  exact (cancel_mono (inclusion G n).hom.hom).mp h

theorem points_conjugate (g : Gal(AlgebraicClosure k/k)) (x : geometricPoints k (group G n)) :
    points G n (GaloisPoint.conjugate k _ (group G n).toGrp g x) =
      GaloisPoint.conjugate k _ G.toGrp g (points G n x) :=
  DFunLike.congr_fun (affinePointsTarget_naturality _ (inclusion G n) (CommAlgCat.ofHom g.toAlgHom)).symm x

theorem mem_points (x : geometricPoints k G) :
    x ∈ (points G n).range ↔ componentProjection k G x ^ n = 1 := by
  rw [← map_pow]
  change _ ↔ (QuotientGroup.mk (x ^ n) : componentGroup k G) = 1
  rw [QuotientGroup.eq_one_iff]
  have hp := subgroupIntersection_isPullback (fₙ) (i₀)
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ (subgroupIntersectionSnd (fₙ) (i₀)).hom.hom, ?_⟩
    change (y ≫ _) ≫ (i₀).hom.hom = (y ≫ (jₙ).hom.hom) ^ n
    rw [Category.assoc, ← hp.w, ← Category.assoc, powerHom_points]
  · rintro ⟨y,hy⟩
    have he : x ≫ (fₙ).hom.hom = y ≫ (i₀).hom.hom := (powerHom_points _ n x).trans hy.symm
    exact ⟨hp.lift x y he, hp.lift_fst x y he⟩

/-- Passage to an open and closed subgroup does not change the neutral subgroup. -/
theorem mem_neutral_clopen {H : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType H.X.hom]
    (j : H.toGrp ⟶ G.toGrp) [IsOpenImmersion j.hom.hom.left]
    [IsClosedImmersion j.hom.hom.left] (x : geometricPoints k H) :
    x ∈ (neutralInclusion k H).range ↔
      affinePointsTarget H.toGrp j (A) x ∈ (neutralInclusion k G).range := by
  let i := finiteTypeIdentityComponentι H.toGrp ≫ j
  have : IsOpenImmersion i.hom.hom.left := inferInstanceAs
    (IsOpenImmersion ((finiteTypeIdentityComponentι H.toGrp).hom.hom.left ≫ j.hom.hom.left))
  have : IsClosedImmersion i.hom.hom.left := inferInstanceAs
    (IsClosedImmersion ((finiteTypeIdentityComponentι H.toGrp).hom.hom.left ≫ j.hom.hom.left))
  let e := FiniteType.isoOfIsOpenImmersion G.toGrp i
  have hh : e.hom.hom.hom ≫ (i₀).hom.hom = i.hom.hom :=
    congrArg (fun f => f.hom.hom) (FiniteType.isoOfIsOpenImmersion_hom_finiteTypeIdentityComponentι G.toGrp i)
  have hi : e.inv.hom.hom ≫ i.hom.hom = (i₀).hom.hom :=
    congrArg (fun f => f.hom.hom) (FiniteType.isoOfIsOpenImmersion_inv_comp G.toGrp i)
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨y ≫ e.hom.hom.hom, ?_⟩
    change (y ≫ e.hom.hom.hom) ≫ (i₀).hom.hom = (y ≫ _) ≫ j.hom.hom
    rw [Category.assoc, hh, Category.assoc]
    rfl
  · rintro ⟨y,hy⟩
    refine ⟨y ≫ e.inv.hom.hom, ?_⟩
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    apply (cancel_mono j.hom.hom).mp
    change ((y ≫ e.inv.hom.hom) ≫ (finiteTypeIdentityComponentι H.toGrp).hom.hom) ≫ j.hom.hom = _
    rw [Category.assoc]
    change (y ≫ e.inv.hom.hom) ≫ i.hom.hom = _
    rw [Category.assoc, hi]
    exact hy

theorem mem_neutral (x : geometricPoints k (group G n)) :
    x ∈ (neutralInclusion k (group G n)).range ↔
      points G n x ∈ (neutralInclusion k G).range :=
  mem_neutral_clopen G (inclusion G n) x

end Langlands.Endoscopy.Weighted.ComponentPower

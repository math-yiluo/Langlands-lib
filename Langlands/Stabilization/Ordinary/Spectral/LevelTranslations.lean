import Langlands.TraceFormula.Ordinary.LevelCharacter
import Langlands.TraceFormula.Ordinary.ScalarCenter
import Langlands.Stabilization.Ordinary.Spectral.LevelSlice

/-! Central translations on the ordinary test space at fixed level. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.LevelTranslations

open CentralFibre
attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

/-- Elements in the centre of the full local group satisfying the height condition. -/
def centre : Subgroup L.Domain :=
  (Subgroup.center (PlacesPoints F G L.V)).subgroupOf (localDomain L.V A.Z)

theorem central : centre L ≤ Subgroup.center L.Domain :=
  fun _ hz => Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp hz x.val)

theorem commutes (z : centre L) (x : AdelicGroupPoints F G) :
    Commute (levelInclusion L z.val).val x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (placesDecomposition F G L.V).surjective x
  change Commute (ofPlaces F G L.V z.val.val) (ofPlaces F G L.V a * b.val)
  refine Commute.mul_right ?_ (ofPlaces_commute F G L.V z.val.val b)
  exact (show Commute z.val.val a from
    (Subgroup.mem_center_iff.mp z.property a).symm).map (ofPlaces F G L.V)

private theorem away (z : L.Domain) (x : domain A.Z) :
    awayPart F G L.V (levelInclusion L z * x).val = awayPart F G L.V x.val := by
  apply Subtype.ext
  change (ofPlaces F G L.V (atPlaces F G L.V (ofPlaces F G L.V z.val * x.val)))⁻¹ *
    (ofPlaces F G L.V z.val * x.val) =
    (ofPlaces F G L.V (atPlaces F G L.V x.val))⁻¹ * x.val
  rw [map_mul, atPlaces_ofPlaces, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem extend_translate (z : L.Domain) (f : L.Domain → ℂ) (x : domain A.Z) :
    extend L.V A.Z L.K A.ζ (fun y => f (z * y)) x =
      extend L.V A.Z L.K A.ζ f (levelInclusion L z * x) := by
  rw [extend_apply, extend_apply, away L z x]
  congr 1
  change _ = extendByZero (localDomain L.V A.Z) f
    (atPlaces F G L.V (ofPlaces F G L.V z.val * x.val))
  rw [map_mul, atPlaces_ofPlaces]
  by_cases hx : atPlaces F G L.V x.val ∈ localDomain L.V A.Z
  · rw [extendByZero_of_mem _ hx, extendByZero_of_mem _ (Subgroup.mul_mem _ z.property hx)]
    rfl
  · rw [extendByZero_of_notMem _ hx, extendByZero_of_notMem _
      (mt ((localDomain L.V A.Z).mul_mem_cancel_left z.property).mp hx)]

variable {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)

include hd in
private theorem project_translate (u : normOneSubgroup F G)
    (hu : ∀ x, Commute u.val x) (f : A.D.normOne) (x : domain A.Z) :
    A.project (A.D.translate hd u hu f) x = A.project f (ofNormOne A.Z u * x) := by
  let a := shift A.Z x
  have hx : a.val * x.val ∈ normOneSubgroup F G := shift_mem A.Z x
  have he : a.val * (ofNormOne A.Z u * x).val = u.val * (a.val * x.val) :=
    ((hu a.val).left_comm x.val).symm
  have hx' : a.val * (ofNormOne A.Z u * x).val ∈ normOneSubgroup F G :=
    he.symm ▸ (normOneSubgroup F G).mul_mem u.property hx
  rw [A.project_apply, A.project_apply, project_integral _ _ _ _ _ a hx,
    project_integral _ _ _ _ _ a hx']
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change f.val (u * (k.val * ⟨_, hx⟩)) * _ = f.val (k.val * ⟨_, hx'⟩) * _
  refine congrArg (· * _) (congrArg f.val (Subtype.ext ?_))
  change u.val * (k.val.val * (a.val * x.val)) =
    k.val.val * (a.val * (ofNormOne A.Z u * x).val)
  rw [he, (hu k.val.val).left_comm]

include hd in
theorem lift_translate (z : centre L) (f : L.space) :
    ∃ g : A.D.normOne, A.project g =
      extend L.V A.Z L.K A.ζ (fun y => f.val (z.val * y)) := by
  let t := levelInclusion L z.val
  let a := shift A.Z t
  let u : normOneSubgroup F G := ⟨a.val * t.val, shift_mem A.Z t⟩
  have hu (x : AdelicGroupPoints F G) : Commute u.val x :=
    Commute.mul_left (show Commute a.val x from
      (Subgroup.mem_center_iff.mp (A.central a.property) x).symm) (commutes L z x)
  refine ⟨(A.ζ a : ℂ) • A.D.translate hd u hu (L.lift f), ?_⟩
  rw [map_smul]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, project_translate hd u hu,
    show ofNormOne A.Z u = ofCentral A.Z a * t from rfl, mul_assoc,
    A.project_apply, project_mul, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  rw [← A.project_apply, L.project_lift, L.adelic_apply, extend_translate]

variable [LocallyOfFiniteType G.X.hom] (m : L.Measures)
attribute [local instance] CentralDatum.Level.Measures.haar CentralDatum.Level.Measures.haarZ
  CentralDatum.Level.Measures.rightZ CentralDatum.Level.secondCountableDomain

private theorem lift_local (z : centre L) (f : L.space) :
    ∃ g : C_c(L.Domain, ℂ), CentralLift.project m.dz L.character g = f.val ∧
      CentralLift.project m.dz L.character (CentralLift.translate z g) =
        fun y => f.val (z.val * y) := by
  have := m.lc
  obtain ⟨g, hg⟩ := CentralLift.exists_project L.closed_centre m.dz L.character f.property.1
  refine ⟨g, hg, ?_⟩
  funext y
  rw [← hg]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change g (z.val * (k.val * y)) * _ = g (k.val * (z.val * y)) * _
  rw [(show Commute z.val k.val from
    (Subgroup.mem_center_iff.mp (central L z.property) k.val).symm).left_comm]

def translate (z : centre L) : Module.End ℂ L.space where
  toFun f := ⟨fun y => f.val (z.val * y), by
    have := m.lc
    obtain ⟨g, _, hg⟩ := lift_local L m z f
    refine ⟨?_, lift_translate L hd z f⟩
    rw [← hg]
    exact CentralLift.project_mem L.closed_centre m.dz L.character L.continuous_character _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phase (π : L.Unitary) (z : centre L) : Circle := π.val.centralCharacter (central L) z

theorem trace_translate (z : centre L) (π : L.Unitary) (ht : CentralDatum.Level.Traceable m π)
    (f : L.space) :
    CentralDatum.Level.ordinaryTrace m π ht (translate L hd m z f) =
      (phase L π z : ℂ)⁻¹ * CentralDatum.Level.ordinaryTrace m π ht f := by
  obtain ⟨g, hg, hg'⟩ := lift_local L m z f
  obtain ⟨htg, h⟩ := CentralDatum.Level.ordinaryTrace_eq m π ht f hg
  rw [(CentralDatum.Level.ordinaryTrace_eq m π ht (translate L hd m z f) hg').2, h]
  exact (π.val.character_translate m.dg g (central L) (π.val.has_centralCharacter (central L))
    z htg).2

end Langlands.Stabilization.Ordinary.Spectral.LevelTranslations

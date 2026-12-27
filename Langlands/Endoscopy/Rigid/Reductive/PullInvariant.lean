import Langlands.Endoscopy.Rigid.Reductive.CocenterInvariant
import Langlands.Endoscopy.Rigid.Reductive.RigidRefinement

/-! # Computing the reductive invariant by pullback -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open GroupScheme GroupScheme.AlgebraicFundamentalGroup LocalDuality
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y : ReductiveObject F} {W : UExtension F K}

variable [CharZero F] [IsAlgClosed K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  (hX : X.IsValid K) (hY : Y.IsValid K) (z : ZExtension X.Gbar) (t : ZExtension Y.Gbar)

local notation "qX" => hX.isFppfQuotient
local notation "qY" => hY.isFppfQuotient
local notation "hP" => pull_valid hX qX z
local notation "hQ" => pull_valid hY qY t

/-- Project a rigid class from the pullback of a z-extension. -/
def pullRigid : SchemeRigidH1 W (pullZ qX z) → SchemeRigidH1 W X.z :=
  schemeMap W _ _ (subgroupIntersectionFst X.q z.p) (𝟙 X.Z)
    (by rw [pullZ_fst, Category.id_comp])

/-- A cocenter model for the pullback pair. -/
def pullCocenter : Cocenter (pull hX qX z) :=
  Classical.choice (exists_cocenter hP (hP).isFppfQuotient z.isZExtension.derived_simplyConnected)

/-- The invariant read on the pullback and projected to the original lattice. -/
def pullValue (i : TorusFamily W) (x : SchemeRigidH1 W (pullZ qX z)) : YbarPlusTorRed hX :=
  pullMap hX qX z ((pullCocenter hX z).invariant hP i x)

section Naturality

variable {i : TorusFamily W} (hi : IsKalethaTorusFamily inv W i)
  (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (sq : X.q ≫ b = f ≫ Y.q)
  (g : X.Z ⟶ Y.Z) (hz : X.z ≫ f = g ≫ Y.z)

include hi in
theorem pullValue_map (s : z.H ⟶ t.H) (hs : s ≫ t.p = z.p ≫ b)
    (x : SchemeRigidH1 W (pullZ qX z)) :
    mapPlus hX hY f b sq (pullValue hX z i x).val =
      (pullValue hY t i (schemeMap W (pullZ qX z) (pullZ qY t)
        (pullHom hX hY qX qY f b sq z t s hs) g (pullHom_z hX hY qX qY f b sq z t s hs g hz) x)).val := by
  have e := (pullCocenter hX z).invariant_natural (pullCocenter hY t) hP hQ hi
    (pullHom hX hY qX qY f b sq z t s hs) s g (pullHom_z hX hY qX qY f b sq z t s hs g hz)
    (pullHom_snd hX hY qX qY f b sq z t s hs).symm x
  refine (mapPlus_square (hX := hP) (hY := hX) (hX' := hQ) (hY' := hY)
    (ha := (subgroupIntersection_condition X.q z.p).symm) (hb := sq)
    (hc := (pullHom_snd hX hY qX qY f b sq z t s hs).symm)
    (hd := (subgroupIntersection_condition Y.q t.p).symm) hs.symm
    ((pullCocenter hX z).invariant hP i x).val).trans ?_
  exact congrArg (mapPlus hQ hY (subgroupIntersectionFst Y.q t.p) t.p
    (subgroupIntersection_condition Y.q t.p).symm) e

include hi in
/-- Any two lifts of classes related by a morphism give compatible invariants. -/
theorem pullValue_natural (x : SchemeRigidH1 W (pullZ qX z)) (y : SchemeRigidH1 W (pullZ qY t))
    (he : schemeMap W X.z Y.z f g hz (pullRigid hX z x) = pullRigid hY t y) :
    mapPlus hX hY f b sq (pullValue hX z i x).val = (pullValue hY t i y).val := by
  obtain ⟨w, r, s, hr, hs, v, hv, hv'⟩ := exists_rigid_refinement hX hY qX qY f b sq g hz z t x y he
  have er := pullValue_map hX hX w z hi (𝟙 _) (𝟙 _) (by simp) (𝟙 _) (by simp) r
    (by rw [hr, Category.comp_id]) v
  have es := pullValue_map hX hY w t hi f b sq g hz s hs v
  rw [mapPlus_id, hv] at er
  rw [hv'] at es
  rw [← er, es]

end Naturality

variable (hW : W.IsCanonical inv)

omit [IsAlgClosed K] in
include hW in
/-- Every class can be read on a pullback. -/
theorem exists_pullRigid (x : SchemeRigidH1 W X.z) :
    ∃ (w : ZExtension X.Gbar) (v : SchemeRigidH1 W (pullZ qX w)), pullRigid hX w v = x :=
  lift_pull hX qX hW x

/-- The reductive invariant before passing to abelianization. -/
def rigidInvariant (hW : W.IsCanonical inv) (i : TorusFamily W) (x : SchemeRigidH1 W X.z) :
    YbarPlusTorRed hX :=
  let w := (exists_pullRigid hX hW x).choose
  pullValue hX w i (exists_pullRigid hX hW x).choose_spec.choose

variable {i : TorusFamily W} (hi : IsKalethaTorusFamily inv W i)

include hi in
/-- The computation is independent of the z-extension and the lift. -/
theorem rigidInvariant_pull (x : SchemeRigidH1 W (pullZ qX z)) :
    rigidInvariant hX hW i (pullRigid hX z x) = pullValue hX z i x := by
  let h := exists_pullRigid hX hW (pullRigid hX z x)
  have e := pullValue_natural hX hX h.choose z hi (𝟙 _) (𝟙 _) (by simp) (𝟙 _) (by simp)
    h.choose_spec.choose x ((schemeMap_id _ _).trans h.choose_spec.choose_spec)
  rw [mapPlus_id] at e
  exact Subtype.ext e

include hi in
theorem rigidInvariant_natural (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q) (x : SchemeRigidH1 W X.z) :
    mapPlus hX hY f b sq (rigidInvariant hX hW i x).val =
      (rigidInvariant hY hW i (schemeMap W X.z Y.z f g hz x)).val := by
  obtain ⟨w, v, rfl⟩ := exists_pullRigid hX hW x
  obtain ⟨u, a, ha⟩ := exists_pullRigid hY hW (schemeMap W X.z Y.z f g hz (pullRigid hX w v))
  rw [← ha, rigidInvariant_pull hX w hW hi, rigidInvariant_pull hY u hW hi]
  exact pullValue_natural hX hY w u hi f b sq g hz v a ha.symm

include hi in
theorem rigidInvariant_of_cocenter (C : Cocenter X) (x : SchemeRigidH1 W X.z) :
    rigidInvariant hX hW i x = C.invariant hX i x := by
  obtain ⟨w, v, rfl⟩ := exists_pullRigid hX hW x
  rw [rigidInvariant_pull hX w hW hi]
  exact Subtype.ext ((pullCocenter hX w).invariant_natural C (pull_valid hX qX w) hX hi
    (subgroupIntersectionFst X.q w.p) w.p (𝟙 X.Z) (pullZ_fst qX w |>.trans (Category.id_comp _).symm)
    (subgroupIntersection_condition X.q w.p).symm v)

end Langlands.Endoscopy.Rigid.ReductiveObject

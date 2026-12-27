import Langlands.Endoscopy.Rigid.Reductive.PullInvariant
import Langlands.Endoscopy.Rigid.Reductive.CoverRelation

/-! # The invariant on abelianized rigid cohomology -/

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
  {X : ReductiveObject F} {W : UExtension F K}

variable [CharZero F] [IsAlgClosed K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  (hX : X.IsValid K) (z : ZExtension X.Gbar)

local notation "qX" => hX.isFppfQuotient
local notation "hP" => pull_valid hX qX z

local notation "P" => pull hX qX z
local notation "C" => pullCocenter hX z
local notation "pr" => subgroupIntersectionFst X.q z.p
local notation "𝔸" => CommAlgCat.of F K

/-- The projection from the pullback realizes the comparison of derived covers. -/
theorem pull_cover : ∃ j : X.Gsc ⟶ (P).G,
    Reductive.IsCoverProjection K pr (C).f (X.π ≫ X.d) j := by
  let a : z.Z.toGrp ⟶ subgroupIntersection X.q z.p :=
    pullback.lift 0 z.i (by rw [zero_comp, z.isZExtension.inclusion_comp])
  have hi : a ≫ subgroupIntersectionSnd X.q z.p = z.i := pullback.lift_snd _ _ _
  have hj : a ≫ pr = 0 := pullback.lift_fst _ _ _
  obtain ⟨he, _, hc, -⟩ := quotient_pullback (subgroupIntersection_isPullback X.q z.p).flip
    (subgroupIntersection_isPullback_scheme X.q z.p).flip z.isZExtension.quotient
    z.isZExtension.closed.mono_overHom z.isZExtension.central hi hj
  have := he.2.1
  have hr : IsCentral (kernelι pr) := by
    apply (isCentral_iff_range_le_center _).2
    rw [he.2.2.2]
    exact (isCentral_iff_range_le_center _).1 hc
  exact Reductive.exists_coverProjection (hP).reductive (C).hd (C).sc_source hX.cover hr
    (pull_fst_surjective z) (C).hf

variable (hW : W.IsCanonical inv) {i : TorusFamily W} (hi : IsKalethaTorusFamily inv W i)

include hW in
/-- On a fixed pullback, equal cocenter invariants imply equal abelianized
classes after projection. -/
theorem pull_ab_eq (i : TorusFamily W) (x y : SchemeRigidH1 W (pullZ qX z))
    (he : (C).invariant hP i x = (C).invariant hP i y) :
    AbelianizedH1.mk W X.z (X.π ≫ X.d) (pullRigid hX z x) =
      AbelianizedH1.mk W X.z (X.π ≫ X.d) (pullRigid hX z y) := by
  obtain ⟨j, H⟩ := pull_cover hX z
  have := (C).mono (hP).mono (quotient_zero (hP).isFppfQuotient)
  have hf := quotient_points (K := K) (hP).reductive
    (C).tor.isConnectedReductive_of_fieldSplitting (C).hf
  exact H.ab_eq hW (hP).reductive (hP).central hf
    ((pullZ_fst qX z).trans (Category.id_comp _).symm) x y
    (((C).invariant_eq_iff hP i x y).mp he)

include hi in
/-- Lift the witness of the relation to the same pullback as the first class. -/
theorem rigidInvariant_related
    (a b : RigidCocycle W (X.G.affinePoints 𝔸) (pointSubgroup K X.z))
    (he : AbRelation W X.z (X.π ≫ X.d) a b) :
    rigidInvariant hX hW i (RigidH1.mk W a) = rigidInvariant hX hW i (RigidH1.mk W b) := by
  obtain ⟨w, x, hx⟩ := exists_pullRigid hX hW (RigidH1.mk W a)
  obtain ⟨j, H⟩ := pull_cover hX w
  have h := pull_valid hX qX w
  obtain ⟨y, hy, hxy⟩ := H.lift_relation h.reductive h.central (pull_fst_surjective w)
    ((pullZ_fst qX w).trans (Category.id_comp _).symm) x a b hx he
  change pullRigid hX w y = _ at hy
  rw [← hx, ← hy, rigidInvariant_pull hX w hW hi, rigidInvariant_pull hX w hW hi]
  exact congrArg (pullMap hX qX w) (((pullCocenter hX w).invariant_eq_iff h i x y).mpr hxy.symm)

/-- The invariant on the quotient by Kaletha's relation. -/
def abInvariant (hW : W.IsCanonical inv) {i : TorusFamily W} (hi : IsKalethaTorusFamily inv W i) :
    AbelianizedH1 W X.z (X.π ≫ X.d) → YbarPlusTorRed hX :=
  Quot.lift (rigidInvariant hX hW i) (by
    rintro x y ⟨a, b, rfl, rfl, h⟩
    exact rigidInvariant_related hX hW hi a b h)

theorem abInvariant_mk (x : SchemeRigidH1 W X.z) :
    abInvariant hX hW hi (AbelianizedH1.mk W X.z (X.π ≫ X.d) x) = rigidInvariant hX hW i x := rfl

/-- Lift a given lattice element to a suitable z-extension and realize the lift
by a rigid class through the cocenter. -/
theorem abInvariant_surjective (hinv : IsLocalInvariant F K inv) :
    Function.Surjective (abInvariant hX hW hi) := by
  intro y
  obtain ⟨w, u, rfl⟩ := exists_pullMap hX qX y
  obtain ⟨x, rfl⟩ := (pullCocenter hX w).invariant_surjective (pull_valid hX qX w) hinv hW i u
  refine ⟨AbelianizedH1.mk W X.z (X.π ≫ X.d) (pullRigid hX w x), ?_⟩
  exact rigidInvariant_pull hX w hW hi x

include hW hi in
private theorem ab_eq_along (w : ZExtension X.Gbar) (r : w.H ⟶ z.H) (hr : r ≫ z.p = w.p)
    (v : SchemeRigidH1 W (pullZ qX w)) (x : SchemeRigidH1 W (pullZ qX z))
    (he : pullValue hX w i v = pullValue hX z i x) :
    AbelianizedH1.mk W X.z (X.π ≫ X.d) (pullRigid hX w v) =
      AbelianizedH1.mk W X.z (X.π ≫ X.d) (pullRigid hX z x) := by
  have sq : X.q ≫ 𝟙 _ = 𝟙 _ ≫ X.q := by simp
  have hs : r ≫ z.p = w.p ≫ 𝟙 _ := by rw [hr, Category.comp_id]
  let l := pullHom hX hX qX qX (𝟙 _) (𝟙 _) sq w z r hs
  have hl : pullZ qX w ≫ l = 𝟙 X.Z ≫ pullZ qX z :=
    pullHom_z hX hX qX qX (𝟙 _) (𝟙 _) sq w z r hs (𝟙 X.Z) (by simp)
  let y := schemeMap W (pullZ qX w) (pullZ qX z) l (𝟙 X.Z) hl v
  have hd : pullRigid hX z y = pullRigid hX w v := by
    refine Eq.trans ?_ (schemeMap_id X.z (pullRigid hX w v))
    exact schemeMap_square (pullHom_fst hX hX qX qX (𝟙 _) (𝟙 _) sq w z r hs) v
  rw [← hd]
  apply pull_ab_eq hX z hW i
  apply pullMap_injective hX qX z
  change pullValue hX z i y = pullValue hX z i x
  rw [← he]
  have e := pullValue_map hX hX w z hi (𝟙 _) (𝟙 _) sq (𝟙 _) (by simp) r hs v
  rw [mapPlus_id] at e
  exact Subtype.ext e.symm

/-- Equal invariants admit a common lattice lift. Realize it by a rigid class
and apply the fixed-pullback comparison on each side. -/
theorem abInvariant_injective (hinv : IsLocalInvariant F K inv) :
    Function.Injective (abInvariant hX hW hi) := by
  intro a b
  induction a using Quot.inductionOn with
  | h a =>
  induction b using Quot.inductionOn with
  | h b =>
  intro he
  change rigidInvariant hX hW i a = rigidInvariant hX hW i b at he
  obtain ⟨z₁, x, rfl⟩ := exists_pullRigid hX hW a
  obtain ⟨z₂, y, rfl⟩ := exists_pullRigid hX hW b
  rw [rigidInvariant_pull hX z₁ hW hi, rigidInvariant_pull hX z₂ hW hi] at he
  obtain ⟨w, r, s, u, _, hr, hs, hu, -⟩ := exists_pull_refinement hX hX qX qX
    (𝟙 _) (𝟙 _) (by simp) z₁ z₂
    ((pullCocenter hX z₁).invariant (pull_valid hX qX z₁) i x)
    ((pullCocenter hX z₂).invariant (pull_valid hX qX z₂) i y)
    ((mapPlus_id hX _).trans (congrArg Subtype.val he))
  obtain ⟨v, hv⟩ := (pullCocenter hX w).invariant_surjective (pull_valid hX qX w) hinv hW i u
  have e : pullValue hX w i v = pullValue hX z₁ i x :=
    (congrArg (pullMap hX qX w) hv).trans hu
  rw [Category.comp_id] at hs
  exact (ab_eq_along hX z₁ hW hi w r hr v x e).symm.trans
    (ab_eq_along hX z₂ hW hi w s hs v y (e.trans he))

end Langlands.Endoscopy.Rigid.ReductiveObject

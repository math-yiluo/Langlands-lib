import Langlands.Endoscopy.Rigid.Reductive.PullLattice
import Langlands.GroupScheme.ZExtensionMorphismDominationProof

/-! # Compatible refinement of two lifts in the rigid lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.ZExtensionPullback
open PairingKernel
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

namespace ReductiveLattice

/-- In a square of abelian groups with surjective top arrow, if the vertical map
identifies the kernels of the horizontal maps, compatible pairs lift uniquely. -/
private theorem lift_pair {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (j : E →ₗ[ℤ] A) (i : E →ₗ[ℤ] C) (r : A →ₗ[ℤ] B) (s : A →ₗ[ℤ] C)
    (p : C →ₗ[ℤ] D) (q : B →ₗ[ℤ] D)
    (hr : Function.Surjective r) (hi : Function.Injective i)
    (hj : LinearMap.range j = LinearMap.ker r) (hp : LinearMap.range i = LinearMap.ker p)
    (hs : s.comp j = i) (he : p.comp s = q.comp r) :
    (∀ x y, q x = p y → ∃ m, r m = x ∧ s m = y) ∧
    (∀ m, r m = 0 → s m = 0 → m = 0) := by
  have hs' (a : E) : s (j a) = i a := LinearMap.congr_fun hs a
  constructor
  · intro x y hxy
    obtain ⟨m, rfl⟩ := hr x
    have he' : p (s m) = q (r m) := LinearMap.congr_fun he m
    have hm : y - s m ∈ LinearMap.range i := by
      rw [hp, LinearMap.mem_ker, map_sub, he', hxy, sub_self]
    obtain ⟨a, ha⟩ := hm
    have ha' : r (j a) = 0 := LinearMap.mem_ker.mp (hj ▸ LinearMap.mem_range_self j a)
    exact ⟨m + j a, by rw [map_add, ha', add_zero], by rw [map_add, hs', ha, add_sub_cancel]⟩
  · intro m hm hn
    obtain ⟨a, rfl⟩ := (show m ∈ LinearMap.range j by rw [hj, LinearMap.mem_ker]; exact hm)
    rw [hs'] at hn
    rw [hi (hn.trans (map_zero i).symm), map_zero]

variable {G H : GroupScheme (Spec (CommRingCat.of F))}
  (z : ZExtension G) (t : ZExtension H) (b : G ⟶ H)

/-- The particular z-extension on the fibre product of the two upper groups. -/
def refinement : ZExtension G := by
  have hI : IsInducedTorus (kernelGroup z t) := IsInducedTorus.of_product_iso (Iso.refl _)
    z.isZExtension.induced t.isZExtension.induced
  have : IsAffineHom (group z t b).X.hom := affine z t b
  have hR := IsConnectedReductive.of_torusKernel (inclusion z t b) (inclusion_closed z t b)
    hI.isTorus (quotient z t b) z.isZExtension.target_reductive
  have : Surjective (first z t b).hom.hom.left := (first_fppf z t b).2.1
  have hD := HasSimplyConnectedDerivedGroup.of_centralSurjection hR
    z.isZExtension.source_reductive (first z t b) (first_kernel_central z t b)
    z.isZExtension.derived_simplyConnected
  exact { Z := kernelGroup z t, H := group z t b, i := inclusion z t b, p := projection z t b
          isZExtension := { induced := hI, closed := inclusion_closed z t b
                            central := inclusion_central z t b, quotient := quotient z t b
                            source_reductive := hR, target_reductive := z.isZExtension.target_reductive
                            derived_simplyConnected := hD } }

theorem refinement_reductive : IsConnectedReductive (group z t b) :=
  (refinement z t b).isZExtension.source_reductive

local notation "hZ" => t.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
local notation "hW" => (refinement_reductive z t b)
local notation "hA" => z.isZExtension.source_reductive
local notation "hB" => t.isZExtension.source_reductive
local notation "hH" => t.isZExtension.target_reductive
local notation "R" => (fundamentalGroupMap F K (group z t b) z.H hW hA (first z t b))
local notation "S" => (fundamentalGroupMap F K (group z t b) t.H hW hB (second z t b))
local notation "P" => (fundamentalGroupMap F K t.H H hB hH t.p)
local notation "Q" => (fundamentalGroupMap F K z.H H hA hH (z.p ≫ b))

theorem fundamental_comp_apply {J : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hT : IsConnectedReductive H) (hJ : IsConnectedReductive J)
    (f : G ⟶ H) (g : H ⟶ J) (x : fundamentalGroup F G K hG) :
    fundamentalGroupMap F K H J hT hJ g (fundamentalGroupMap F K G H hG hT f x) =
      fundamentalGroupMap F K G J hG hJ (f ≫ g) x :=
  DFunLike.congr_fun (fundamentalMap_comp (K := K) hG hT hJ f g) x

/-- The algebraic fundamental group of this fibre product is the fibre product
of the two algebraic fundamental groups over the target. -/
theorem refinement_fundamental :
    (∀ x y, Q x = P y → ∃ m, R m = x ∧ S m = y) ∧
    (∀ m, R m = 0 → S m = 0 → m = 0) := by
  let j : t.Z.toGrp ⟶ group z t b :=
    pullback.lift 0 t.i (by rw [zero_comp, t.isZExtension.inclusion_comp])
  have hj : j ≫ first z t b = 0 := pullback.lift_fst _ _ _
  have hi : j ≫ second z t b = t.i := pullback.lift_snd _ _ _
  obtain ⟨he, _, hc, hd⟩ := ReductiveObject.quotient_pullback
    (subgroupIntersection_isPullback (z.p ≫ b) t.p).flip
    (subgroupIntersection_isPullback_scheme (z.p ≫ b) t.p).flip t.isZExtension.quotient
    t.isZExtension.closed.mono_overHom t.isZExtension.central hi hj
  obtain ⟨_, hr, hp⟩ := centralTorusFundamentalExactness F K t.Z t.isZExtension.induced.isTorus
    _ _ hW hA j (first z t b) hd hc he
  obtain ⟨ha, _, hq⟩ := centralTorusFundamentalExactness.zExtension F K t
  apply lift_pair (fundamentalGroupMap F K _ _ hZ hW j) (fundamentalGroupMap F K _ _ hZ hB t.i)
    R S P Q hr ha hp hq
  · apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, fundamental_comp_apply, hi]
  · apply LinearMap.ext
    intro m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, fundamental_comp_apply,
      fundamental_comp_apply, second_comp, projection, Category.assoc]

end ReductiveLattice

namespace ReductiveObject

open ReductiveLattice

variable {X Y : ReductiveObject F} (hX : X.IsValid K) (hY : Y.IsValid K)
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
  (hq' : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Y.z) Y.q)
  (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (sq : X.q ≫ b = f ≫ Y.q)
  (z : ZExtension X.Gbar) (t : ZExtension Y.Gbar)

section Hom

omit [IsSepClosure F K]

variable (s : z.H ⟶ t.H) (hs : s ≫ t.p = z.p ≫ b)

/-- A morphism of the two pullbacks over a compatible pair of maps. -/
def pullHom (sq : X.q ≫ b = f ≫ Y.q) (z : ZExtension X.Gbar) (t : ZExtension Y.Gbar)
    (s : z.H ⟶ t.H) (hs : s ≫ t.p = z.p ≫ b) :
    (pull hX hq z).G ⟶ (pull hY hq' t).G :=
  pullback.lift (subgroupIntersectionFst X.q z.p ≫ f)
    (subgroupIntersectionSnd X.q z.p ≫ s) (by
      rw [Category.assoc, Category.assoc, ← sq, hs, ← Category.assoc,
        subgroupIntersection_condition, Category.assoc])

@[reassoc] theorem pullHom_fst :
    pullHom hX hY hq hq' f b sq z t s hs ≫ subgroupIntersectionFst Y.q t.p =
      subgroupIntersectionFst X.q z.p ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem pullHom_snd :
    pullHom hX hY hq hq' f b sq z t s hs ≫ subgroupIntersectionSnd Y.q t.p =
      subgroupIntersectionSnd X.q z.p ≫ s :=
  pullback.lift_snd _ _ _

theorem pullHom_z (g : X.Z ⟶ Y.Z) (hz : X.z ≫ f = g ≫ Y.z) :
    (pull hX hq z).z ≫ pullHom hX hY hq hq' f b sq z t s hs = g ≫ (pull hY hq' t).z := by
  change pullZ hq z ≫ _ = g ≫ pullZ hq' t
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ subgroupIntersectionFst Y.q t.p = (_ ≫ _) ≫ subgroupIntersectionFst Y.q t.p
    rw [Category.assoc, Category.assoc, pullHom_fst, pullZ_fst, pullZ_fst_assoc, hz]
  · change (_ ≫ _) ≫ subgroupIntersectionSnd Y.q t.p = (_ ≫ _) ≫ subgroupIntersectionSnd Y.q t.p
    rw [Category.assoc, Category.assoc, pullHom_snd, pullZ_snd, pullZ_snd_assoc, zero_comp, comp_zero]

end Hom

variable [IsAlgClosed K]

local notation "hP" => (pull_valid hX hq z)
local notation "hT" => (pull_valid hY hq' t)
local notation "hA" => z.isZExtension.source_reductive
local notation "hB" => t.isZExtension.source_reductive
local notation "A" => (fundamentalGroupMap F K z.H X.Gbar hA hX.reductive_bar z.p)
local notation "B" => (fundamentalGroupMap F K t.H Y.Gbar hB hY.reductive_bar t.p)

/-- One can specify the representative of the image in advance. -/
theorem exists_pull_representative (y : YbarPlusTorRed hP)
    (x : fundamentalGroup F X.Gbar K hX.reductive_bar)
    (he : Submodule.Quotient.mk x = (pullMap hX hq z y).val) :
    ∃ a : fundamentalGroup F z.H K hA, Submodule.Quotient.mk a = y.val ∧ A a = x := by
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hd : A c - x ∈ augmentationImageRed hX :=
    (Submodule.Quotient.eq _).mp ((pullMap_val hX hq z y c hc).symm.trans he.symm)
  rw [← augmentation_map_eq hP hX (subgroupIntersectionFst X.q z.p) z.p
    (subgroupIntersection_condition X.q z.p).symm (pull_fundamental_surjective hX z)] at hd
  obtain ⟨m, hm, hm'⟩ := hd
  refine ⟨c - m, ?_, ?_⟩
  · rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr hm, sub_zero, hc]
  · change A m = A c - x at hm'
    rw [map_sub, hm', sub_sub_cancel]

omit [IsAlgClosed K] in
private theorem normZero_of_pair {U : ReductiveObject F} (hU : U.IsValid K)
    (r : U.Gbar ⟶ X.Gbar) (s : U.Gbar ⟶ Y.Gbar)
    (hker : ∀ n, fundamentalGroupMap F K _ _ hU.reductive_bar hX.reductive_bar r n = 0 →
      fundamentalGroupMap F K _ _ hU.reductive_bar hY.reductive_bar s n = 0 → n = 0)
    (m : fundamentalGroup F U.Gbar K hU.reductive_bar)
    (hx : IsNormZero hX (fundamentalGroupMap F K _ _ hU.reductive_bar hX.reductive_bar r m))
    (hy : IsNormZero hY (fundamentalGroupMap F K _ _ hU.reductive_bar hY.reductive_bar s m)) :
    IsNormZero hU m := by
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨j, hj, hy⟩ := hy
  obtain ⟨k, hk⟩ := exists_level_fixes_fundamental (K := K) hU.reductive_bar
  let l := (i.sup j).sup k
  have hle := Level.le_sup_left (i.sup j) k
  have hil : i ≤ l := ⟨hle.1.trans (Level.le_sup_left i j).1, (Level.le_sup_left i j).2.trans hle.2⟩
  have hjl : j ≤ l := ⟨hle.1.trans (Level.le_sup_right i j).1, (Level.le_sup_right i j).2.trans hle.2⟩
  refine ⟨l, fun σ hσ => hk σ ((Level.le_sup_right (i.sup j) k).1 hσ), ?_⟩
  rw [← levelNorm_apply]
  apply hker
  · change fundamentalMap hU.reductive_bar hX.reductive_bar r _ = 0
    rw [map_levelNorm]
    apply levelNorm_zero_refine _ hil hi
    rw [levelNorm_apply]
    exact hx
  · change fundamentalMap hU.reductive_bar hY.reductive_bar s _ = 0
    rw [map_levelNorm]
    apply levelNorm_zero_refine _ hjl hj
    rw [levelNorm_apply]
    exact hy

/-- Lift compatible classes to a common extension, with simultaneous representatives
for the two original classes. -/
theorem exists_pull_refinement (y : YbarPlusTorRed hP) (y' : YbarPlusTorRed hT)
    (he : mapPlus hX hY f b sq (pullMap hX hq z y).val = (pullMap hY hq' t y').val) :
    ∃ (w : ZExtension X.Gbar) (r : w.H ⟶ z.H) (s : w.H ⟶ t.H)
      (u : YbarPlusTorRed (pull_valid hX hq w))
      (m : fundamentalGroup F w.H K w.isZExtension.source_reductive),
      r ≫ z.p = w.p ∧ s ≫ t.p = w.p ≫ b ∧ pullMap hX hq w u = pullMap hX hq z y ∧
      Submodule.Quotient.mk m = u.val ∧
      Submodule.Quotient.mk (fundamentalGroupMap F K w.H z.H w.isZExtension.source_reductive
        hA r m) = y.val ∧
      Submodule.Quotient.mk (fundamentalGroupMap F K w.H t.H w.isZExtension.source_reductive
        hB s m) = y'.val := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.val
  rw [pullMap_val hX hq z y x hx, mapPlus_mk, fundamental_comp_apply] at he
  obtain ⟨x', hx', he'⟩ := exists_pull_representative hY hq' t y' _ he
  obtain ⟨hl, hk⟩ := refinement_fundamental (K := K) z t b
  obtain ⟨m, hr, hs⟩ := hl x x' he'.symm
  let w := refinement z t b
  have h₁ : Submodule.Quotient.mk (fundamentalGroupMap F K (group z t b) z.H
      (refinement_reductive z t b) hA (first z t b) m) = y.val := by rw [hr, hx]
  have h₂ : Submodule.Quotient.mk (fundamentalGroupMap F K (group z t b) t.H
      (refinement_reductive z t b) hB (second z t b) m) = y'.val := by rw [hs, hx']
  have hn : IsNormZero (pull_valid hX hq w) m :=
    normZero_of_pair hP hT (pull_valid hX hq w) (first z t b) (second z t b) hk m
      ((isNormZero_iff hP).mpr (h₁.symm ▸ y.property))
      ((isNormZero_iff hT).mpr (h₂.symm ▸ y'.property))
  let u : YbarPlusTorRed (pull_valid hX hq w) :=
    ⟨Submodule.Quotient.mk m, (isNormZero_iff _).mp hn⟩
  refine ⟨w, first z t b, second z t b, u, m, rfl, second_comp z t b, ?_, rfl, h₁, h₂⟩
  apply Subtype.ext
  rw [pullMap_val hX hq w u m rfl, pullMap_val hX hq z y x hx, ← hr, fundamental_comp_apply]
  rfl

end ReductiveObject

end Langlands.Endoscopy.Rigid

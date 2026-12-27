import Langlands.Endoscopy.Rigid.Reductive.RegularNorm
import Langlands.Endoscopy.Rigid.Reductive.TorusLattice
import Langlands.Endoscopy.Rigid.ReductiveLattice
import Langlands.Endoscopy.Rigid.ReductivePullback
import Langlands.Geometry.Building.Kottwitz.CentralTorusInertiaInjectivityProof

/-! # The reductive lattice on tori and pullbacks of z-extensions -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup LocalDuality Representation PairingKernel
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

namespace TorusObject.IsValid

open ReductiveLattice

variable {T : TorusObject F} (hT : T.IsValid K)

private theorem bijective_id {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp) : Function.Bijective
      (torusFundamentalMap F K S hS S.toGrp hS.isConnectedReductive_of_fieldSplitting (𝟙 _)) := by
  rw [torusFundamentalMap_id]
  exact (torusFundamental F K S hS).1

/-- Regard a torus lattice class as a reductive lattice class on the same torus. -/
def latticeEquiv : YbarPlusTor (K := K) T.q ≃ₗ[ℤ] YbarPlusTorRed hT.reductiveObject_valid :=
  fromTorusEquiv hT hT.reductiveObject_valid (f := 𝟙 _) (b := 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (bijective_id (K := K) hT.isTorus).2 (bijective_id (K := K) hT.isTorus_bar)

theorem latticeEquiv_val (y : YbarPlusTor (K := K) T.q) (x : Ylat F K T.Sbar)
    (hx : YbarPlus.mk T.q x = y.val) : (hT.latticeEquiv y).val =
      Submodule.Quotient.mk (torusToFundamental F K T.Sbar hT.isTorus_bar x) := by
  rw [← torusFundamentalMap_id]
  exact fromTorusEquiv_val hT hT.reductiveObject_valid (f := 𝟙 _) (b := 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (bijective_id (K := K) hT.isTorus).2 (bijective_id (K := K) hT.isTorus_bar) y x hx

end TorusObject.IsValid

namespace ReductiveObject

variable {X : ReductiveObject F} (hX : X.IsValid K)
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
  (t : ZExtension X.Gbar)

local notation "hZ" => t.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
local notation "hH" => t.isZExtension.source_reductive
local notation "a" => (ReductiveLattice.fundamentalMap (K := K) hZ hH t.i)
local notation "p" => (fundamentalGroupMap F K t.H X.Gbar hH hX.reductive_bar t.p)
local notation "r" => subgroupIntersectionFst X.q t.p
local notation "s" => subgroupIntersectionSnd X.q t.p

private def pullKernel : t.Z.toGrp ⟶ subgroupIntersection X.q t.p :=
  pullback.lift 0 t.i (by rw [zero_comp, t.isZExtension.inclusion_comp])

/-- The projection on the groups before dividing by the centre also induces
a surjection on algebraic fundamental groups. -/
theorem pull_fundamental_surjective : Function.Surjective
    (fundamentalGroupMap F K _ X.G (pull_reductive hX t) hX.reductive r) := by
  have hi : pullKernel t ≫ s = t.i := pullback.lift_snd _ _ _
  have hj : pullKernel t ≫ r = 0 := pullback.lift_fst _ _ _
  obtain ⟨he, _, hc, hd⟩ := quotient_pullback (subgroupIntersection_isPullback X.q t.p).flip
    (subgroupIntersection_isPullback_scheme X.q t.p).flip t.isZExtension.quotient
    t.isZExtension.closed.mono_overHom t.isZExtension.central hi hj
  exact (centralTorusFundamentalExactness F K t.Z t.isZExtension.induced.isTorus _ _
    (pull_reductive hX t) hX.reductive (pullKernel t) r hd hc he).2.1

variable [IsAlgClosed K]

local notation "hP" => (pull_valid hX hq t)

/-- Projection from the rigid object above a z-extension of the quotient. -/
def pullMap : YbarPlusTorRed hP →ₗ[ℤ] YbarPlusTorRed hX :=
  mapTor hP hX r t.p (subgroupIntersection_condition X.q t.p).symm
    (centralTorusFundamentalExactness.zExtension F K t).2.1

theorem pullMap_val (y : YbarPlusTorRed hP) (x : fundamentalGroup F t.H K hH)
    (hx : Submodule.Quotient.mk x = y.val) :
    (pullMap hX hq t y).val = Submodule.Quotient.mk (p x) :=
  congrArg (mapPlus hP hX r t.p (subgroupIntersection_condition X.q t.p).symm) hx.symm

/-- The inclusion of the induced kernel lifts through the upper quotient, so its
augmentation differences already vanish in the upper rigid lattice. -/
theorem kernel_augmentation {z : fundamentalGroup F t.Z.toGrp K hZ}
    (hz : z ∈ Coinvariants.ker (fundamentalGroupGalois F t.Z.toGrp K hZ)) :
    a z ∈ augmentationImageRed hP := by
  suffices Coinvariants.ker (fundamentalGroupGalois F t.Z.toGrp K hZ) ≤
      (augmentationImageRed hP).comap (a).toLinearMap from this hz
  rw [Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨σ, m⟩, rfl⟩
  change a (fundamentalGroupGalois F t.Z.toGrp K hZ σ m - m) ∈ augmentationImageRed hP
  have hi : pullKernel t ≫ s = t.i := pullback.lift_snd _ _ _
  have he : ReductiveLattice.fundamentalMap (K := K) (pull_reductive hX t) hH s
      (ReductiveLattice.fundamentalMap hZ (pull_reductive hX t) (pullKernel t) m) = a m := by
    exact DFunLike.congr_fun ((ReductiveLattice.fundamentalMap_comp (K := K) hZ
      (pull_reductive hX t) hH (pullKernel t) s).trans (by rw [hi])) m
  rw [map_sub, (a).isIntertwining, ← he]
  exact Submodule.subset_span
    ⟨σ, ReductiveLattice.fundamentalMap hZ (pull_reductive hX t) (pullKernel t) m, rfl⟩

/-- A norm-zero element killed by the projection is an augmentation difference
modulo the span, since the kernel has a permutation basis. -/
theorem pull_kernel_mem {x : fundamentalGroup F t.H K hH} (hx : IsNormZero hP x)
    (hp : p x = 0) : x ∈ augmentationImageRed hP := by
  obtain ⟨ha, _, he⟩ := centralTorusFundamentalExactness.zExtension F K t
  obtain ⟨z, rfl⟩ := (show x ∈ LinearMap.range (a).toLinearMap by
    rw [show (a).toLinearMap = fundamentalGroupMap F K t.Z.toGrp t.H hZ hH t.i from rfl,
      he, LinearMap.mem_ker]
    exact hp)
  obtain ⟨i, _, hi⟩ := hx
  obtain ⟨I, b, hb⟩ := Geometry.Building.Kottwitz.IsInducedTorus.exists_permuted_fundamentalGroup_basis
    F K t.Z t.isZExtension.induced
  apply kernel_augmentation hX hq t
  apply ReductiveLattice.mem_coinvariants_ker _ b hb (i := i)
  have hain : Function.Injective a := ha
  apply hain
  rw [ReductiveLattice.map_levelNorm, map_zero, levelNorm_apply]
  exact hi

/-- Each pullback projection is injective on the rigid torsion quotient. -/
theorem pullMap_injective : Function.Injective (pullMap hX hq t) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hp : p x ∈ augmentationImageRed hX := by
    rw [← Submodule.Quotient.mk_eq_zero, ← pullMap_val hX hq t y x hx, hy]
    rfl
  rw [← augmentation_map_eq hP hX r t.p (subgroupIntersection_condition X.q t.p).symm
    (pull_fundamental_surjective hX t)] at hp
  obtain ⟨m, hm, he⟩ := hp
  have hx' : Submodule.Quotient.mk (x - m) = y.val := by
    rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr hm, sub_zero, hx]
  have hn : IsNormZero hP (x - m) := (ReductiveLattice.isNormZero_iff hP).mpr
    (hx'.symm ▸ y.property)
  have hmem := pull_kernel_mem hX hq t hn (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)
  exact Subtype.ext (hx'.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem))

/-- Every rigid lattice class comes from some pullback. -/
theorem exists_pullMap (y : YbarPlusTorRed hX) :
    ∃ (t : ZExtension X.Gbar) (z : YbarPlusTorRed (pull_valid hX hq t)),
      pullMap hX hq t z = y := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hn := (ReductiveLattice.isNormZero_iff hX (x := x)).mpr (hx.symm ▸ y.property)
  obtain ⟨t, m, hm, i, hi, hm'⟩ := ReductiveLattice.exists_zLift hX x hn
  have hzero : IsNormZero (pull_valid hX hq t) m :=
    ⟨i, hi, (levelNorm_apply _ i m).symm.trans hm'⟩
  let z : YbarPlusTorRed (pull_valid hX hq t) :=
    ⟨Submodule.Quotient.mk m, (ReductiveLattice.isNormZero_iff _).mp hzero⟩
  exact ⟨t, z, Subtype.ext ((pullMap_val hX hq t z m rfl).trans
    ((congrArg Submodule.Quotient.mk hm).trans hx))⟩

end ReductiveObject

end Langlands.Endoscopy.Rigid

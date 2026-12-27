import Langlands.Endoscopy.Rigid.Global.OrdinaryNormalization
import Langlands.AbelianScheme.Kernel

/-! # A torus with trivial distinguished subgroup -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois CocharacterData
open _root_.CategoryTheory.CartesianMonoidalCategory Representation
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] (S : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The pair `[1 → S]` with identity quotient. -/
def ordinaryPair : TorusObject F where
  Z := Grp.trivial _
  S := S
  Sbar := S
  z := kernelUnit S.toGrp
  q := 𝟙 S

theorem ordinaryPair_points (K : Type u) [Field K] [Algebra F K] :
    pointSubgroup K (ordinaryPair S).z = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨y, rfl⟩
  have he : y = 1 := toUnit_unique _ _
  rw [he, map_one]
  exact Subgroup.one_mem _

private theorem points_id (K : Type u) [Field K] [Algebra F K]
    (x : affinePoints S.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget S.toGrp (CommGroupScheme.groupHom (𝟙 S)) (CommAlgCat.of F K) x = x := by
  change x ≫ 𝟙 S.toGrp.X = x
  exact Category.comp_id _

theorem ordinaryPair_valid (hS : IsTorus S.toGrp) : IsTorusPair (ordinaryPair S) := by
  intro K _ _ _
  refine ⟨hS, hS, ?_, ?_, fun y => ⟨y, points_id S K y⟩, ?_⟩
  · exact ⟨fun _ _ _ => toUnit_unique _ _⟩
  · change IsFinite (𝟙 (Spec (CommRingCat.of F)))
    infer_instance
  · intro x
    rw [ordinaryPair_points, Subgroup.mem_bot]
    exact congrArg (· = 1) (points_id S K x) |>.to_iff

variable (K : Type u) [Field K] [Algebra F K]

/-- For the identity quotient, the relations are precisely the ordinary
coinvariant relations. -/
theorem augmentationImage_id :
    augmentationImage (K := K) (𝟙 S) = Coinvariants.ker (LocalDuality.torusAction F K S) := by
  unfold augmentationImage Coinvariants.ker
  congr 1
  ext x
  constructor
  · rintro ⟨σ, y, rfl⟩
    exact ⟨(σ, latticeMap (𝟙 S) y), rfl⟩
  · rintro ⟨⟨σ, y⟩, rfl⟩
    exact ⟨σ, y, by rw [KottwitzTransport.lattice_id]⟩

/-- The local lattice comparison whenever the displayed quotient is the identity. -/
def ordinaryPlusEquiv {q : S ⟶ S} (hq : q = 𝟙 S) :
    YbarPlusTor (K := K) q ≃ₗ[ℤ] LocalDuality.TorsionCoinvariants (LocalDuality.torusAction F K S) :=
  torsionEquiv (Submodule.quotEquivOfEq _ _ (hq ▸ augmentationImage_id S K :
    augmentationImage (K := K) q = Coinvariants.ker (LocalDuality.torusAction F K S)))

theorem ordinaryPlusEquiv_mk {q : S ⟶ S} (hq : q = 𝟙 S)
    (y : YbarPlusTor (K := K) q) (lam : Ylat F K S) (hy : YbarPlus.mk q lam = y.val) :
    Coinvariants.mk (LocalDuality.torusAction F K S) lam = (ordinaryPlusEquiv S K hq y).val := by
  change _ = Submodule.quotEquivOfEq _ _ (hq ▸ augmentationImage_id S K :
    augmentationImage (K := K) q = Coinvariants.ker (LocalDuality.torusAction F K S)) y.val
  rw [← hy]
  rfl

variable [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

theorem ordinaryPair_completed_points (hS : IsTorus S.toGrp) :
    pointSubgroup M (completedPair (ordinaryPair S) v).z = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro x hx
  have h := (((ordinaryPair_valid S hS).local v).ker x).mpr hx
  change affinePointsTarget (baseChanged F L S).toGrp
    (CommGroupScheme.groupHom (completionMap v (𝟙 S))) (CommAlgCat.of L M) x = 1 at h
  rw [completionMap, _root_.CategoryTheory.Functor.map_id, points_id] at h
  exact h

theorem ordinaryToRigid_id (x : TorusPlusTor ιF (𝟙 S)) :
    ordinaryToRigid ιF (ordinaryPair S) x = x := by
  have he : torusCoefficientMap (AlgebraicClosure F) (q := 𝟙 S) (p := 𝟙 S) (𝟙 S) (𝟙 S) rfl =
      CocharacterData.Hom.id (torusCoefficients (AlgebraicClosure F) (𝟙 S)) := by
    unfold torusCoefficientMap CocharacterData.Hom.id
    congr 1
    exact LinearMap.ext fun x => KottwitzTransport.lattice_id x
  unfold ordinaryToRigid torusPlusMap
  dsimp only [ordinaryPair]
  rw [he, CocharacterData.Hom.mapTor_id]
  rfl

/-- Cocharacter localization for an ordinary torus, in the local coinvariants. -/
def ordinaryLatticeLocalization (hS : IsTorus S.toGrp) :
    TorusPlusTor ιF (𝟙 S) →ₗ[ℤ] LocalDuality.TorsionCoinvariants
      (LocalDuality.torusAction L M (baseChanged F L S)) :=
  (ordinaryPlusEquiv (baseChanged F L S) M (q := completionMap v (𝟙 S))
    (_root_.CategoryTheory.Functor.map_id _ _)).toLinearMap.comp
      (torusLocalization ιF v (𝟙 S) hS hS)

theorem ordinaryLatticeLocalization_support (hS : IsTorus S.toGrp) (x : TorusPlusTor ιF (𝟙 S)) :
    {w | ordinaryLatticeLocalization S ιF w hS x ≠ 0}.Finite := by
  refine (torusLocalization_support ιF (𝟙 S) hS hS x).subset fun w hw he => hw ?_
  change torusLocalization ιF w (𝟙 S) hS hS x = 0 at he
  rw [ordinaryLatticeLocalization, LinearMap.comp_apply, he, map_zero]

end Langlands.Endoscopy.Rigid.Global

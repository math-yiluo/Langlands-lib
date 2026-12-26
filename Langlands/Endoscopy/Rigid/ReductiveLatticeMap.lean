import Langlands.Endoscopy.Rigid.Abelianized
import Langlands.Endoscopy.Rigid.KottwitzFields
import Langlands.Endoscopy.Rigid.YbarPlusTorNormProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # Maps into the reductive lattice quotient

The maps from torus objects to reductive objects of Kaletha 2016, §4.1, in the
algebraic fundamental group presentation of `Ȳ_{+,tor}`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.ReductiveLattice

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
variable {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The induced map on algebraic fundamental groups, equipped with its Galois equivariance. -/
def fundamentalMap (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (f : G ⟶ H) :
    Representation.IntertwiningMap (fundamentalGroupGalois F G K hG)
      (fundamentalGroupGalois F H K hH) where
  toLinearMap := fundamentalGroupMap F K G H hG hH f
  isIntertwining' σ := LinearMap.ext <|
    (algebraicFundamentalGroupMap F K G H hG hH _ _ f).2.2.1 σ

theorem fundamentalMap_comp (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hJ : IsConnectedReductive J) (f : G ⟶ H) (g : H ⟶ J) :
    (fundamentalMap (K := K) hH hJ g).comp (fundamentalMap hG hH f) =
      fundamentalMap hG hJ (f ≫ g) := by
  apply Representation.IntertwiningMap.ext
  exact (algebraicFundamentalGroupFunctor F K).2 G H J hG hH hJ _ _ _ f g

/-- For a map of tori, the comparison computes the cocharacter map followed by the
whole-torus comparison. -/
theorem fromTorusLattice_torus (hS : IsTorus S.toGrp) (hU : IsTorus U.toGrp) (q : S ⟶ U)
    (x : Ylat F K S) :
    LocalDuality.torusFundamentalMap F K _ hS _ hU.isConnectedReductive_of_fieldSplitting (CommGroupScheme.groupHom q) x =
      LocalDuality.torusToFundamental F K U hU (latticeMap q x) := by
  have h := (LocalDuality.torusFundamental F K S hS).2.2 U.toGrp
    hU.isConnectedReductive_of_fieldSplitting (LocalDuality.wholeTorusChoice F U hU) q x
  rw [show (LocalDuality.wholeTorusChoice F U hU).inclusion = 𝟙 _ from rfl, Category.comp_id] at h
  exact h

theorem fromTorusLattice_comp (hS : IsTorus S.toGrp) (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (f : S.toGrp ⟶ G) (g : G ⟶ H) (x : Ylat F K S) :
    fundamentalMap hG hH g (LocalDuality.torusFundamentalMap F K _ hS _ hG f x) =
      LocalDuality.torusFundamentalMap F K _ hS _ hH (f ≫ g) x :=
  DFunLike.congr_fun (fundamentalMap_comp (K := K) _ hG hH f g)
    (LocalDuality.torusToFundamental F K S hS x)

variable {T : TorusObject F} {X : ReductiveObject F} (hT : T.IsValid K) (hX : X.IsValid K)
variable {f : T.S.toGrp ⟶ X.G} {fbar : T.Sbar.toGrp ⟶ X.Gbar}

/-- The compatibility of `T.q` and `X.q` implies compatibility on cocharacters and
fundamental groups. -/
theorem fromTorusLattice_square (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q)
    (x : Ylat F K T.S) :
    LocalDuality.torusFundamentalMap F K _ hT.isTorus_bar _ hX.reductive_bar fbar (latticeMap T.q x) =
      fundamentalMap hX.reductive hX.reductive_bar X.q
        (LocalDuality.torusFundamentalMap F K _ hT.isTorus _ hX.reductive f x) := by
  rw [fromTorusLattice_comp, ← hq, ← fromTorusLattice_comp hT.isTorus
    hT.isTorus_bar.isConnectedReductive_of_fieldSplitting hX.reductive_bar,
    fromTorusLattice_torus]
  rfl

local notation "p" => (LocalDuality.torusFundamentalMap F K _ hT.isTorus_bar _ hX.reductive_bar fbar)

/-- The lattice map for a morphism of objects carries augmentation differences to
augmentation differences. -/
theorem augmentation_le_comap (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q) :
    augmentationImage (K := K) T.q ≤ (augmentationImageRed hX).comap (p).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, x, rfl⟩
  change p (LocalDuality.torusAction F K T.Sbar σ (latticeMap T.q x) - latticeMap T.q x) ∈
    augmentationImageRed hX
  rw [map_sub, (p).isIntertwining, fromTorusLattice_square hT hX hq]
  exact Submodule.subset_span ⟨σ, LocalDuality.torusFundamentalMap F K _ hT.isTorus _ hX.reductive f x, rfl⟩

/-- The comparison on the full lattice quotients for a morphism from a torus object. -/
def fromTorusQuotient (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q) :
    YbarPlus (K := K) T.q →ₗ[ℤ] YbarPlusRed hX :=
  (augmentationImage T.q).mapQ (augmentationImageRed hX) (p).toLinearMap
    (augmentation_le_comap hT hX hq)

theorem fromTorusQuotient_mk (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q)
    (x : Ylat F K T.Sbar) :
    fromTorusQuotient hT hX hq (YbarPlus.mk T.q x) = Submodule.Quotient.mk (p x) := rfl

/-- There is a finite level acting trivially on the algebraic fundamental group, by
splitting the maximal torus of its chosen presentation. -/
theorem exists_level_fixes_fundamental (hG : IsConnectedReductive G) :
    ∃ j : Level F K, ∀ σ ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)),
      ∀ x, fundamentalGroupGalois F G K hG σ x = x := by
  let a := chosenChoice F G hG
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) (S := a.torus) a.isMaximal.1
  refine ⟨⟨N, 1⟩, fun σ hσ x => ?_⟩
  obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
  exact congrArg (a.projection K) (hN σ hσ ν)

/-- On torus torsion classes the comparison lands in the reductive norm-kernel
submodule. A common level that splits `T.Sbar` and acts trivially on `π₁(Ḡ)`
supplies a norm-zero representative, which stays norm-zero after applying the map. -/
theorem fromTorusQuotient_mem (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q)
    (y : YbarPlusTor (K := K) T.q) : fromTorusQuotient hT hX hq y.val ∈ YbarPlusTorRed hX := by
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) (S := T.Sbar) hT.isTorus_bar
  obtain ⟨j, hj⟩ := exists_level_fixes_fundamental (K := K) hX.reductive_bar
  let l : Level F K := ⟨N, 1⟩
  let i := l.sup j
  obtain ⟨x, hx, hNx⟩ := (ybarPlusTorNorm F K T hT i
    (fun σ hσ => hN σ ((Level.le_sup_left l j).1 hσ))).1 y
  rw [← hx, fromTorusQuotient_mk]
  apply Submodule.subset_span
  refine ⟨p x, ⟨i, (fun σ hσ => hj σ ((Level.le_sup_right l j).1 hσ)), ?_⟩, rfl⟩
  simp only [← (p).isIntertwining, ← map_sum, hNx, map_zero]

/-- The torus-to-reductive comparison on `Ȳ_{+,tor}`. -/
def fromTorus (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q) :
    YbarPlusTor (K := K) T.q →ₗ[ℤ] YbarPlusTorRed hX :=
  ((fromTorusQuotient hT hX hq).comp (Submodule.torsion ℤ (YbarPlus (K := K) T.q)).subtype).codRestrict
    (YbarPlusTorRed hX) (fromTorusQuotient_mem hT hX hq)

theorem fromTorus_val (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q)
    (y : YbarPlusTor (K := K) T.q) (x : Ylat F K T.Sbar) (hx : YbarPlus.mk T.q x = y.val) :
    (fromTorus hT hX hq y).val = Submodule.Quotient.mk (p x) := by
  change fromTorusQuotient hT hX hq y.val = _
  rw [← hx, fromTorusQuotient_mk]

end Langlands.Endoscopy.Rigid.ReductiveLattice

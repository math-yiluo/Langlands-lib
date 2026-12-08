import Langlands.AbelianScheme.IsogenyInverse
import Langlands.AbelianScheme.IsogenyInverseSpecialization
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.FiniteFlatKernelTorsion
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.SpreadingOut

/-! # Rationalization of isogenies over connected bases -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace WithConv
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

universe u

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- Over a local ring the native rank of a finite flat commutative group
scheme annihilates its group of points on any test scheme. -/
theorem points_pow_finrank_of_local {R : Type u} [CommRing R] [IsLocalRing R]
    (G : GroupScheme (Spec (.of R))) [IsCommMonObj G.X] [IsFinite G.X.hom] [Flat G.X.hom]
    (T : Over (Spec (.of R))) (x : T ⟶ G.X) :
    x ^ G.X.hom.finrank (IsLocalRing.closedPoint R) = 1 := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let H := AffineCoordinates.hopfAlgebra G
  let e := AffineCoordinates.hopfSpecIso G
  let Y := (Spec (.of H)).asOver (Spec (.of R))
  let f : Y ⟶ G.X := e.hom.hom.hom
  let g : G.X ⟶ Y := e.inv.hom.hom
  have : IsMonHom f := e.hom.hom.isMonHom_hom
  have hfg : f ≫ g = 𝟙 Y := congrArg (fun m => m.hom.hom) e.hom_inv_id
  have hgf : g ≫ f = 𝟙 G.X := congrArg (fun m => m.hom.hom) e.inv_hom_id
  let : IsIso f := ⟨g, hfg, hgf⟩
  let : IsIso f.left := (Over.forget _).map_isIso f
  have hstruct : f.left ≫ G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap R H)) := Over.w f
  have hfinite : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R H))) := hstruct ▸
    (inferInstance : IsFinite (f.left ≫ G.X.hom))
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap R H))) := hstruct ▸
    (inferInstance : Flat (f.left ≫ G.X.hom))
  let : Module.Finite R H := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff _).mp hfinite)
  let : Module.Flat R H := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hflat)
  let : Module.Free R H := Module.free_of_flat_of_isLocalRing
  have hrank : G.X.hom.finrank (IsLocalRing.closedPoint R) = Module.finrank R H := by
    rw [← Scheme.Hom.finrank_comp_left_of_isIso f.left G.X.hom, hstruct,
      Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  have : Coalgebra.IsCocomm R H := by
    rw [← Langlands.HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm R H]
    show _ * _ = _ * _
    apply (Spec.mapMulEquiv (R := R) (S := H) (T := H ⊗[R] H)).injective
    rw [map_mul, map_mul]
    apply (cancel_mono f).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  have hy : (𝟙 Y) ^ Module.finrank R H = 1 := by
    have hid : 𝟙 Y = Spec.mapMulEquiv (toConv (AlgHom.id R H)) := by
      ext1
      simp [Y, Spec.mapMulEquiv]
    rw [hid, ← map_pow, FiniteFreeHopfConvolutionPower.pow_finrank_eq_one, map_one]
  have hx : x = (x ≫ g) ≫ f := by rw [Category.assoc, hgf, Category.comp_id]
  have hpow : (x ≫ g) ^ Module.finrank R H = 1 := by
    rw [← Category.comp_id (x ≫ g), ← MonObj.comp_pow, hy, MonObj.comp_one]
  rw [hrank, hx, ← MonObj.pow_comp, hpow, MonObj.one_comp]

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]

/-- The native rank at any base point annihilates a finite flat commutative
group scheme over a connected locally Noetherian base. -/
theorem multiplication_finrank_eq_one (G : GroupScheme S)
    [IsCommMonObj G.X] [IsFinite G.X.hom] [Flat G.X.hom] (s : S) :
    multiplication G (G.X.hom.finrank s : ℤ) = 1 := by
  let n := G.X.hom.finrank s
  let f := (multiplication G (n : ℤ)).hom.hom.left
  let g := (1 : G ⟶ G).hom.hom.left
  have hstalk (x : G.X.left) :
      G.X.left.fromSpecStalk x ≫ f = G.X.left.fromSpecStalk x ≫ g := by
    let b := S.fromSpecStalk (G.X.hom x)
    let G' := (Over.pullback b).mapGrp.obj G
    let T := Over.mk (Spec.map (G.X.hom.stalkMap x))
    let t : (Over.map b).obj T ⟶ G.X :=
      Over.homMk (G.X.left.fromSpecStalk x) (Scheme.SpecMap_stalkMap_fromSpecStalk G.X.hom).symm
    let e := baseChangePointsEquiv b G T
    let : IsFinite G'.X.hom := inferInstanceAs (IsFinite (pullback.snd G.X.hom b))
    let : Flat G'.X.hom := inferInstanceAs (Flat (pullback.snd G.X.hom b))
    let z := IsLocalRing.closedPoint (S.presheaf.stalk (G.X.hom x))
    have hrank : G'.X.hom.finrank z = n := by
      change (pullback.snd G.X.hom b).finrank z = n
      rw [Scheme.Hom.finrank_pullback_snd, Scheme.fromSpecStalk_closedPoint]
      exact G.X.hom.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ s
    have h := points_pow_finrank_of_local (R := (S.presheaf.stalk (G.X.hom x))) G' T (e.symm t)
    change (e.symm t) ^ G'.X.hom.finrank z = 1 at h
    rw [hrank] at h
    have ht : t ^ n = 1 := by
      simpa only [map_pow, map_one, MulEquiv.apply_symm_apply] using congrArg e h
    have heq : t ≫ (multiplication G (n : ℤ)).hom.hom = t ≫ (1 : G ⟶ G).hom.hom := by
      rw [points_multiplication, zpow_natCast, ht]
      simp
    exact congrArg (fun u => u.left) heq
  let : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  choose U hU heq using fun x =>
    spread_out_unique_of_isGermInjective' f g (hstalk x)
  have hcover : IsOpenCover U := .mk <| top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  have hfg : f = g := (G.X.left.openCoverOfIsOpenCover U hcover).hom_ext _ _ heq
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact hfg

end Langlands.GroupScheme

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} {A B : AbelianScheme S} (f : A ⟶ B) (hf : IsIsogeny f)

local notation "G" => GroupScheme.kernel (groupHom f)

include hf in
private theorem kernel_finrank_pos (s : S) :
    0 < (GroupScheme.kernel (groupHom f)).X.hom.finrank s := by
  let : IsFinite (G).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.1
  let : Flat (G).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.2.1
  have hsurj : Surjective (G).X.hom := ⟨fun x => ⟨η[(G).X].left x, by
    have h : η[(G).X].left ≫ (G).X.hom = 𝟙 S := Over.w η[(G).X]
    change (η[(G).X].left ≫ (G).X.hom) x = (𝟙 S : S ⟶ S) x
    rw [h]⟩⟩
  exact (Scheme.Hom.one_le_finrank_iff_surjective (G).X.hom).mpr hsurj s

variable [IsLocallyNoetherian S] [ConnectedSpace S]

include hf in
private theorem kernel_multiplication_finrank (s : S) :
    GroupScheme.multiplication (G) ((G).X.hom.finrank s : ℤ) = 1 := by
  let : IsFinite (G).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.1
  let : Flat (G).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.2.1
  exact GroupScheme.multiplication_finrank_eq_one (G) s

/-- Every isogeny over a connected locally Noetherian base is a rational
isomorphism, with forward arrow the rationalization of the given map. -/
def IsIsogeny.rationalIso : Rationalization.of A ≅ Rationalization.of B := by
  let s : S := Classical.arbitrary S
  have hIso : IsIso ((rationalization S).map f) :=
    isogenyInverseStatement_of_commGroupScheme CommGroupScheme.isogenyInverse S A B f hf
      ⟨(G).X.hom.finrank s, Nat.cast_ne_zero.mpr (kernel_finrank_pos f hf s).ne',
        kernel_multiplication_finrank f hf s⟩
  exact @asIso _ _ _ _ ((rationalization S).map f) hIso

@[simp]
theorem IsIsogeny.rationalIso_hom : (hf.rationalIso f).hom = homToHom0 f := rfl

end Langlands.AbelianScheme

import Langlands.Geometry.FormalGroup.FiniteDieudonneOrder
import Langlands.Geometry.FormalGroup.FiniteDieudonneEtale
import Langlands.Geometry.FormalGroup.FiniteDieudonneExact
import Langlands.Geometry.FormalGroup.PrimitivePerfectBaseChangeProof
import Langlands.GroupScheme.CommGroupRelativeFrobenius
import Langlands.GroupScheme.AffineIdentityCotangent
import Langlands.GroupScheme.Cartier.FiniteCartierDualExactnessProof

/-! # The finite contravariant realization by primitive Witt covectors -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.FiniteDieudonneModule
open DieudonneCovectors DieudonneCovectors.CartierDual FiniteDieudonneRealization
open GroupScheme.AffineCoordinates GroupScheme.HomScheme GroupScheme.HomScheme.FiniteSource
  GroupScheme.BorelFieldExtension
attribute [local instance] coordinateCharP

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (h : PrimitiveAffinePointReconstructionStatement p k)

/-- The finite contravariant Dieudonné realization obtained by affine reconstruction. -/
def realization : FiniteDieudonneRealization p k where
  obj := finiteModule p k
  mapHom T U := finiteHomEquiv p k T U (h U)
  map_id T := finiteHomEquiv_id p k T (h T)
  map_comp T U Z := finiteHomEquiv_comp p k T U Z (h U) (h Z)
  essentiallySurjective M := essentiallySurjective M h
  exact_iff _ _ _ := exact_iff h (pairing_of_reconstruction p k h)
  order_eq := order_eq h
  etale_iff T := etale_iff T (h T)

theorem realization_dual : (realization h).CompatibleWithDual := by
  refine ⟨fun T U Z => GroupScheme.Cartier.finiteCartierDualExactness
    (CommRingCat.of k) T.G U.G Z.G,?_⟩
  exact pairing_of_reconstruction p k h

theorem realization_cotangent : (realization h).CompatibleWithCotangent ∧
    FinitePGroupScheme.AffineCotangentComparison p k := by
  obtain ⟨e,he⟩ := GroupScheme.AffineIdentityComparison.affineIdentityCotangent k
  exact ⟨⟨fun T => finiteCotangentEquiv p k T (h T),
    fun T U => finiteCotangentEquiv_pullback p k T U (h T) (h U)⟩,
    ⟨fun T => e T.G,fun T U => he T.G U.G⟩⟩

section Extension
variable {K : Type u} [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
    (h' : PrimitiveAffinePointReconstructionStatement p K)
local notation "W" => WittVector p k
local instance comparisonAlgebra : Algebra W (WittVector p K) :=
  (WittVector.map (algebraMap k K)).toAlgebra

theorem realization_isBaseChange : (realization h).IsBaseChange (realization h')
    (primitiveBaseChangeEquiv p k K) := by
  exact ⟨fun T x => ⟨primitiveBaseChangeEquiv_frobenius p k K T x,
    primitiveBaseChangeEquiv_verschiebung p k K T x⟩, primitiveBaseChangeEquiv_naturality p k K⟩

theorem realization_baseChange : (realization h).CompatibleWithBaseChange (realization h') :=
  ⟨_,realization_isBaseChange h h'⟩

end Extension

private theorem coordEquiv_naturality {k K : Type u} [Field k] [Field K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left]
    (f : H.X.left ⟶ G.X.left) (a : hopfAlgebra G →+* hopfAlgebra H)
    (h : Spec.map (CommRingCat.ofHom a) ≫ (schemeIso G).hom = (schemeIso H).hom ≫ f)
    (x : hopfAlgebra G) :
    a x = coordEquiv H (f.appTop ((coordEquiv G).symm x)) := by
  have h' := congrArg (fun g => Scheme.Hom.appTop g ((coordEquiv G).symm x)) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h'
  rw [coordEquiv_apply, ← h']
  have he : (schemeIso G).hom.appTop ((coordEquiv G).symm x) =
      (Scheme.ΓSpecIso (CommRingCat.of (hopfAlgebra G))).inv x := by
    have he := (coordEquiv G).apply_symm_apply x
    rw [coordEquiv_apply] at he
    exact (Iso.hom_inv_id_apply _ _).symm.trans (congrArg _ he)
  rw [he, specMap_appTop_inv, Iso.inv_hom_id_apply]
  rfl

private theorem coordEquiv_pullback {L : Type u} [Field L]
    {G H : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [IsAffine H.X.left]
    (f : H ⟶ G) (a : hopfAlgebra G) :
    (GroupScheme.AffineHopfMorphism.pullback f).hom a =
      coordEquiv H (f.hom.hom.left.appTop ((coordEquiv G).symm a)) := by
  refine coordEquiv_naturality (G := G) (H := H) f.hom.hom.left
    (GroupScheme.AffineHopfMorphism.pullback f).hom.toAlgHom.toRingHom ?_ a
  let F : GroupScheme (Spec (CommRingCat.of L)) ⥤ Scheme.{u} :=
    Grp.forget (Over (Spec (CommRingCat.of L))) ⋙ Over.forget _
  change F.map ((hopfSpec (CommRingCat.of L)).map (GroupScheme.AffineHopfMorphism.pullback f).op) ≫
    F.map (hopfSpecIso G).hom = F.map (hopfSpecIso H).hom ≫ F.map f
  rw [GroupScheme.AffineHopfMorphism.pullback_map]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]

theorem realization_frobenius : (realization h).CompatibleWithFrobenius := by
  let : Algebra k k := (_root_.frobenius k p).toAlgebra
  let : Algebra (WittVector p k) (WittVector p k) :=
    (WittVector.map (algebraMap k k)).toAlgebra
  let : Module (WittVector p k) (WittVector p k) := Algebra.toModule
  obtain ⟨r,hr,_,hpow⟩ := commGroupRelativeFrobenius p k
  refine ⟨primitiveBaseChangeEquiv p k k,realization_isBaseChange h h,fun T => ?_⟩
  obtain ⟨hc,he⟩ := hr T.G
  refine ⟨hc,r T.G,he,fun x => ?_⟩
  change pullbackCovector p k (G := T.G) (H := (T.baseChange k).G) (r T.G)
    (primitiveBaseChangeEquiv p k k T (1 ⊗ₜ[WittVector p k] x)) =
      DieudonneCovectors.frobenius p k (hopfAlgebra T.G.toGrp) x
  apply Subtype.ext
  apply WittCovector.Full.ext
  intro j
  simp only [pullbackCovector,map_val,WittCovector.Full.map_coeff,
    primitiveBaseChangeEquiv_one_tmul_appTop,
    frobenius_val,WittCovector.Full.frobenius_coeff]
  let a := (coordEquiv T.G.toGrp).symm ((show ofGroupScheme p k T.G from x).val.coeff j)
  refine (coordEquiv_pullback (G := (T.baseChange k).G.toGrp) (H := T.G.toGrp)
    (CommGroupScheme.groupHom (r T.G)) (coordEquiv (T.baseChange k).G.toGrp
      ((pullback.fst T.G.X.hom (specBase k k)).appTop a))).trans ?_
  rw [RingEquiv.symm_apply_apply]
  change coordEquiv T.G.toGrp ((r T.G).toMul.hom.hom.left.appTop
    ((pullback.fst T.G.X.hom (specBase k k)).appTop a)) = _
  rw [hpow,map_pow]; unfold a; rw [RingEquiv.apply_symm_apply]

end Langlands.FiniteDieudonneModule

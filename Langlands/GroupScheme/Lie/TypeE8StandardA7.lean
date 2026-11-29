import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Lie.StandardLeviRootLines
import Langlands.GroupScheme.Reductive.SpecialLinearPinnedModel
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.LinearAlgebra.FiniteCartanExceptionalColumns

/-! # The standard `A₇` Levi inside a split group of type `E₈` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.FiniteCartanMatrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open SpecialLinear.FinSucc

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

local notation "S" => SpecialLinear.groupScheme (Fin (7 + 1)) (CommRingCat.of k)
local notation "T₇" => splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin 7))

/-- Matrix coordinates in the derived standard Levi on the vertices `0, 2, …, 7`.
The group homomorphism and its differential refer to the actual ambient group. -/
structure TypeE8StandardA7 (p : SplitPinning G) (e : p.base.support ≃ Fin 8) where
  hom : S ⟶ G
  closed : IsClosedSubgroup hom
  rootIndex : ∀ i j : Fin 8, i ≠ j → p.rootIndex
  corootMap : cocharacterLattice T₇ →ₗ[ℤ] cocharacterLattice p.torus
  coroot_eq : ∀ i j hij, corootMap (corootChar 7 k i j) = p.rootDatum.coroot (rootIndex i j hij)
  simpleCoroot_eq : ∀ i : Fin 7, corootMap (corootChar 7 k i.castSucc i.succ) =
    p.rootDatum.coroot (e.symm ((1 : Fin 8).succAbove i)).val
  weight : ∀ (i j : Fin 8) (hij : i ≠ j) (x : Additive (lieKernel S k)),
    x ∈ weightSpace (diagonalTorus 7 (CommRingCat.of k)) (rootChar 7 k i j) →
      Lie.targetMapLinear hom k x ∈ weightSpace p.inclusion (p.rootDatum.root (rootIndex i j hij))

variable [LocallyOfFiniteType G.X.hom]

/-- The standard derived Levi omitting vertex one has type `A₇`. In a simply
connected ambient group it has an actual special linear model. -/
theorem SplitPinning.nonempty_typeE8StandardA7 (p : SplitPinning G) (hsc : IsSimplyConnected G)
    (e : p.base.support ≃ Fin 8)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) :
    Nonempty (TypeE8StandardA7 p e) := by
  classical
  let P := p.rootDatum
  let a : Fin 8 → p.rootIndex := fun i => (e.symm i).val
  have hcart (i j : Fin 8) : P.pairing (a i) (a j) = CartanMatrix.E 8 i j := by
    simpa only [a, e.apply_symm_apply] using hE (e.symm i) (e.symm j)
  let ν : cocharacterLattice p.torus := ∑ i, E8_columnMatrix i 1 • P.coroot (a i)
  have hν (v : Fin 8) : P.root' (a v) ν = (if v = 1 then 1 else 0) := by
    change P.toLinearMap (P.root (a v)) ν = _
    have hc := congrFun (congrFun E8_columnMatrix_mul v) 1
    simp only [ν, map_sum, map_smul, RootPairing.root_coroot_eq_pairing, smul_eq_mul, hcart]
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hc
  have hν' (v : p.base.support) : P.root' v.val ν = (if e v = 1 then 1 else 0) := by
    simpa only [a, e.symm_apply_apply] using hν (e v)
  have hνpos (v : p.base.support) : 0 ≤ P.root' v.val ν := by
    rw [hν']
    split <;> decide
  have hz (v : p.base.support) : P.root' v.val ν = 0 ↔ e v ≠ 1 := by
    rw [hν']
    split <;> simp_all
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let M := Dynamic.Affine.centralizerScheme χ
  let j : M ⟶ G := Dynamic.Affine.centralizerHom χ
  have hj := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hjc := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  let : IsAffineHom M.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType M.X.hom := hjc.locallyOfFiniteType
  obtain ⟨D, i, hDa, hDf, hi⟩ := derivedSubgroupRepresentability k M
  let : IsAffineHom D.X.hom := hDa
  let : LocallyOfFiniteType D.X.hom := hDf
  obtain ⟨⟨d, hd, hvertices⟩, hDsc⟩ :=
    p.standardLeviDerivedPinning_with_face ν hνpos j hj i hi
  let f := (Equiv.subtypeEquiv e hz).trans (finSuccAboveEquiv (1 : Fin 8)).symm
  let v := d.vertices.trans f
  have hv (w : d.pinning.base.support) : e (d.vertices w).val = (1 : Fin 8).succAbove (v w) :=
    (congrArg Subtype.val ((finSuccAboveEquiv (1 : Fin 8)).apply_symm_apply
      ((Equiv.subtypeEquiv e hz) (d.vertices w)))).symm
  have hmatrix : ∀ i j : Fin 7,
      CartanMatrix.E 8 ((1 : Fin 8).succAbove i) ((1 : Fin 8).succAbove j) = CartanMatrix.A 7 i j := by
    decide
  have hA (r s : d.pinning.base.support) :
      d.pinning.rootDatum.pairing r.val s.val = CartanMatrix.A 7 (v r) (v s) := by
    rw [d.cartan_eq, hE, hv, hv, hmatrix]
  obtain ⟨F, τ, hτ, hsimple, hcoord⟩ := d.pinning.exists_specialLinearPinnedModel (hDsc hsc) 7 v hA
  choose b hb using hcoord
  let ψ := d.face.coweightMap.comp (cocharacterLattice.congr τ).toIntLinearEquiv.toLinearMap
  let g : S ⟶ G := F.hom ≫ i ≫ j
  have hic : IsClosedSubgroup i := hi.1
  have hg : IsClosedSubgroup g := (hic.comp hjc).iso_comp F
  refine ⟨⟨g, hg, fun r s h => (d.face.indexEquiv (b r s h)).val, ψ, ?_, ?_, ?_⟩⟩
  · intro r s hrs
    change d.face.coweightMap (cocharacterLattice.congr τ (corootChar 7 k r s)) = _
    rw [(hb r s hrs).2, d.face.coroot_eq]
  · intro r
    let w := v.symm r
    have hw : v w = r := v.apply_symm_apply r
    have hae : (d.vertices w).val = e.symm ((1 : Fin 8).succAbove r) := by
      apply e.injective
      rw [hv, hw, e.apply_symm_apply]
    change d.face.coweightMap (cocharacterLattice.congr τ (corootChar 7 k r.castSucc r.succ)) = _
    rw [← hw, (hsimple w).2, d.face.coroot_eq, hvertices, hae, hw]
  · intro r s hrs x hx
    have hh := lieKernelHomLinear_mem_weightSpace_of_transport τ F.hom hτ _ hx
    rw [(hb r s hrs).1] at hh
    have h := d.targetMapLinear_mem_ambient_rootLine hd hj (b r s hrs) hh
    simpa only [g, Lie.targetMapLinear_comp, LinearMap.comp_apply, Category.assoc] using h

/-- The derived `A₇` standard Levi of a simply connected split `E₈` group
admits special linear coordinates compatible with its ambient root lines. -/
def TypeE8StandardA7Statement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → ∀ e : p.base.support ≃ Fin 8,
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      Nonempty (TypeE8StandardA7 p e)

theorem typeE8StandardA7 : TypeE8StandardA7Statement.{u} := by
  intro k _ G _ _ p hsc e hE
  exact p.nonempty_typeE8StandardA7 hsc e hE

end Langlands.GroupScheme

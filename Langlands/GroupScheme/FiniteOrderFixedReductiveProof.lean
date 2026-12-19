import Langlands.GroupScheme.FiniteOrderFixedReductiveStatement
import Langlands.GroupScheme.Torus.FiniteOrderDiagonalizableAction
import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.GroupScheme.AutomorphicAction.AffineFiniteTypeCocycleModelProof
import Langlands.GroupScheme.AutomorphicAction.AffineCocycleQuotient
import Langlands.GroupScheme.Torus.CocycleModelActionRelationSmoothProof
import Langlands.GroupScheme.SmoothActionAffineOrbitProof
import Langlands.GroupScheme.Reductive.AffineHomogeneousQuotientProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.DiagonalizableGeometry
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Fixed points of a finite-order automorphism of a connected reductive group

This file proves `FiniteOrderFixedReductiveStatement`: for a connected reductive group `G` over
a field `k` and an automorphism `α` of `G` with `α ^ m = 1`, `m` invertible in `k`, every closed
subgroup `C` representing the fixed subgroup of `α` is smooth, and its identity component is
connected reductive.

* Smoothness (`smooth_of_finiteOrder`) is the tame-descent criterion
  `Geometry.Building.smooth_of_isFixedPointRepresentation` for the cyclic group `ZMod m` acting
  through the powers of `α` (`FiniteOrderAction.powChar`); its order `m` is a unit in `k`.
* Reductivity is proved over the algebraic closure `K` of `k`, which contains a primitive
  `m`-th root of unity `ζ`. There the module `Torus.FiniteOrderDiagonalizableAction` lets the
  diagonalizable group `D(ZMod m)` of `m`-th roots of unity act on `G_K` through the powers of
  `α`, with the same fixed subgroup (`FiniteOrderAction.rootsAction_fixedSubgroup`). For an
  action of a diagonalizable group the argument of Conrad–Gabber–Prasad, Proposition A.8.12,
  applies (`isConnectedReductive_of_diagonalizableAction`): an affine cocycle model, smoothness
  of its action relation, an affine orbit of the trivial cocycle, and the criterion that a
  smooth closed subgroup with an affine homogeneous quotient has connected reductive identity
  component.
* `endomorphismFixedSubgroup_baseChange` moves the fixed subgroup to `K`;
  `IdentityComponent.baseChangeIso` and `IsConnectedReductive.of_fieldExtension` bring
  reductivity back to `k`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace FiniteOrderFixed

section BaseChange

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {G : GroupScheme S}

/-- The fixed subgroup of an endomorphism commutes with base change. -/
theorem endomorphismFixedSubgroup_baseChange (f : G ⟶ G) :
    endomorphismFixedSubgroup ((GroupScheme.baseChange b).map f) =
      (endomorphismFixedSubgroup f).baseChange b := by
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  rw [SubgroupFunctor.mem_baseChange, mem_endomorphismFixedSubgroup,
    mem_endomorphismFixedSubgroup, ← baseChangePointsEquiv_comp]
  exact (baseChangePointsEquiv b G T).injective.eq_iff.symm

end BaseChange

/-- Over a field in which `m` is invertible, a closed representative of the fixed subgroup of
an automorphism `α` with `α ^ m = 1` of a smooth affine group is smooth. -/
theorem smooth_of_finiteOrder {L : Type u} [Field L] {G C : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (α : Aut G) {m : ℕ} [NeZero m] (hm : (m : L) ≠ 0)
    (hα : α ^ m = 1) (j : C ⟶ G)
    (hrep : (endomorphismFixedSubgroup α.asIso.hom).IsRepresentedBy j)
    (hclosed : IsClosedSubgroup j) : Smooth C.X.hom := by
  let θ : Multiplicative (ULift.{u} (ZMod m)) →* Aut G := FiniteOrderAction.powChar α hα
  have hs : ∀ t, t ∈ Subgroup.zpowers (Multiplicative.ofAdd (ULift.up.{u} (1 : ZMod m))) := by
    intro t
    refine Subgroup.mem_zpowers_iff.mpr ⟨(t.toAdd.down.val : ℤ), ?_⟩
    have e : t.toAdd.down.val • (ULift.up 1 : ULift.{u} (ZMod m)) = t.toAdd := by
      apply ULift.ext
      change t.toAdd.down.val • (1 : ZMod m) = t.toAdd.down
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [zpow_natCast, ← ofAdd_nsmul, e]
    rfl
  have hθ : θ (Multiplicative.ofAdd (ULift.up 1)) = α := by
    change α ^ (1 : ZMod m).val = α
    rw [ZMod.val_one_eq_one_mod, FiniteOrderAction.pow_mod_of_pow_eq_one hα, pow_one]
  have hi : Geometry.Building.IsFixedPointRepresentation θ j :=
    (Geometry.Building.isFixedPointRepresentation_iff_endomorphismFixed θ j hs).mpr
      (by rw [hθ]; exact hrep)
  have hn : IsUnit (Fintype.card (Multiplicative (ULift.{u} (ZMod m))) :
      CommRingCat.of L) := by
    simp only [Fintype.card_multiplicative, Fintype.card_ulift, ZMod.card]
    exact isUnit_iff_ne_zero.mpr hm
  exact Geometry.Building.smooth_of_isFixedPointRepresentation θ hn j hi hclosed

/-- Over a field, the identity component of a smooth closed representative of the fixed
subgroup of an action of a finitely generated diagonalizable group on a connected reductive
group is connected reductive. -/
theorem isConnectedReductive_of_diagonalizableAction {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {Λ : Type u} [AddCommGroup Λ] [AddGroup.FG Λ]
    (a : AutomorphicAction (Diagonalizable.groupScheme (CommRingCat.of K) Λ).toGrp G)
    {C : GroupScheme (Spec (CommRingCat.of K))} (j : C ⟶ G)
    (hrep : a.fixedSubgroup.IsRepresentedBy j) (hclosed : IsClosedSubgroup j)
    [Smooth C.X.hom] [IsAffineHom C.X.hom] :
    IsConnectedReductive (identityComponent C) := by
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨M, hMaff, hMft⟩ :=
    AutomorphicAction.AffineFiniteTypeCocycleModelProof.affineFiniteTypeCocycleModel K
      (Diagonalizable.groupScheme (CommRingCat.of K) Λ).toGrp G a
  let : IsAffineHom M.scheme.hom := hMaff
  let : LocallyOfFiniteType M.scheme.hom := hMft
  have hrel : Smooth M.actionRelation.left :=
    Diagonalizable.cocycleModelActionRelationSmooth K Λ G a M
  obtain ⟨O, p, f, hOaff, _hOft, _hOqc, hfopen, _hfclosed, hp, hs, _hpqc, hf⟩ :=
    SchemeAction.smoothActionAffineOrbit K G M.scheme M.action hrel M.basepoint
  let : IsAffineHom O.hom := hOaff
  let : IsOpenImmersion f.left := hfopen
  let : Mono f := Over.mono_of_mono_left f
  have hf' : p ≫ f = M.orbit := hf
  exact affineHomogeneousQuotientReductive K G hG C j hclosed inferInstance
    (M.affineHomogeneousQuotientOfOrbit j hrep O p f hf' hp hs)
    (M.affineHomogeneousQuotientOfOrbit_isAffineHom j hrep O p f hf' hp hs)

end FiniteOrderFixed

open FiniteOrderFixed in
/-- **Fixed points of a finite-order automorphism** (Prasad–Yu, Theorem 2.1;
Conrad–Gabber–Prasad, Propositions A.8.10(2) and A.8.12). -/
theorem finiteOrderFixedReductive : FiniteOrderFixedReductiveStatement.{u} := by
  intro k _ G hG α m hm hα C j hrep hclosed
  have : NeZero m := ⟨fun h => hm (by simp [h])⟩
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  have hC : Smooth C.X.hom := smooth_of_finiteOrder α hm hα j hrep hclosed
  refine ⟨hC, ?_⟩
  let : Smooth C.X.hom := hC
  let : IsClosedImmersion j.hom.hom.left := hclosed
  let : IsAffineHom C.X.hom := by
    have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  change IsConnectedReductive (identityComponent C)
  let K := AlgebraicClosure k
  have : NeZero (m : k) := ⟨hm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  obtain ⟨hbs, hbf, hbq⟩ := fieldExtension_fpqc k K
  let : Surjective b := hbs
  let : Flat b := hbf
  let : QuasiCompact b := hbq
  have hGK : IsConnectedReductive ((GroupScheme.baseChange b).obj G) :=
    connectedReductiveFieldExtensionStatement k K G hG
  let αK : Aut ((GroupScheme.baseChange b).obj G) := (GroupScheme.baseChange b).mapAut G α
  have hαK : αK ^ m = 1 := by
    change (GroupScheme.baseChange b).mapAut G α ^ m = 1
    rw [← map_pow, hα, map_one]
  have hrepK : (FiniteOrderAction.rootsAction K m hζ αK hαK).fixedSubgroup.IsRepresentedBy
      ((GroupScheme.baseChange b).map j) := by
    rw [FiniteOrderAction.rootsAction_fixedSubgroup]
    change (endomorphismFixedSubgroup ((GroupScheme.baseChange b).map α.asIso.hom)).IsRepresentedBy
      _
    rw [endomorphismFixedSubgroup_baseChange]
    exact hrep.baseChange b
  have hclosedK : IsClosedSubgroup ((GroupScheme.baseChange b).map j) := hclosed.baseChange b
  apply IsConnectedReductive.of_fieldExtension (K := K)
  exact IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso C (algebraMap k K))
    (isConnectedReductive_of_diagonalizableAction hGK
      (FiniteOrderAction.rootsAction K m hζ αK hαK) _ hrepK hclosedK)

end Langlands.GroupScheme

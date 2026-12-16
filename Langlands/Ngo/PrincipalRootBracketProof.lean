import Langlands.Ngo.PrincipalConstruction
import Langlands.GroupScheme.Reductive.SplitRootRankOneRelations
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative

/-! # Opposite root vectors from linked additive parametrizations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "Base" => CommRingCat.of k

namespace LinkedRoots

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme Base 1

/-- The derivative of an equivariant additive map has the given character on every test algebra. -/
theorem tangent_mem {i : T.toGrp ⟶ G} {α : characterLattice T} {x : Ga k ⟶ G}
    (hx : VectorGroup.IsTorusEquivariant i x α) :
    targetMapLinear x k (gaEpsilon k) ∈ weightSpace i α := by
  intro A _ _ t
  have hY := lieKernelMapLinear_val_of_val x (Algebra.ofId Base A) _
    (targetMap_gaEpsilon_val x Base)
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, smul_val_of_val x _ hY, hY]
  have hc : constant G (t ≫ i.hom.hom) =
      ((algSpec Base).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom Base A A)).op ≫ t) ≫
        i.hom.hom := by
    rw [constant, affineMap_apply, Category.assoc]
  rw [hc, rootPoint, hx, rootPoint, VectorGroup.charValue_comp,
    VectorGroup.charValue_affine α (CommAlgCat.of Base A) t, algSpec_map_appTop,
    dualSection, dualSection]
  congr 2
  change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv _ *
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv _ = _
  rw [← map_mul]
  congr 1
  rw [TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

/-- Read the coefficient of the first dual variable in an adjoint action. -/
theorem bracket_of_adjoint [LocallyOfFiniteType G.X.hom]
    (X Y H : Additive (lieKernel G Base))
    (h : adjoint G (DualNumber Base) X.toMul.val
        (lieKernelMapLinear G (Algebra.ofId Base (DualNumber Base)) Y) =
      lieKernelMapLinear G (Algebra.ofId Base (DualNumber Base)) Y +
        (TrivSqZeroExt.inr 1 : DualNumber Base) •
          lieKernelMapLinear G (Algebra.ofId Base (DualNumber Base)) H) :
    ⁅X, Y⁆ = H := by
  let c := finiteCoordinates G
  have he := congrArg (c.equiv (.of Base (DualNumber Base))) h
  have he' := (equiv_adjoint_constant c Y.toMul X.toMul).symm.trans he
  have hs := (c.equiv (.of Base (DualNumber Base))).map_smul
    (TrivSqZeroExt.inr 1 : DualNumber Base)
    (lieKernelMapLinear G (Algebra.ofId Base (DualNumber Base)) H)
  rw [map_add, hs, equiv_lieKernelMapLinear_ofId, equiv_lieKernelMapLinear_ofId] at he'
  apply (c.equiv (.of Base Base)).injective
  rw [← adjointDifferentialLieHom_apply_bracket]
  funext j
  have hj := congrArg (fun w : Fin _ → DualNumber Base => (w j).snd) he'
  change adjointDifferentialFamily c X (c.equiv (.of Base Base) Y) j = _
  simpa [TrivSqZeroExt.snd_mul] using hj

open GeneralLinear.DualNumber in
/-- The multiplicative tangent after extending coefficients and scaling by `a` has value
`1 + a δ`, with `δ` the tangent variable over `A`. -/
theorem scaled_unit {A : Type u} [CommRing A] [Algebra k A] (a : A) :
    let M := (Gm (Spec Base)).toGrp
    let z := lieKernelScale M a (lieKernelMap M (Algebra.ofId Base A) (gmInfinitesimal 1))
    (Gm.pointsEquiv _ (dualTest (R := k) A) z.val).val = 1 + dualSection A a := by
  intro M z
  apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).commRingCatIsoToRingEquiv.injective
  change (Gm.affineUnitsEquiv Base (.of Base (DualNumber A)) z.val : DualNumber A) =
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom (1 +
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv (TrivSqZeroExt.inr a))
  rw [map_add, map_one, Iso.inv_hom_id_apply]
  unfold z
  rw [lieKernelScale_val, lieKernelMap_val]
  let f := CommAlgCat.ofHom (coefficientAlgMap (Algebra.ofId Base A))
  let g := CommAlgCat.ofHom (epsilonScaleAlg (R := Base) a)
  change (Gm.affineUnitsEquiv Base (.of Base (DualNumber A))
    (GroupScheme.affinePointMap M g (GroupScheme.affinePointMap M f
      (gmInfinitesimal (k := k) 1).val)) : DualNumber A) = _
  rw [Gm.affineUnitsEquiv_naturality, Gm.affineUnitsEquiv_naturality, gmInfinitesimal_value]
  change epsilonScaleAlg (R := Base) a (coefficientAlgMap (Algebra.ofId Base A)
    (splitTorus.infinitesimalUnit k 1 : DualNumber k)) = 1 + TrivSqZeroExt.inr a
  apply TrivSqZeroExt.ext <;>
    simp [epsilonScaleAlg, coefficientAlgMap, coefficientMap, splitTorus.infinitesimalUnit]

omit [IsAffineHom G.X.hom] in
/-- For square-zero inputs the two rescaled additive coordinates do not change. -/
theorem conjugation {i : T.toGrp ⟶ G} {ν : cocharacterLattice T} {xp xm : Ga k ⟶ G}
    {Z : Over (Spec Base)} (h : RootCell.RelationOver i ν xp xm Z)
    (a b : Γ(Z.left, ⊤)) (z : Z ⟶ (Gm (Spec Base)).X)
    (ha : a * a = 0) (hb : b * b = 0) (hz : (Gm.pointsEquiv _ Z z).val = 1 + a * b) :
    rootPoint xp Z a * rootPoint xm Z b * (rootPoint xp Z a)⁻¹ =
      rootPoint xm Z b * (z ≫ (CommGroupScheme.groupHom ν ≫ i).hom.hom) := by
  let u := Gm.pointsEquiv _ Z z
  have hx : a = ↑u⁻¹ * a := by
    rw [Units.eq_inv_mul_iff_mul_eq, show (u : Γ(Z.left, ⊤)) = _ from hz, add_mul,
      one_mul, mul_right_comm, ha, zero_mul, add_zero]
  have hy : b = ↑u⁻¹ * b := by
    rw [Units.eq_inv_mul_iff_mul_eq, show (u : Γ(Z.left, ⊤)) = _ from hz, add_mul,
      one_mul, mul_assoc, hb, mul_zero, add_zero]
  let p := VectorGroup.scalarPoint Base Z
  have hc (c : Γ(Z.left, ⊤)) : RootCell.crd (p c) = c := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  have hrel := h (p a) (p b) (p a) (p b) u (by rwa [hc, hc]) (by rwa [hc]) (by rwa [hc])
  rw [mul_inv_eq_iff_eq_mul, Grp.comp_hom_hom]
  unfold RootCell.RelationAt at hrel
  rw [show (Gm.pointsEquiv _ Z).symm u = z from MulEquiv.symm_apply_apply _ _] at hrel
  exact hrel

/-- Two independent dual variables give the tangent of the coroot as the bracket. -/
theorem bracket_eq [LocallyOfFiniteType G.X.hom]
    {i : T.toGrp ⟶ G} {ν : cocharacterLattice T} {xp xm : Ga k ⟶ G}
    (h : ∀ Z : Over (Spec Base), RootCell.RelationOver i ν xp xm Z) :
    ⁅targetMapLinear xp k (gaEpsilon k), targetMapLinear xm k (gaEpsilon k)⁆ =
      cocharacterLieVector (CommGroupScheme.groupHom ν ≫ i) := by
  let A := DualNumber Base
  let ε : A := TrivSqZeroExt.inr 1
  let Z := dualTest (R := k) A
  let θ := Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))
  let a := θ.inv (TrivSqZeroExt.inl ε)
  let b := θ.inv (TrivSqZeroExt.inr (1 : A))
  let M := (Gm (Spec Base)).toGrp
  let z := lieKernelScale M ε (lieKernelMap M (Algebra.ofId Base A) (gmInfinitesimal 1))
  have ha : a * a = 0 := by
    unfold a
    have hε : ε * ε = 0 := TrivSqZeroExt.inr_mul_inr k 1 1
    have hh : (TrivSqZeroExt.inl ε : DualNumber A) * TrivSqZeroExt.inl ε = 0 := by
      apply TrivSqZeroExt.ext <;> simp [hε]
    rw [← map_mul, hh, map_zero]
  have hb : b * b = 0 := by
    unfold b
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hz : (Gm.pointsEquiv _ Z z.val).val = (1 + a * b : Γ(Spec (CommRingCat.of (DualNumber A)), ⊤)) := by
    have hab : a * b = θ.inv (TrivSqZeroExt.inr ε) := by
      unfold a b
      rw [← map_mul]
      congr 1
      rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    rw [hab]
    exact scaled_unit ε
  have hx : constant G (A := A) (targetMapLinear xp k (gaEpsilon k)).toMul.val =
      rootPoint xp Z a := by
    rw [targetMap_gaEpsilon_val, constant, affineMap_apply, comp_rootPoint,
      dualSection, algSpec_map_appTop]
    rfl
  have hy := lieKernelMapLinear_val_of_val xm (Algebra.ofId Base A) _
    (targetMap_gaEpsilon_val xm k)
  apply bracket_of_adjoint
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, toMul_add, Subgroup.coe_mul, lieKernel_smul_toMul,
    lieKernelMapLinear_toMul G _ (cocharacterLieVector _), cocharacterLieVector,
    toMul_ofMul, lieKernelMap_target, lieKernelScale_target, lieKernelTarget_val]
  rw [hx, hy]
  exact conjugation (h Z) a b z.val ha hb hz

end LinkedRoots

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2400000 in
/-- Normalize an opposite vector against each of the given simple root vectors. -/
theorem principalRootBracket : PrincipalRootBracketStatement.{u} := by
  intro k _ G _ p _ a
  have := p.isConnectedReductive.smooth
  obtain ⟨xp, xm, hp, hm, hrel⟩ := p.hasRootRankOneRelations a
  have he := LinkedRoots.tangent_mem hp
  have hf := LinkedRoots.tangent_mem hm
  obtain ⟨c, hc⟩ := (p.pinning.trivialization a).surjective ⟨_, he⟩
  have heq := (p.pinning.trivialization_apply_val a c).symm.trans (congrArg Subtype.val hc)
  have hbr := LinkedRoots.bracket_eq hrel
  refine ⟨_, (weightSpace p.inclusion (-p.rootDatum.root a)).smul_mem c hf, ?_⟩
  rw [lie_smul, ← smul_lie, heq]
  exact hbr

end Langlands.Ngo

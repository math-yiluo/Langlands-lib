import Langlands.Endoscopy.Classical.UnitaryDynamicFlags
import Langlands.GroupScheme.Rational.GeneralLinearStandardBlocksProof
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell

/-! # Regular cocharacters in the signed unitary diagonal -/

noncomputable section
universe u
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Algebra
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SignedUnitary
open Endoscopy.SplitBC (Family Index size)
open Endoscopy.SelfDualBlocks (IsSelfDual)
open QuasiSplitUnitary (scalarMap_fpqc)
open Shimura.AlgebraInvolution.SchemeModel
open MaximalSplitSubgroup (torusCentralizer_le_centralizer_cocharacter range_le_torusCentralizer)

/-- A regular weight with steps of size two, in either parity. -/
def regular (d : ℕ) (i : Fin d) : ℤ := i.rev.val - (i.val : ℤ)

theorem regular_selfDual (d : ℕ) : IsSelfDual (regular d) := by
  intro i
  simp [regular]

theorem regular_strictAnti (d : ℕ) : StrictAnti (regular d) := by
  intro i j hij
  unfold regular
  have := Fin.val_rev i
  have := Fin.val_rev j
  omega

variable {b : Family} {n : ℕ} {F E : Type u} [Field F] [Field E] [Algebra F E]
    [IsQuadraticExtension F E] {κ : Type u} [Fintype κ]
    (v : Module.Basis κ F (Matrix (Index b n) (Index b n) E))
    (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)
local notation "A" => CommRingCat.of F
local notation "B" => CommRingCat.of E
local notation "q" => scalarBaseMap F E
local notation "G₀" => groupScheme v c
local notation "G₁" => baseChangeGroupScheme v c
local notation "φ" => splittingIso v c hc
local notation "J" => Index b n
local notation "D" => GeneralLinear.diagonalTorus J B
local notation "T₀" => splitTorus.commGroupScheme (Spec A) (ULift (Fin n))
local notation "T₁" => splitTorus.commGroupScheme (Spec B) (ULift J)
local notation "i₀" => diagonalTorus v c
local notation "ν" => weight (b := b) (n := n) F (regular (size b n))
local notation "χ" => diagonalCocharacter v c (regular (size b n))
local notation "Z" => Dynamic.centralizer χ

theorem split_regular_centralizer :
    (Z).baseChange q ≤ (SubgroupFunctor.range D).comap (φ).hom := by
  rw [← Dynamic.centralizer_baseChange, Dynamic.centralizer_eq_comap_of_iso _ (φ),
    split_cocharacter v c hc (regular_selfDual _), GeneralLinear.centralizer_diagonalCocharacter]
  intro V g hg
  let x := g ≫ (φ).hom.hom.hom
  have hx : GeneralLinear.IsDiagonalGL (GeneralLinear.pointsEquiv J B V x) := by
    intro a d had
    exact (show x ∈ (GeneralLinear.blockLevi J B (regular (size b n))).carrier V from hg)
      a d ((regular_strictAnti _).injective.ne had)
  change x ∈ (SubgroupFunctor.range D).carrier V
  refine SubgroupFunctor.mem_range.mpr
    ⟨(splitTorus.pointsEquiv (ULift.{u} J) V).symm (GeneralLinear.diagUnits hx), ?_⟩
  apply (GeneralLinear.pointsEquiv J B V).injective
  rw [GeneralLinear.pointsEquiv_diagonalTorus, MulEquiv.apply_symm_apply,
    GeneralLinear.diagonalTorusUnits_diagUnits]

include hc in
/-- The centralizer is commutative on every test, by faithful flat descent. -/
theorem regular_centralizer_commute {U : Over (Spec A)} {x y : U ⟶ (G₀).X}
    (hx : x ∈ (Z).carrier U) (hy : y ∈ (Z).carrier U) : Commute x y := by
  obtain ⟨hs, hf, hq⟩ := scalarMap_fpqc (F := F) (E := E)
  let V := (Over.pullback q).obj U
  let p : (Over.map q).obj V ⟶ U := Over.homMk (pullback.fst U.hom q) pullback.condition
  have : Epi p.left := by
    change Epi (pullback.fst U.hom q)
    exact Flat.epi_of_flat_of_surjective _
  let e := baseChangePointsEquiv q (G₀) V
  have lift (z : U ⟶ (G₀).X) (hz : z ∈ (Z).carrier U) :
      e.symm (p ≫ z) ≫ (φ).hom.hom.hom ∈ (SubgroupFunctor.range D).carrier V := by
    apply split_regular_centralizer v c hc V (x := e.symm (p ≫ z))
    rw [SubgroupFunctor.mem_baseChange]
    change e (e.symm _) ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact (Z).comp_mem p hz
  obtain ⟨tx, htx⟩ := SubgroupFunctor.mem_range.mp (lift x hx)
  obtain ⟨ty, hty⟩ := SubgroupFunctor.mem_range.mp (lift y hy)
  have hxy : e.symm (p ≫ x) * e.symm (p ≫ y) = e.symm (p ≫ y) * e.symm (p ≫ x) := by
    apply (cancel_mono (φ).hom.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, ← htx, ← hty, ← MonObj.mul_comp, ← MonObj.mul_comp,
      mul_comm]
  apply (commute_iff_eq _ _).mpr
  apply Over.OverMorphism.ext
  apply (cancel_epi p.left).mp
  have hp : p ≫ (x * y) = p ≫ (y * x) := by
    rw [MonObj.comp_mul, MonObj.comp_mul]
    exact e.symm.injective (by rw [map_mul, map_mul, hxy])
  exact congrArg (fun f => f.left) hp

theorem regular_centralizer_eq (hc : c ≠ AlgEquiv.refl) : Z = torusCentralizer i₀ := by
  have h := torusCentralizer_le_centralizer_cocharacter (i₀) (ν)
  refine le_antisymm ?_ h
  intro U g hg V p t
  apply regular_centralizer_commute v c hc ((Z).comp_mem p hg)
  exact h V (range_le_torusCentralizer (i₀) V (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))

include hc in
theorem generic_regular [IsAffineHom (G₀).X.hom] : IsGenericCocharacter (i₀) (ν) := by
  have := (isConnectedReductive v c hc).smooth
  exact RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    (isSplitTorus_splitTorus _) (i₀) (ν) (regular_centralizer_eq v c hc)

/-- Every ground-field cocharacter in this centralizer becomes diagonal in the specified
splitting, with no further conjugation. -/
theorem exists_split_weights (coch : (Gm (Spec A)).toGrp ⟶ G₀)
    (hcoch : SubgroupFunctor.range coch ≤ Z) :
    ∃ m : J → ℤ, Dynamic.baseChangeCocharacter q coch ≫ (φ).hom =
      GeneralLinear.diagonalCocharacter J B m := by
  let f := Dynamic.baseChangeCocharacter q coch ≫ (φ).hom
  have h : SubgroupFunctor.range f ≤ SubgroupFunctor.range D := by
    intro V x hx
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have h' := SubgroupFunctor.baseChange_mono q hcoch
    rw [← SubgroupFunctor.range_baseChangeHom] at h'
    have h'' := h'.trans (split_regular_centralizer v c hc)
    change t ≫ (((Gm.baseChangeIso q).inv ≫ (GroupScheme.baseChange q).map coch) ≫
      (φ).hom).hom.hom ∈ _
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact h'' V (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  have hD : (SubgroupFunctor.range D).IsRepresentedBy D :=
    ⟨(GeneralLinear.isClosedSubgroup_diagonalTorus J B).mono_overHom, rfl⟩
  let a : cocharacterLattice T₁ := Additive.ofMul (hD.liftOfLE f h)
  refine ⟨GeneralLinear.cocharacterCoordEquiv J E a, ?_⟩
  rw [← GeneralLinear.cocharacter_comp_diagonalTorus_eq E a]
  exact (hD.liftOfLE_comp f h).symm

end Langlands.GroupScheme.SignedUnitary

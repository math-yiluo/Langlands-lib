import Langlands.Endoscopy.Weighted.TameKummerNorm
import Langlands.Endoscopy.Weighted.TameFrobenius
import Langlands.Endoscopy.Weighted.ArithmeticTorusAssembly
import Langlands.Ngo.Counting.CyclicCocycleProof
import Langlands.Ngo.Counting.TorusComparisonProof

/-! # The unramified cocycle attached to a Kummer point -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open Henniart.Laumon LocalDuality Representation StableOrbit TwistedConjugacy
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
  (B : TameFrame A) (n : TameIndex (ringChar k))

local notation "Ω" => SeparableClosure F

/-- An automorphism fixing the tame field lies in inertia. -/
theorem TameFrame.mem_separableInertia_of_fixes {g : Gal(Ω/F)}
    (hg : ∀ a : B.tameField, g a.val = a.val) : g ∈ separableInertia F := by
  rw [← fixingSubgroup_inertiaFixedField, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  exact hg ⟨y, (le_sup_left : inertiaFixedField F ≤ B.tameField) hy⟩

open scoped Classical in
/-- Galois conjugates of a point with character values `∏_{r ∈ H} φ_χ(r)`:
`χ(σ a) = ∏_{r ∈ H} φ_χ(σ r)`. -/
theorem TameFrame.geometricValue_smul_kummer [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r)
    (σ : Gal(Ω/F)) (χ : geometricCharacters T) :
    (geometricValue χ (σ • a) : Ω) =
      ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n),
        B.kummerFactor n T x χ (σ.restrictNormal (B.kummerField n) * r) := by
  rw [geometricValue_smul, ha, map_prod]
  exact Finset.prod_congr rfl fun r _ => B.kummerFactor_galois n T hE x σ χ r

open scoped Classical in
/-- A point with character values `∏_{r ∈ H} φ_χ(r)` is fixed by inertia. -/
theorem TameFrame.mem_fixedGroup_kummer [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r) :
    a ∈ fixedGroup (separableInertia F) (affinePoints T.toGrp (CommAlgCat.of F Ω)) := by
  change ∀ i : separableInertia F, i • a = a
  intro i
  change i.val • a = a
  apply eq_of_geometricValue (hE.baseChange_fieldTower F (B.kummerField n) Ω T.toGrp)
  intro χ
  apply Units.ext
  rw [B.geometricValue_smul_kummer n T hE x a ha, ha]
  have hi := B.restrictNormal_mem_kummerInertia n i.prop
  refine Finset.prod_equiv (Equiv.mulLeft (i.val.restrictNormal (B.kummerField n)))
    (fun r => ?_) (fun r _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
  exact (Subgroup.mul_mem_cancel_left _ hi).symm

open scoped Classical in
/-- The unramified cocycle attached to the Kummer point. Let `T` be split over `E_n`, let
`x` be a cocharacter of `T_{E_n}` whose class in the Galois coinvariants is torsion, and let
`Fr` be an arithmetic Frobenius lift fixing `ϖ_n`. There are a point `a` with character
values `∏_{r ∈ H} φ_χ(r)` and a locally constant cocycle `z`, trivial on inertia, with
`z(Fr) = a` and `N_{f n}(a) = 1`, whose class is sent by every cup-normalized class map to
the class of `x` in the coinvariants. -/
theorem TameFrame.exists_tameCocycle [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (hx : Coinvariants.mk (torusAction F Ω T)
        (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x) ∈
      Submodule.torsion ℤ (Coinvariants (torusAction F Ω T)))
    {Fr : Gal(Ω/F)}
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F Ω Fr = Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (hroot : Fr (B.root n) = B.root n) :
    ∃ (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
      (z : Cocycle Gal(Ω/F) (affinePoints T.toGrp (CommAlgCat.of F Ω)))
      (hz : IsLocallyConstant z.val),
      (∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
        ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r) ∧
      (∀ i : separableInertia F, z.val i.val = 1) ∧ z.val Fr = a ∧
      frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a
        (orderOf (Fr.restrictNormal (B.kummerField n)) * n.val) = 1 ∧
      ∀ d, IsTorusClassMap F Ω T d →
        (d (lcClass z hz)).toAdd.val = Coinvariants.mk (torusAction F Ω T)
          (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x) := by
  obtain ⟨t, hval, y', hk, hy'⟩ := B.exists_kummerPoint n T hT hE x
  generalize ha_def : affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) t =
    a at hval
  have hsum := fun χ => sum_latticePairing_eq_zero (B.kummerField n) T hE x hx χ
  have hFrL := isFrobeniusLift_of_arithmetic F Fr hFr
  have hnorm := B.frobeniusNorm_eq_one n T hE x hsum a hval hFrL hroot
  have hfix := B.mem_fixedGroup_kummer n T hE x a hval
  have hpos : 0 < orderOf (Fr.restrictNormal (B.kummerField n)) * n.val :=
    Nat.mul_pos (orderOf_pos _) n.prop.1
  have hlc : ∀ b : affinePoints T.toGrp (CommAlgCat.of F Ω),
      IsLocallyConstant (fun g : Gal(Ω/F) => g • b) := by
    have hG := hT.isConnectedReductive_of_fieldSplitting
    have : IsAffineHom T.toGrp.X.hom := hG.isAffineHom
    have : Smooth T.toGrp.X.hom := hG.smooth
    exact pointOrbit_locallyConstant F Ω T.toGrp
  obtain ⟨z, ⟨hz, hzi, hzF⟩, -⟩ :=
    (cyclicCocycle Gal(Ω/F) (separableInertia F) Fr hFrL _ hlc).2 a hfix _ hpos hnorm
  obtain ⟨-, hcls⟩ := ArithmeticComparison.arithmeticTorusClass F T hT Fr hFr
  refine ⟨a, z, hz, hval, hzi, hzF, hnorm, fun d hd => ?_⟩
  have h1 : ∀ i : separableInertia F, z.val i.val =
      1 * (i.val • (1 : affinePoints T.toGrp (CommAlgCat.of F Ω)))⁻¹ := fun i => by
    rw [hzi i, smul_one, inv_one, one_mul]
  have h2 : HasUnramifiedValue F T hT Fr z 1 t y' :=
    ⟨by rw [ha_def, hzF, inv_one, one_mul, smul_one, mul_one], hk⟩
  rw [← hy']
  exact ((hcls z hz 1 h1).2 t y' h2 d hd).symm

end Langlands.Endoscopy.Weighted

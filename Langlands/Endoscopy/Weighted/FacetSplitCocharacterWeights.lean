import Langlands.Endoscopy.Weighted.FacetGeometricGrading
import Langlands.GroupScheme.Rational.CocharacterWeightSums
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.Ngo.PrincipalHeightProof

/-! # Cocharacter weight spaces in split coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance cocharAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance cocharFiniteTypeBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (extG G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance cocharRootsFinite : Fintype R := Fintype.ofFinite R

private theorem latticePairing_eq_gmEndEquiv {T : CommGroupScheme (Spec (CommRingCat.of kbar))}
    (χ : characterLattice T) (ν : cocharacterLattice T) :
    latticePairing T χ ν = gmEndEquiv kbar (ν ≫ χ) :=
  rfl

namespace SplitChart

variable (S : SplitChart R k) (w : D.X →ₗ[ℤ] ℤ)

/-- The cocharacter of the split torus of the pinning whose pairing with the
character `S.L.weight χ` is `w χ`; it exists and is unique because the pairing
between characters and cocharacters of a split torus is perfect. -/
def cocharacter : cocharacterLattice S.p.toSplitPinning.torus :=
  haveI := S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing
  (latticePairing S.p.toSplitPinning.torus).flip.toPerfPair.symm
    (w ∘ₗ S.L.weight.symm.toLinearMap)

theorem latticePairing_cocharacter (χ : D.X) :
    latticePairing S.p.toSplitPinning.torus (S.L.weight χ) (S.cocharacter w) = w χ := by
  have := S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing
  simp [cocharacter]

/-- A torus endomorphism that preserves `w` on characters fixes the cocharacter of `w`. -/
theorem cocharacter_comp (φ : S.p.toSplitPinning.torus ⟶ S.p.toSplitPinning.torus)
    (ϑ : D.X → D.X) (hϑ : ∀ χ, φ ≫ S.L.weight χ = S.L.weight (ϑ χ))
    (hw : ∀ χ, w (ϑ χ) = w χ) :
    S.cocharacter w ≫ φ = S.cocharacter w := by
  have := S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing
  apply (latticePairing S.p.toSplitPinning.torus).flip.toPerfPair.injective
  refine LinearMap.ext fun χ' => ?_
  obtain ⟨χ, rfl⟩ := S.L.weight.surjective χ'
  simp only [LinearMap.toPerfPair_apply, LinearMap.flip_apply]
  rw [latticePairing_cocharacter, latticePairing_eq_gmEndEquiv, Category.assoc, hϑ,
    ← latticePairing_eq_gmEndEquiv, latticePairing_cocharacter, hw]

/-- The cocharacter of `w` as a homomorphism into the geometric group. -/
abbrev cocharacterHom : (Gm (Spec (CommRingCat.of kbar))).toGrp ⟶ extG S.G :=
  CommGroupScheme.groupHom (S.cocharacter w) ≫ S.p.toSplitPinning.inclusion

theorem toral_mem_weightSpace (X : ToralPoint D kbar) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (X, 0)) ∈
      weightSpace (S.cocharacterHom w) (Gm.powerHom (Spec (CommRingCat.of kbar)) 0) := by
  obtain ⟨ξ, -, hξ⟩ := S.toral X
  rw [hξ, LinearEquiv.symm_apply_apply]
  have ht : toralVector S.p.toSplitPinning ξ ∈ weightSpace S.p.toSplitPinning.inclusion 0 := by
    rw [← principalGrade_zero_eq_weightSpace S.p.toSplitPinning, principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨ξ.val, rfl⟩
  rw [cocharacterHom, weightSpace_cocharacter_eq_iSup S.p.toSplitPinning.isSplitTorus]
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) ht)

theorem raw_mem_weightSpace (a : R) :
    S.raw a ∈ weightSpace (S.cocharacterHom w)
      (Gm.powerHom (Spec (CommRingCat.of kbar)) (w (D.datum.root a))) := by
  rw [cocharacterHom, weightSpace_cocharacter_eq_iSup S.p.toSplitPinning.isSplitTorus]
  exact Submodule.mem_iSup_of_mem _
    (Submodule.mem_iSup_of_mem (S.latticePairing_cocharacter w _) (S.mem a))

theorem symm_expand_eq (z : Residues R k) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) =
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (z.1, 0)) +
        ∑ a : R, z.2 a • S.raw a := by
  have hz : z = (z.1, 0) + (0, z.2) := Prod.ext (by simp) (by simp)
  conv_lhs => rw [hz]
  rw [LinearEquiv.map_add, LinearEquiv.map_add, S.roots, map_sum]
  simp only [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply]

/-- The coordinates of cocharacter weight `n`: the toral part when `n = 0`, and
the root coordinates of the roots on which `w` takes the value `n`. -/
def weightPart (n : ℤ) (z : Residues R k) : Residues R k :=
  (if n = 0 then z.1 else 0, fun a => if w (D.datum.root a) = n then z.2 a else 0)

theorem weightPart_mem (n : ℤ) (z : Residues R k) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (weightPart w n z)) ∈
      weightSpace (S.cocharacterHom w) (Gm.powerHom (Spec (CommRingCat.of kbar)) n) := by
  rw [S.symm_expand_eq]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun a _ => ?_)
  · simp only [weightPart]
    split_ifs with hn
    · subst hn
      exact S.toral_mem_weightSpace w z.1
    · rw [Prod.mk_zero_zero, LinearEquiv.map_zero, LinearEquiv.map_zero]
      exact Submodule.zero_mem _
  · simp only [weightPart]
    split_ifs with ha
    · exact Submodule.smul_mem _ _ (by rw [← ha]; exact S.raw_mem_weightSpace w a)
    · rw [zero_smul]
      exact Submodule.zero_mem _

open scoped Classical in
theorem projection_expand
    (hV : DirectSum.IsInternal (weightSpace (S.cocharacterHom w))) (m : ℤ) (z : Residues R k) :
    weightComponentProjection _ hV (Gm.powerHom (Spec (CommRingCat.of kbar)) m)
        ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z)) =
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (weightPart w m z)) := by
  rw [S.symm_expand_eq z, S.symm_expand_eq (weightPart w m z), LinearMap.map_add, map_sum]
  congr 1
  · simp only [weightPart]
    split_ifs with hm
    · subst hm
      exact weightComponentProjection_of_mem _ hV _ (S.toral_mem_weightSpace w z.1)
    · rw [Prod.mk_zero_zero, LinearEquiv.map_zero, LinearEquiv.map_zero]
      exact weightComponentProjection_of_mem_ne _ hV _ (S.toral_mem_weightSpace w z.1)
        (fun h => hm (Gm.powerHom_injective kbar h).symm)
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [weightPart]
    rw [LinearMap.map_smul]
    split_ifs with ha
    · rw [weightComponentProjection_of_mem _ hV _
        (by rw [← ha]; exact S.raw_mem_weightSpace w a)]
    · rw [weightComponentProjection_of_mem_ne _ hV _ (S.raw_mem_weightSpace w a)
        (fun h => ha (Gm.powerHom_injective kbar h)), smul_zero, zero_smul]

open scoped Classical in
/-- The weight spaces of the cocharacter of `w` in split coordinates: a vector
has weight `n` exactly when its toral part vanishes unless `n = 0` and its
root coordinates vanish at the roots on which `w` is not `n`. -/
theorem mem_weightSpace_cocharacter_iff (n : ℤ) (z : Residues R k) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
        weightSpace (S.cocharacterHom w) (Gm.powerHom (Spec (CommRingCat.of kbar)) n) ↔
      (n ≠ 0 → z.1 = 0) ∧ ∀ a : R, w (D.datum.root a) ≠ n → z.2 a = 0 := by
  have hV : DirectSum.IsInternal (weightSpace (S.cocharacterHom w)) :=
    isInternal_weightSpace_of_isSplitTorus _ _ _ isSplitTorus_gm _
  constructor
  · intro hz
    have hzero : ∀ m : ℤ, m ≠ n → weightPart w m z = 0 := by
      intro m hm
      have h1 := weightComponentProjection_of_mem_ne _ hV
        (Gm.powerHom (Spec (CommRingCat.of kbar)) m) hz
        (fun h => hm (Gm.powerHom_injective kbar h).symm)
      rw [S.projection_expand w hV] at h1
      exact (LinearEquiv.map_eq_zero_iff _).mp ((LinearEquiv.map_eq_zero_iff _).mp h1)
    refine ⟨fun hn => ?_, fun a ha => ?_⟩
    · have h := congrArg Prod.fst (hzero 0 (Ne.symm hn))
      simpa [weightPart] using h
    · have h := congrFun (congrArg Prod.snd (hzero _ ha)) a
      simpa [weightPart] using h
  · rintro ⟨h1, h2⟩
    have hz : weightPart w n z = z := by
      refine Prod.ext ?_ (funext fun a => ?_)
      · simp only [weightPart]
        split_ifs with hn
        · rfl
        · exact (h1 hn).symm
      · simp only [weightPart]
        split_ifs with ha
        · rfl
        · exact (h2 a ha).symm
    rw [← hz]
    exact S.weightPart_mem w n z

/-- The cocharacter of `w` lies in the fixed group of `θ` when `θ` acts on the
torus through an endomorphism preserving `w`, and its weight spaces there are
cut out by the values of `w` on the roots. -/
theorem exists_fixed_cocharacter {m : ℕ} [NeZero m] {ζ : kbar} (hζ : IsPrimitiveRoot ζ m)
    (θ : CategoryTheory.Aut (extG S.G)) (hθ : θ ^ m = 1)
    {C : GroupScheme (Spec (CommRingCat.of kbar))} (j : C ⟶ extG S.G)
    (hj : (FiniteOrderAction.rootsAction kbar m hζ θ hθ).fixedSubgroup.IsRepresentedBy j)
    (φ : S.p.toSplitPinning.torus ⟶ S.p.toSplitPinning.torus)
    (hφ : S.p.toSplitPinning.inclusion ≫ θ.asIso.hom =
      CommGroupScheme.groupHom φ ≫ S.p.toSplitPinning.inclusion)
    (ϑ : D.X → D.X) (hϑ : ∀ χ, φ ≫ S.L.weight χ = S.L.weight (ϑ χ))
    (hw : ∀ χ, w (ϑ χ) = w χ) :
    ∃ ν : (Gm (Spec (CommRingCat.of kbar))).toGrp ⟶ C,
      ∀ (n : ℤ) (z : Residues R k),
        ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
            weightSpace (ν ≫ j) (Gm.powerHom (Spec (CommRingCat.of kbar)) n) ↔
          (n ≠ 0 → z.1 = 0) ∧ ∀ a : R, w (D.datum.root a) ≠ n → z.2 a = 0) := by
  have hc : S.cocharacter w ≫ φ = S.cocharacter w := S.cocharacter_comp w φ ϑ hϑ hw
  have hfix : S.cocharacterHom w ≫ θ.asIso.hom = S.cocharacterHom w := by
    rw [cocharacterHom, Category.assoc, hφ, ← Category.assoc,
      show CommGroupScheme.groupHom (S.cocharacter w) ≫ CommGroupScheme.groupHom φ =
        CommGroupScheme.groupHom (S.cocharacter w ≫ φ) from rfl, hc]
  have hle : SubgroupFunctor.range (S.cocharacterHom w) ≤
      (FiniteOrderAction.rootsAction kbar m hζ θ hθ).fixedSubgroup := by
    rw [FiniteOrderAction.rootsAction_fixedSubgroup hζ θ hθ]
    exact (range_le_endomorphismFixedSubgroup_iff _ _).mpr hfix
  refine ⟨hj.factorHom (S.cocharacterHom w) hle, fun n z => ?_⟩
  rw [hj.factorHom_comp]
  exact S.mem_weightSpace_cocharacter_iff w n z

end SplitChart

end Langlands.Endoscopy.Weighted.Facet

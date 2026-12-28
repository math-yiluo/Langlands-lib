import Langlands.Endoscopy.Weighted.FacetGeometricSplit
import Langlands.Endoscopy.Weighted.WeightTwoDescent
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.SplitExistence.LieWeights
import Langlands.GroupScheme.FlagCoreLinear
import Langlands.Ngo.ToralCentralizer

/-! # Weights of the invariant torus in a descended grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj GeometricLie RationalLie GroupScheme.Lie.FieldLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "base" => Spec (CommRingCat.of k)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance invariantWeightsExtAffine {G : GroupScheme base} [IsAffineHom G.X.hom] :
    IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- In the split chart a torus point acts diagonally on the roots. -/
theorem SplitChart.adjoint_point_expand (S : SplitChart R k)
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar)
    (H : ToralPoint D kbar) (z : R → kbar) :
    adjoint S.G kbar (S.point h) (S.expand (H, z)) =
      S.expand (H, fun a => (Lie.characterValue (S.L.weight (D.datum.root a)) h : kbar) * z a) := by
  have split (b : R → kbar) : S.expand (H, b) = S.expand (H, 0) + S.expand (0, b) := by
    rw [← map_add]
    simp
  rw [split z, split (fun a => _ * z a), map_add]
  congr 1
  · obtain ⟨ξ, -, hξ⟩ := S.toral H
    rw [hξ, point, ← Lie.kernelBaseChangeLinearEquiv_adjoint, toralVector_fixed]
  · rw [S.roots, S.roots, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hw := mem_weightSpace.mp (S.mem a) kbar h
    have hid : lieKernelMapLinear (extG S.G) (Algebra.ofId (CommRingCat.of kbar) kbar) (S.raw a) =
        S.raw a := congrArg Additive.ofMul (lieKernelMap_id _ _)
    rw [hid] at hw
    rw [map_smul, point, ← Lie.kernelBaseChangeLinearEquiv_adjoint, hw, map_smul, smul_smul, mul_comm]

namespace SplitChart

private theorem eq_zero_of_distinct_powers {m n : ℤ} (hne : m ≠ n) {z : kbar}
    (h : ∀ u : kbarˣ, (↑(u ^ m) : kbar) * z = ↑(u ^ n) * z) : z = 0 := by
  by_contra hz
  exact hne (FlagCore.eq_of_forall_zpow_eq (k := kbar) fun u => Units.ext (mul_right_cancel₀ hz (h u)))

variable (S : SplitChart R k)

/-- A vector in a geometric weight space has no coordinates of other weights. -/
theorem weight_support (nu : cocharacterLattice S.p.toSplitPinning.torus)
    (ℓ : D.X →ₗ[ℤ] ℤ) (hnu : ∀ χ, latticePairing _ (S.L.weight χ) nu = ℓ χ)
    {n : ℤ} (Z : Residues R k)
    (hZ : (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand Z) ∈
      weightSpace (CommGroupScheme.groupHom nu ≫ S.p.toSplitPinning.inclusion)
        (Gm.powerHom (Spec (CommRingCat.of kbar)) n)) :
    (n ≠ 0 → Z.1 = 0) ∧ ∀ a : R, ℓ (D.datum.root a) ≠ n → Z.2 a = 0 := by
  have compare (u : kbarˣ) :
      (Z.1, fun a : R => (↑(u ^ ℓ (D.datum.root a)) : kbar) * Z.2 a) = (↑(u ^ n) : kbar) • Z := by
    let e := Gm.algebraPointsEquiv (R := CommRingCat.of kbar) kbar
    let t := e.symm u
    have hs := mem_weightSpace.mp hZ kbar t
    have hid (X : Additive (lieKernel (extG S.G) kbar)) :
        lieKernelMapLinear (extG S.G) (Algebra.ofId (CommRingCat.of kbar) kbar) X = X :=
      congrArg Additive.ofMul (lieKernelMap_id _ _)
    rw [hid, Grp.comp_hom_hom, ← Category.assoc,
      SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom] at hs
    have h := congrArg (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar) hs
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, map_smul, LinearEquiv.apply_symm_apply] at h
    rw [← point, S.adjoint_point_expand] at h
    simp_rw [CoordinateWeights.characterValue_cocharacter, hnu] at h
    have he : Gm.affinePointsEquiv _ t = u := e.apply_symm_apply u
    rw [he] at h
    erw [he] at h
    apply S.expand.injective
    rw [map_smul]
    exact h
  constructor
  · intro hn
    apply LinearMap.ext
    intro χ
    apply eq_zero_of_distinct_powers (Ne.symm hn)
    intro u
    rw [zpow_zero, Units.val_one, one_mul]
    exact congrArg (fun v : Residues R k => v.1 χ) (compare u)
  · exact fun a ha => eq_zero_of_distinct_powers ha (z := Z.2 a) fun u =>
      congrArg (fun v : Residues R k => v.2 a) (compare u)

end SplitChart
namespace InvariantWeights

section Support

variable {V : Type*} [AddCommGroup V] [Module k V] {E : ℤ → Submodule k V}
    (f : V →+ Residues R k) (ℓ : D.X →ₗ[ℤ] ℤ)
    (hs : ∀ n, ∀ X ∈ E n, (n ≠ 0 → (f X).1 = 0) ∧
      ∀ a : R, ℓ (D.datum.root a) ≠ n → (f X).2 a = 0)

include hs in
private theorem supported (P : ℤ → Prop) (X : V) (hX : X ∈ ⨆ n, ⨆ _ : P n, E n) :
    (¬ P 0 → (f X).1 = 0) ∧ ∀ a : R, ¬ P (ℓ (D.datum.root a)) → (f X).2 a = 0 := by
  let Q (Y : V) := (¬ P 0 → (f Y).1 = 0) ∧
    ∀ a : R, ¬ P (ℓ (D.datum.root a)) → (f Y).2 a = 0
  have h0 : Q 0 := by simp [Q]
  have ha : ∀ Y Z, Q Y → Q Z → Q (Y + Z) := by
    intro Y Z hY hZ
    exact ⟨fun h => by simp [hY.1 h, hZ.1 h], fun a h => by simp [hY.2 a h, hZ.2 a h]⟩
  refine Submodule.iSup_induction _ (motive := Q) hX ?_ h0 ha
  intro n Y hY
  refine Submodule.iSup_induction _ (motive := Q) hY ?_ h0 ha
  intro hn Z hZ
  exact ⟨fun h => (hs n Z hZ).1 fun e => h (e ▸ hn),
    fun a h => (hs n Z hZ).2 a fun e => h (e.symm ▸ hn)⟩

include hs in
/-- For a rational decomposition into weights the coordinate support test also
suffices for membership in a sum of weights. -/
theorem mem_iff (hf : Function.Injective f) (htop : (⨆ n, E n) = ⊤)
    (P : ℤ → Prop) (hp : ¬ P 0) (X : V) :
    (X ∈ ⨆ n, ⨆ _ : P n, E n) ↔
      (f X).1 = 0 ∧ ∀ a : R, ¬ P (ℓ (D.datum.root a)) → (f X).2 a = 0 := by
  constructor
  · intro h
    have e := supported f ℓ hs P X h
    exact ⟨e.1 hp, e.2⟩
  · rintro ⟨h₁, h₂⟩
    have hX : X ∈ (⨆ n, ⨆ _ : P n, E n) ⊔ (⨆ n, ⨆ _ : ¬ P n, E n) := by
      rw [← iSup_split, htop]
      exact Submodule.mem_top
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
    have hy := supported f ℓ hs P Y hY
    have hz := supported f ℓ hs (fun n => ¬ P n) Z hZ
    suffices Y + Z = Y by rwa [this]
    apply hf
    refine Prod.ext (h₁.trans (hy.1 hp).symm) (funext fun a => ?_)
    by_cases h : P (ℓ (D.datum.root a))
    · simp [hz.2 a (not_not.mpr h)]
    · exact (h₂ a h).trans (hy.2 a h).symm

end Support

section Coordinates

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (S : SplitChart R k)
  (e : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G ≅
    (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S.G)

/-- The geometric coordinate vector of a rational tangent vector. -/
def coordinates : RationalLie.Space G →+ Residues R k :=
  S.expand.symm.toLinearMap.toAddMonoidHom.comp
    ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).toLinearMap.toAddMonoidHom.comp
      ((Lie.targetMapLinear e.hom kbar).toAddMonoidHom.comp
        (Lie.kernelFieldExtension (K := kbar) G).toAdditive))

theorem coordinates_injective [LocallyOfFiniteType G.X.hom] :
    Function.Injective (coordinates S e) := by
  have hi : Function.Injective (Lie.targetMapLinear e.hom kbar) := by
    refine Function.LeftInverse.injective (g := Lie.targetMapLinear e.inv kbar) ?_
    intro Y
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, Iso.hom_inv_id,
      Lie.targetMapLinear_id, LinearMap.id_apply]
  have hj : Function.Injective (Lie.kernelFieldExtension (K := kbar) G).toAdditive :=
    fun _ _ h => Additive.toMul.injective (Lie.kernelFieldExtension_injective (K := kbar) G
      (congrArg Additive.toMul h))
  exact S.expand.symm.injective.comp
    ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).injective.comp (hi.comp hj))

theorem coordinates_apply (Y : RationalLie.Space G) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (coordinates S e Y)) =
      Lie.targetMapLinear e.hom kbar ((Lie.kernelFieldExtension (K := kbar) G).toAdditive Y) := by
  change (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (S.expand.symm
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar (Lie.targetMapLinear e.hom kbar
      ((Lie.kernelFieldExtension (K := kbar) G).toAdditive Y))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end Coordinates

variable [Finite k] {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}
  {M : Residual t v} (L : M.Grading) (Γ : GeometricGrading t v w)

/-- The two support tests for a cocharacter which, after transport to the split
chart, factors through the pinned torus. -/
theorem comparison (ψ : (extG L.G) ≅ extG Γ.S.G)
    (hψ : ∀ (d : ℚ) (X : t.grade v d),
      Lie.targetMapLinear ψ.hom kbar ((Lie.kernelBaseChangeLinearEquiv k kbar L.G kbar).symm
        (GeometricLie.extend kbar L.G (L.lie d X)).val) =
          (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand X.val))
    (ν : (Gm base).toGrp ⟶ L.G) (nu : cocharacterLattice Γ.S.p.toSplitPinning.torus)
    (he : Dynamic.baseChangeCocharacter (algebraBaseMap k kbar) ν ≫ ψ.hom =
      CommGroupScheme.groupHom nu ≫ Γ.S.p.toSplitPinning.inclusion)
    (ℓ : D.X →ₗ[ℤ] ℤ) (hn : ∀ χ, latticePairing _ (Γ.S.L.weight χ) nu = ℓ χ)
    (d : ℚ) (X : t.grade v d) :
    (L.lie d X ∈ weightSpace ν (Gm.powerHom base 2) ↔ t.weightTwo v d ℓ X) ∧
    (L.lie d X ∈ weightAtLeast ν 3 ↔ X ∈ t.higher v d ℓ) := by
  have := L.reductive.smooth
  let f := coordinates Γ.S ψ
  have hf := coordinates_apply Γ.S ψ
  have hX : f (L.lie d X) = X.val := by
    apply Γ.S.expand.injective
    apply (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm.injective
    unfold f
    rw [hf]
    exact hψ d X
  let E := fun n : ℤ => weightSpace ν (Gm.powerHom base n)
  have hs (n : ℤ) (Y : RationalLie.Space L.G) (hY : Y ∈ E n) :
      (n ≠ 0 → (f Y).1 = 0) ∧ ∀ a : R, ℓ (D.datum.root a) ≠ n → (f Y).2 a = 0 := by
    apply Γ.S.weight_support nu ℓ hn
    unfold f
    rw [hf, ← he]
    exact lieKernelHomLinear_mem_weightSpace ψ.hom _ _
      (InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace ν hY)
  have hP := mem_iff f ℓ hs (coordinates_injective Γ.S ψ) (Lie.iSup_weightSpace_powerHom_eq_top ν)
  constructor
  · have h := hP (fun i => i = 2) (by decide) (L.lie d X)
    rw [hX] at h
    have heq : (⨆ n, ⨆ _ : n = (2 : ℤ), E n) = E 2 := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        subst n
        exact le_rfl
      · exact le_iSup₂ (f := fun n (_ : n = (2 : ℤ)) => E n) 2 rfl
    rw [heq] at h
    exact h
  · have h := hP (fun i => 3 ≤ i) (by decide) (L.lie d X)
    rw [hX] at h
    simpa only [not_le, show ∀ i : ℤ, i < 3 ↔ i ≤ 2 by omega, E, weightAtLeast,
      Transport.higher, Set.mem_ofPred_eq] using h

end InvariantWeights
end Langlands.Endoscopy.Weighted.Facet

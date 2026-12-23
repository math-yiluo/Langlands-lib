import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion
import Langlands.Endoscopy.Weighted.AssociatedCocharacterData
import Langlands.Endoscopy.Weighted.InvariantWeightPairingProof
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-!
# Weight-two parts under conjugation and field extension

For a cocharacter `φ` of an affine group `G` over a field and a vector `X ∈ Lie(G)`, write (C) for
the condition that every vector `c` of negative `φ`-weight with `⁅c, X⁆ = 0` is zero. This file
proves that (C) and the weight of `X` are transported by conjugation by a rational point, and that a
weight-two leading term with property (C) after a separable field extension descends.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false

section Conjugation

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- The adjoint action of a rational point is the differential of its inner automorphism. -/
theorem smul_eq_targetMapLinear_innerIso (g : GroupScheme.rationalPoints G)
    (Y : Additive (lieKernel G F)) :
    g • Y = Lie.targetMapLinear (G.innerIso g).hom F Y := by
  change adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) Y = _
  rw [Lie.targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]

omit [LocallyOfFiniteType G.X.hom] in
/-- Conjugation by a rational point carries weight spaces of `φ` to those of its conjugate. -/
theorem smul_mem_weightSpace_innerIso (φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (g : GroupScheme.rationalPoints G) {χ : characterLattice (Gm (Spec (CommRingCat.of F)))}
    {Y : Additive (lieKernel G F)} (hY : Y ∈ weightSpace φ χ) :
    g • Y ∈ weightSpace (φ ≫ (G.innerIso g).hom) χ := by
  rw [smul_eq_targetMapLinear_innerIso]
  exact lieKernelHomLinear_mem_weightSpace _ φ χ hY

/-- The condition that no nonzero vector of negative weight for `φ` commutes with `X`. -/
abbrev NoNegativeCentralizer (φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : Additive (lieKernel G F)) : Prop :=
  ∀ i : ℤ, i < 0 → ∀ c ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of F)) i),
    ⁅c, X⁆ = 0 → c = 0

/-- Conjugation by a rational point transports the absence of a negative centralizer. -/
theorem noNegativeCentralizer_innerIso (φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (g : GroupScheme.rationalPoints G) {X : Additive (lieKernel G F)}
    (hC : NoNegativeCentralizer φ X) :
    NoNegativeCentralizer (φ ≫ (G.innerIso g).hom) (g • X) := by
  intro i hi c hc hcX
  have h1 : g⁻¹ • c ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of F)) i) := by
    have h := smul_mem_weightSpace_innerIso (φ ≫ (G.innerIso g).hom) g⁻¹ hc
    rwa [Category.assoc, ← innerIso_mul_hom, inv_mul_cancel, innerIso_one_hom,
      Category.comp_id] at h
  have h2 : ⁅g⁻¹ • c, X⁆ = 0 := by
    have h := (RationalLie.conjugation G g⁻¹).map_lie c (g • X)
    change g⁻¹ • ⁅c, g • X⁆ = ⁅g⁻¹ • c, g⁻¹ • g • X⁆ at h
    rw [inv_smul_smul, hcX] at h
    rw [← h]
    exact (RationalLie.conjugation G g⁻¹).map_zero
  have h3 := hC i hi _ h1 h2
  have h4 := congrArg (fun y => g • y) h3
  simp only [smul_inv_smul] at h4
  rw [h4]
  exact (RationalLie.conjugation G g).map_zero

/-- **Weight-two part of a unipotent conjugate.** Assume the first-order adjoint expansion. If
`u ∈ U(φ)(F)` and `X` has `φ`-weight `w`, then `X - u • X` lies in `𝔤(≥ w + 1)` for the conjugate
cocharacter `φ ≫ Int(u)`, for which `u • X` has weight `w`. -/
theorem sub_smul_mem_weightAtLeast_of_mem_unipotent [Smooth G.X.hom]
    (hA : AdjointUnipotentExpansionStatement.{u})
    (φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {u : GroupScheme.rationalPoints G}
    (hu : u ∈ (Dynamic.unipotent φ).rationalPoints) {w : ℤ} {X : Additive (lieKernel G F)}
    (hX : X ∈ weightSpace φ (Gm.powerHom (Spec (CommRingCat.of F)) w)) :
    X - u • X ∈ weightAtLeast (φ ≫ (G.innerIso u).hom) (w + 1) := by
  have hu' : u⁻¹ ∈ (Dynamic.unipotent (φ ≫ (G.innerIso u).hom)).rationalPoints := by
    change u⁻¹ ∈ (Dynamic.unipotent (φ ≫ (G.innerIso u).hom)).carrier _
    rw [Dynamic.mem_unipotent_comp_innerIso_hom_iff, show u⁻¹ * u⁻¹ * u = u⁻¹ by group]
    exact Subgroup.inv_mem _ hu
  have hY := smul_mem_weightSpace_innerIso φ u hX
  have h := (hA F G G (𝟙 G) (φ ≫ (G.innerIso u).hom)).1 u⁻¹ hu' w (u • X)
    (by simpa only [Category.comp_id] using hY)
  have hm : rationalPoints.map (𝟙 G) u⁻¹ = u⁻¹ := by
    rw [rationalPoints.map_apply]
    exact Category.comp_id _
  rw [hm, inv_smul_smul, Category.comp_id] at h
  exact h

end Conjugation

section Descent

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] baseChange_isAffineHom

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedLocallyOfFiniteType :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change LocallyOfFiniteType
    (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

/-- Extension of scalars carries a sum of weight spaces into the corresponding sum. -/
theorem kernelFieldExtension_mem_iSup_weightSpace
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (P : ℤ → Prop)
    {x : Additive (lieKernel G k)}
    (hx : x ∈ ⨆ (n : ℤ) (_ : P n), weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n)) :
    (Lie.kernelFieldExtension (K := L) G).toAdditive x ∈
      ⨆ (n : ℤ) (_ : P n), weightSpace (Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν)
        (Gm.powerHom (Spec (CommRingCat.of L)) n) := by
  refine Submodule.iSup_induction _
    (motive := fun x => (Lie.kernelFieldExtension (K := L) G).toAdditive x ∈ _) hx ?_ ?_ ?_
  · intro n y hy
    refine Submodule.iSup_induction _
      (motive := fun y => (Lie.kernelFieldExtension (K := L) G).toAdditive y ∈ _) hy ?_ ?_ ?_
    · intro hp z hz
      exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hp
        (InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace ν hz))
    · rw [map_zero]
      exact zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  · rw [map_zero]
    exact zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

set_option maxHeartbeats 1600000 in
/-- **Descent of a weight-two leading term.** Let `ν` be a cocharacter of `G` over `k` and
`X ∈ Lie(G)(k)`. Suppose that after extension of scalars to `L`, `X_L - Y ∈ 𝔤(≥ 3; ν_L)` for a
vector `Y` of `ν_L`-weight `2` with no negative centralizer. Then `X ∈ 𝔤(≥ 2; ν)`, and every
weight-two leading term `X₂` of `X` has no negative centralizer for `ν`. -/
theorem weightTwo_descent (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {X : Additive (lieKernel G k)}
    {Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) L)}
    (hY : Y ∈ weightSpace (Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν)
      (Gm.powerHom (Spec (CommRingCat.of L)) 2))
    (hXY : (Lie.kernelFieldExtension (K := L) G).toAdditive X - Y ∈
      weightAtLeast (Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν) 3)
    (hC : NoNegativeCentralizer (Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν) Y) :
    X ∈ weightAtLeast ν 2 ∧
      ∀ X₂ ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 2),
        X - X₂ ∈ weightAtLeast ν 3 → NoNegativeCentralizer ν X₂ := by
  classical
  let νL := Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν
  let e := (Lie.kernelFieldExtension (K := L) G).toAdditive
  have hinj : ∀ x, e x = 0 → x = 0 := by
    intro x hx
    have h' : Lie.kernelFieldExtension (K := L) G (Additive.toMul x) =
        Lie.kernelFieldExtension (K := L) G 1 := by
      rw [map_one]
      exact congrArg Additive.toMul hx
    exact Additive.toMul.injective (by rw [toMul_zero]; exact Lie.kernelFieldExtension_injective G h')
  have hind : iSupIndep (fun n : ℤ => weightSpace νL (Gm.powerHom (Spec (CommRingCat.of L)) n)) :=
    (isInternal_weightSpace_of_isSplitTorus L _ _ isSplitTorus_gm νL).submodule_iSupIndep.comp
      (Gm.powerHom_injective L)
  have h2le : weightSpace νL (Gm.powerHom (Spec (CommRingCat.of L)) 2) ≤ weightAtLeast νL 2 :=
    le_iSup₂ (f := fun i (_ : 2 ≤ i) => weightSpace νL (Gm.powerHom (Spec (CommRingCat.of L)) i))
      2 le_rfl
  have h3le : weightAtLeast νL 3 ≤ weightAtLeast νL 2 :=
    iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : 2 ≤ i) =>
      weightSpace νL (Gm.powerHom (Spec (CommRingCat.of L)) i)) i (by omega)
  constructor
  · have hX : X ∈ (⨆ (n : ℤ) (_ : 2 ≤ n), weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n)) ⊔
        ⨆ (n : ℤ) (_ : ¬ 2 ≤ n), weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n) := by
      rw [← iSup_split, Lie.iSup_weightSpace_powerHom_eq_top ν]
      exact Submodule.mem_top
    obtain ⟨B, hB, A, hA, rfl⟩ := Submodule.mem_sup.mp hX
    have hAL := kernelFieldExtension_mem_iSup_weightSpace (L := L) ν (fun n => ¬ 2 ≤ n) hA
    have hBL : e B ∈ weightAtLeast νL 2 :=
      kernelFieldExtension_mem_iSup_weightSpace (L := L) ν (fun n => 2 ≤ n) hB
    have hAL2 : e A ∈ weightAtLeast νL 2 := by
      have hs : e A = Y + (e (B + A) - Y) - e B := by
        rw [map_add]
        abel
      rw [hs]
      exact sub_mem (add_mem (h2le hY) (h3le hXY)) hBL
    have hdisj := hind.disjoint_biSup_biSup (s := {n | ¬ 2 ≤ n}) (t := {n | 2 ≤ n})
      (Set.disjoint_left.mpr fun n h1 h2 => h1 h2)
    have hA0 : A = 0 := hinj A ((Submodule.disjoint_def.mp hdisj) _ hAL hAL2)
    rw [hA0, add_zero]
    exact hB
  · intro X₂ hX₂ hX3 i hi c hc hcX
    have hY2 : e X₂ = Y := by
      have hd := hind.disjoint_biSup (x := 2) (y := {n | 3 ≤ n}) (by simp)
      have h1 : e X₂ - Y ∈ weightSpace νL (Gm.powerHom (Spec (CommRingCat.of L)) 2) :=
        sub_mem (InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace ν hX₂) hY
      have h2 : e X₂ - Y ∈ weightAtLeast νL 3 := by
        have hs : e X₂ - Y = (e X - Y) - e (X - X₂) := by
          rw [map_sub]
          abel
        rw [hs]
        exact sub_mem hXY (kernelFieldExtension_mem_iSup_weightSpace (L := L) ν (fun n => 3 ≤ n) hX3)
      exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hd) _ h1 h2)
    have hcL := InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace (K := L) ν hc
    refine hinj c (hC i hi _ hcL ?_)
    rw [← hY2, ← ContractedAdNilpotence.kernelFieldExtension_lie, hcX, map_zero]

end Descent

end Langlands.Endoscopy.Weighted.GradedNilpotent

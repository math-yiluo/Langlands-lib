import Langlands.Endoscopy.Weighted.NormalizedWordScaling
import Langlands.Endoscopy.Weighted.PinnedRankOneTransport
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.FacetInclusion
import Langlands.Endoscopy.Weighted.FacetSubsystemTorus
import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.Endoscopy.Weighted.FacetSplitRootMaps
import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.GroupScheme.Reductive.LinkedRootSpecialLinearHom
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Simple reflections of a chart inherited from word vectors of an ambient chart -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Endoscopy.Weighted.PinnedRankOne

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

set_option quotPrecheck false in
local notation "Z₀" => (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))

local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of k)))

section Weights

/-- A weight vector for a torus reparametrized by an isomorphism is a weight vector for the
original torus, with the character transported back. -/
theorem mem_weightSpace_of_iso {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (Φ : T ≅ T')
    {i : T'.toGrp ⟶ G} {χ : characterLattice T} {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace (CommGroupScheme.groupHom Φ.hom ≫ i) χ) :
    x ∈ weightSpace i (Φ.inv ≫ χ) := by
  have h := mem_weightSpace_precomp_torus_hom (CommGroupScheme.groupHom Φ.hom ≫ i) χ Φ.inv hx
  have he : CommGroupScheme.groupHom Φ.inv ≫ CommGroupScheme.groupHom Φ.hom ≫ i = i := by
    rw [← Category.assoc]
    change CommGroupScheme.groupHom (Φ.inv ≫ Φ.hom) ≫ i = i
    rw [Iso.inv_hom_id, show CommGroupScheme.groupHom (𝟙 T') = 𝟙 _ from rfl, Category.id_comp]
  rwa [he] at h

/-- A torus point acts on a weight vector by the value of its character. -/
theorem adjoint_torusPoint {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    {χ : characterLattice T} {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace i χ)
    (t : Lie.AffinePoints T.toGrp k) :
    adjoint G k (t ≫ i.hom.hom) X = (Lie.characterValue χ t : k) • X := by
  have h := hX k t
  have hid : ∀ Y : Additive (lieKernel G k),
      lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) Y = Y := by
    intro Y
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    exact lieKernelMap_id G (Additive.toMul Y)
  rw [hid] at h
  exact h

/-- The unit `c` as a point of the multiplicative group over the base field. -/
def unitPoint (c : kˣ) : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k :=
  (Gm.affinePointsEquiv _).symm c

/-- A character takes the value `c ^ ⟨χ, ν⟩` at the value of a cocharacter `ν` at `c`. -/
theorem characterValue_unitPoint {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice T) (ν : cocharacterLattice T) (c : kˣ) :
    Lie.characterValue χ (unitPoint c ≫ (CommGroupScheme.groupHom ν).hom.hom) =
      c ^ latticePairing T χ ν := by
  rw [CoordinateWeights.characterValue_cocharacter, unitPoint]
  erw [MulEquiv.apply_symm_apply]

omit [IsAffineHom G.X.hom] in
/-- The value at the base of a cocharacter at the unit `c`, viewed as a point with values in
the base field. -/
theorem constantPoint_cocharacterPointAt {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (c : kˣ) :
    G.constantPoint (cocharacterPointAt pt i ν (Units.map (baseScalar pt).toMonoidHom c)) Z₀ =
      (unitPoint c ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ i.hom.hom := by
  rw [cocharacterPointAt_apply, ← toUnit_comp_eq_constantPoint]
  simp only [← Category.assoc]
  congr 2
  apply (Gm.affinePointsEquiv _).injective
  rw [unitPoint, MulEquiv.apply_symm_apply]
  apply Units.ext
  rw [Gm.affinePointsEquiv_val, Gm.pointsEquiv_naturality]
  erw [MulEquiv.apply_symm_apply]
  rw [Units.coe_map, Units.coe_map]
  erw [appTop_baseScalar]
  simp only [baseScalar, Over.mk_hom]
  erw [← CommRingCat.comp_apply, Category.assoc, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]
  rfl

end Weights

section Words

variable {q : SplitPinning G}

/-- The product of the word points along a list of simple roots, as a point over the base. -/
def wordProd (m : KostantRootMaps q (fun _ => 1)) (w : List q.base.support) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X :=
  (w.map m.wordPoint).prod

theorem constantPoint_wordProd (m : KostantRootMaps q (fun _ => 1))
    (w : List q.base.support) :
    G.constantPoint (wordProd m w) Z₀ = (w.map m.simpleLift).prod := by
  induction w with
  | nil =>
    rw [wordProd, List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
      ← toUnit_comp_eq_constantPoint, MonObj.comp_one]
  | cons a w ih =>
    rw [wordProd, List.map_cons, List.prod_cons, constantPoint_mul, List.map_cons,
      List.prod_cons, ← ih, KostantRootMaps.simpleLift_eq_wordPoint]
    rfl

theorem wordProd_normalizes (m : KostantRootMaps q (fun _ => 1)) (w : List q.base.support) :
    ∃ σ, IsNormalizingPoint q.inclusion (wordProd m w) σ := by
  induction w with
  | nil => exact ⟨Iso.refl _, IsNormalizingPoint.one⟩
  | cons a w ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨_, (m.wordPoint_normalizes a).mul hσ⟩

/-- A list followed by its reverse is the trivial Weyl element. -/
theorem simpleWord_append_reverse (L M : List q.base.support) :
    simpleWord q (L ++ (L.reverse ++ M)) = simpleWord q M := by
  have hsq (a : q.base.support) : RootPairing.weylGroup.ofIdx q.rootDatum a.val *
      RootPairing.weylGroup.ofIdx q.rootDatum a.val = 1 := by
    apply Subtype.ext
    change RootPairing.Equiv.reflection q.rootDatum a.val *
      RootPairing.Equiv.reflection q.rootDatum a.val = 1
    rw [mul_eq_one_iff_eq_inv, RootPairing.Equiv.reflection_inv]
  induction L generalizing M with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons, List.append_assoc, List.cons_append, PinnedWord.simpleWord_cons, ih,
      List.singleton_append, PinnedWord.simpleWord_cons, ← mul_assoc, hsq, one_mul]

/-- The action of a simple word on characters is the product of the simple reflections. -/
theorem simpleWord_smul_eq (L : List q.base.support) (χ : characterLattice q.torus) :
    simpleWord q L • χ = (L.map fun a => q.rootDatum.reflection a.val).prod χ := by
  induction L with
  | nil => simp [simpleWord]
  | cons a L ih =>
    rw [PinnedWord.simpleWord_cons, mul_smul, ih, List.map_cons, List.prod_cons]
    rfl

end Words

section Reflection

variable {p' : SplitPinning G'} {q : SplitPinning G}

/-- The adjoint action of a point and of its inverse cancel. -/
theorem adjoint_inv_apply (g : Lie.AffinePoints G k) (x : Additive (lieKernel G k)) :
    adjoint G k g⁻¹ (adjoint G k g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem intUnit_mul_self (ε : ℤˣ) : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem adjoint_injective (g : Lie.AffinePoints G k) : Function.Injective (adjoint G k g) :=
  fun x y h => by rw [← adjoint_inv_apply g x, h, adjoint_inv_apply]

/-- **Simple reflections through a homomorphism into a pinned group.** Let `J` be a monomorphism
of split groups matching the pinned tori, and let `X` be nonzero weight vectors for the roots of
the source whose images are word vectors of simple lifts in the target. If the pinned vector of
a simple root `j₀` of the source is `c` times its vector of `X`, then the simple lift of `j₀`
carries the vector of each root `r` to `± c ^ (-⟨r, j₀^∨⟩)` times the vector of the reflected
root. -/
theorem adjoint_simpleLift_eq [LocallyOfFiniteType G.X.hom]
    (m' : KostantRootMaps p' (fun _ => 1)) (m : KostantRootMaps q (fun _ => 1))
    (h2 : (2 : k) ≠ 0) (hE : ∃ y : k, y ≠ 0 ∧ 1 + y ≠ 0)
    (J : G' ⟶ G) [Mono J.hom.hom] (e : p'.torus ≅ q.torus)
    (hJ : p'.inclusion ≫ J = CommGroupScheme.groupHom e.hom ≫ q.inclusion)
    (X : p'.rootIndex → Additive (lieKernel G' k))
    (hXw : ∀ r, X r ∈ weightSpace p'.inclusion (p'.rootDatum.root r))
    (word : p'.rootIndex → List q.base.support) (start : p'.rootIndex → q.base.support)
    (hX : ∀ r, Lie.targetMapLinear J k (X r) =
      adjoint G k ((word r).map m.simpleLift).prod (q.pinning.rootVector (start r)))
    (j₀ : p'.base.support) (c : kˣ) (hc : p'.pinning.rootVector j₀ = (c : k) • X j₀.val)
    (r : p'.rootIndex) :
    ∃ ε : ℤˣ, adjoint G' k (m'.simpleLift j₀) (X r) =
      (((ε : ℤ) : k) * ((c ^ (-p'.rootDatum.pairing r j₀) : kˣ) : k)) •
        X (p'.rootDatum.reflectionPerm j₀ r) := by
  classical
  set α : p'.rootIndex := j₀.val with hα
  set i := start α with hi
  set N := wordProd m (word α) with hN
  obtain ⟨σ, hσ⟩ := wordProd_normalizes m (word α)
  have hσi := hσ.inv
  set A : G' ⟶ G := J ≫ (G.innerIso N⁻¹).hom with hAdef
  set Φ : p'.torus ≅ q.torus := e ≪≫ σ.symm with hΦ
  have hA : p'.inclusion ≫ A = CommGroupScheme.groupHom Φ.hom ≫ q.inclusion := by
    rw [hAdef, ← Category.assoc, hJ, Category.assoc, hσi, ← Category.assoc]
    rfl
  have : Mono A.hom.hom := by
    simp only [hAdef, Grp.comp_hom_hom]
    infer_instance
  set Nk : Lie.AffinePoints G k := G.constantPoint N Z₀ with hNk
  have hNk' : ((word α).map m.simpleLift).prod = Nk := (constantPoint_wordProd m (word α)).symm
  have hdA (x : Additive (lieKernel G' k)) :
      Lie.targetMapLinear A k x = adjoint G k Nk⁻¹ (Lie.targetMapLinear J k x) := by
    rw [hAdef, Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso,
      constantPoint_inv]
  -- the differential carries the pinned vector of `j₀` to `c` times that of `i`
  have hc' : Lie.targetMapLinear A k (p'.pinning.rootVector j₀) =
      (c : k) • q.pinning.rootVector i := by
    rw [hdA, hc, map_smul, map_smul, hX α, hNk', adjoint_inv_apply]
  -- weights transported through `A`
  have hwA {χ : characterLattice p'.torus} {x : Additive (lieKernel G' k)}
      (hx : x ∈ weightSpace p'.inclusion χ) :
      Lie.targetMapLinear A k x ∈ weightSpace q.inclusion (Φ.inv ≫ χ) := by
    apply mem_weightSpace_of_iso Φ
    rw [← hA]
    exact lieKernelHomLinear_mem_weightSpace A p'.inclusion χ hx
  have hroot : Φ.hom ≫ q.rootDatum.root i = p'.rootDatum.root j₀ := by
    have h1 := hwA (p'.pinning.rootVector_mem j₀)
    have h2' : Lie.targetMapLinear A k (p'.pinning.rootVector j₀) ∈
        weightSpace q.inclusion (q.rootDatum.root i) := by
      rw [hc']
      exact Submodule.smul_mem _ _ (q.pinning.rootVector_mem i)
    have h0 : Lie.targetMapLinear A k (p'.pinning.rootVector j₀) ≠ 0 := by
      rw [hc']
      exact smul_ne_zero c.ne_zero (q.pinning.rootVector_ne_zero i)
    have he := PinnedWord.eq_of_mem_weightSpace h0 h1 h2'
    rw [← he, Iso.hom_inv_id_assoc]
  -- step (i): images of the vectors are signed word vectors after moving by `N⁻¹`
  have hstep (s : p'.rootIndex) : ∃ ε : ℤˣ, Lie.targetMapLinear A k (X s) =
      ((ε : ℤ) : k) • adjoint G k (((word α).reverse ++ word s).map m.simpleLift).prod
        (q.pinning.rootVector (start s)) := by
    obtain ⟨ε, h1, -⟩ := PinnedWordSign.pinnedWordSign m m (Equiv.refl _) hE hE
      (fun _ _ => rfl) (word α ++ ((word α).reverse ++ word s)) (word s) (start s) (start s)
      (by rw [simpleWord_append_reverse])
    rw [List.map_append, List.prod_append, map_mul, Module.End.mul_apply, ← hX s, hNk'] at h1
    have h1' : Lie.targetMapLinear J k (X s) = (ε : ℤ) • adjoint G k Nk
        (adjoint G k (((word α).reverse ++ word s).map m.simpleLift).prod
          (q.pinning.rootVector (start s))) := by
      rw [h1, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    refine ⟨ε, ?_⟩
    rw [hdA, h1', map_zsmul, adjoint_inv_apply, Int.cast_smul_eq_zsmul]
  -- step (ii): the simple lift of `j₀` followed by `A`
  set v : Γ((pt).left, ⊤)ˣ := Units.map (baseScalar pt).toMonoidHom c with hv
  set Hc : Lie.AffinePoints G k :=
    G.constantPoint (cocharacterPointAt pt q.inclusion (q.rootDatum.coroot i) v) Z₀ with hHcdef
  have hlift : m'.simpleLift j₀ ≫ A.hom.hom = Hc * m.simpleLift i := by
    rw [PinnedWord.simpleLift_eq m' h2 j₀, PinnedWord.simpleLift_eq m h2 i,
      ← toUnit_comp_eq_constantPoint (LocalSplitCell.weylPoint (m'.pos j₀) (m'.neg j₀)) Z₀, Category.assoc,
      weylPoint_comp_eq m' m hE A Φ hA j₀ i hroot c hc', MonObj.comp_mul,
      toUnit_comp_eq_constantPoint, toUnit_comp_eq_constantPoint]
  have hHc : Hc = (unitPoint c ≫ (CommGroupScheme.groupHom (q.rootDatum.coroot i)).hom.hom) ≫
      q.inclusion.hom.hom := constantPoint_cocharacterPointAt q.inclusion _ c
  -- step (iii): the two word vectors lie in the same root space
  set s := p'.rootDatum.reflectionPerm j₀ r with hs
  obtain ⟨ε₁, hε₁⟩ := hstep r
  obtain ⟨ε₂, hε₂⟩ := hstep s
  set U := adjoint G k ((i :: ((word α).reverse ++ word r)).map m.simpleLift).prod
    (q.pinning.rootVector (start r)) with hU
  set U' := adjoint G k (((word α).reverse ++ word s).map m.simpleLift).prod
    (q.pinning.rootVector (start s)) with hU'
  have hmain : Lie.targetMapLinear A k (adjoint G' k (m'.simpleLift j₀) (X r)) =
      ((ε₁ : ℤ) : k) • adjoint G k Hc U := by
    rw [SplitExistence.targetMapLinear_adjoint, hlift, hε₁]
    simp only [hU, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, map_smul]
  have hZw : Lie.targetMapLinear A k (adjoint G' k (m'.simpleLift j₀) (X r)) ∈
      weightSpace q.inclusion (Φ.inv ≫ p'.rootDatum.root s) := by
    apply hwA
    have h := KostantRootMaps.simpleLift_mem_weightSpace m' j₀ (hXw r)
    rw [hs, RootPairing.root_reflectionPerm]
    exact h
  have hUw : U ∈ weightSpace q.inclusion
      (simpleWord q (i :: ((word α).reverse ++ word r)) • q.rootDatum.root (start r)) := by
    rw [simpleWord_smul_eq]
    exact m.simpleWord_mem_weightSpace (fun j => j) _ (q.pinning.rootVector_mem (start r))
  have hU'w : U' ∈ weightSpace q.inclusion
      (simpleWord q ((word α).reverse ++ word s) • q.rootDatum.root (start s)) := by
    rw [simpleWord_smul_eq]
    exact m.simpleWord_mem_weightSpace (fun j => j) _ (q.pinning.rootVector_mem (start s))
  have hU0 : U ≠ 0 := fun h => q.pinning.rootVector_ne_zero (start r)
    ((adjoint_injective _) (h.trans (map_zero _).symm))
  have hU'0 : U' ≠ 0 := fun h => q.pinning.rootVector_ne_zero (start s)
    ((adjoint_injective _) (h.trans (map_zero _).symm))
  have hHcU : adjoint G k Hc U = (Lie.characterValue
      (simpleWord q (i :: ((word α).reverse ++ word r)) • q.rootDatum.root (start r))
      (unitPoint c ≫ (CommGroupScheme.groupHom (q.rootDatum.coroot i)).hom.hom) : k) • U := by
    rw [hHc]
    exact adjoint_torusPoint q.inclusion hUw _
  have hε₁0 : ((ε₁ : ℤ) : k) ≠ 0 := left_ne_zero_of_mul_eq_one (intUnit_mul_self ε₁)
  have hU2 : U ∈ weightSpace q.inclusion (Φ.inv ≫ p'.rootDatum.root s) := by
    have h := hZw
    rw [hmain, hHcU, smul_smul] at h
    have h' := Submodule.smul_mem _ (((ε₁ : ℤ) : k) * (Lie.characterValue
      (simpleWord q (i :: ((word α).reverse ++ word r)) • q.rootDatum.root (start r))
      (unitPoint c ≫ (CommGroupScheme.groupHom (q.rootDatum.coroot i)).hom.hom) : k))⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hε₁0 (Units.ne_zero _)), one_smul] at h'
  have hU'eq : U' = ((ε₂ : ℤ) : k) • Lie.targetMapLinear A k (X s) := by
    rw [hε₂, smul_smul, intUnit_mul_self, one_smul]
  have hU'2 : U' ∈ weightSpace q.inclusion (Φ.inv ≫ p'.rootDatum.root s) := by
    rw [hU'eq]
    exact Submodule.smul_mem _ _ (hwA (hXw s))
  have hχ := (PinnedWord.eq_of_mem_weightSpace hU0 hUw hU2).trans
    (PinnedWord.eq_of_mem_weightSpace hU'0 hU'w hU'2).symm
  obtain ⟨ε', h', -⟩ := PinnedWordSign.pinnedWordSign m m (Equiv.refl _) hE hE
    (fun _ _ => rfl) _ _ (start r) (start s) hχ
  have hUeq : U = ((ε' : ℤ) : k) • U' := by
    rw [Int.cast_smul_eq_zsmul]
    exact h'
  -- step (iv): the coroot value acts on the reflected root vector by a power of `c`
  set Hc' : Lie.AffinePoints G' k :=
    G'.constantPoint (cocharacterPointAt pt p'.inclusion (p'.rootDatum.coroot j₀) v) Z₀
      with hHc'def
  have hHc'A : Hc' ≫ A.hom.hom = Hc := by
    rw [hHc'def, ← toUnit_comp_eq_constantPoint, Category.assoc,
      cocharacterPointAt_comp_eq m' m hE A Φ hA j₀ i hroot c hc' pt v,
      toUnit_comp_eq_constantPoint]
  have hpair : latticePairing p'.torus (p'.rootDatum.root s) (p'.rootDatum.coroot j₀) =
      -p'.rootDatum.pairing r j₀ := by
    have h1 : latticePairing p'.torus (p'.rootDatum.root s) (p'.rootDatum.coroot j₀) =
        p'.rootDatum.pairing s j₀ := by
      rw [← RootPairing.root_coroot_eq_pairing, p'.isRootDatum.1]
    rw [h1, hs, ← RootPairing.pairing_reflectionPerm, RootPairing.pairing_reflectionPerm_self_right]
  have hAdX : adjoint G' k Hc' (X s) = ((c ^ (-p'.rootDatum.pairing r j₀) : kˣ) : k) • X s := by
    rw [hHc'def, constantPoint_cocharacterPointAt p'.inclusion,
      adjoint_torusPoint p'.inclusion (hXw s), characterValue_unitPoint, hpair]
  have hHcX : adjoint G k Hc (Lie.targetMapLinear A k (X s)) = Lie.targetMapLinear A k
      (((c ^ (-p'.rootDatum.pairing r j₀) : kˣ) : k) • X s) := by
    rw [← hAdX, SplitExistence.targetMapLinear_adjoint, hHc'A]
  refine ⟨ε₁ * ε' * ε₂, Lie.targetMapLinear_injective A k ?_⟩
  rw [hmain, hUeq, hU'eq, map_smul, map_smul, hHcX]
  simp only [map_smul, smul_smul]
  congr 1
  push_cast
  ring

end Reflection

end Langlands.Endoscopy.Weighted.PinnedRankOne

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

local instance finiteTypeBaseChange {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace Chart

variable {M : Chart S P} {C : Chart R P} {h : R ⊆ S} {j : C.G ⟶ M.G}

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_comp_hom {G H : GroupScheme (Spec (CommRingCat.of K))}
    (z : rationalPoints G) (φ : G ⟶ H) :
    AffineWeil.sectionsCoeffEquiv K H (z ≫ φ.hom.hom) =
      AffineWeil.sectionsCoeffEquiv K G z ≫ φ.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

/-- Under a restriction of charts, the ambient chart torus is the chart torus of the subgroup
followed by the subgroup inclusion, up to an isomorphism of the pinned tori. -/
theorem Restricts.exists_torusIso (hj : M.Restricts C h j) :
    ∃ e : M.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus,
      CommGroupScheme.groupHom e.hom ≫ C.p.toSplitPinning.inclusion ≫
        (((BC).obj C.G).innerIso (sectionOver K C.g)).hom ≫ (BC).map j = M.torusIncl := by
  let t := hj.subsystem.torusLift
  have hmono : Mono ((BC).map j).hom.hom :=
    (hj.closed.baseChange (algebraBaseMap F K)).mono_overHom
  have : Smooth M.p.toSplitPinning.torus.toGrp.X.hom := M.p.toSplitPinning.isSplitTorus.smooth
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.toSplitPinning.isSplitTorus.smooth
  have hrat : ∀ x : Langlands.AlgebraicGeometry.PointTopology.RationalPoint K
      M.p.toSplitPinning.torus.toGrp.X, ∃ y : Langlands.AlgebraicGeometry.PointTopology.RationalPoint
        K C.p.toSplitPinning.torus.toGrp.X, x ≫ t.val.hom.hom = y ≫ C.torusIncl.hom.hom := by
    intro x
    obtain ⟨b, hb, -⟩ := hj.torus (AffineWeil.sectionsCoeffEquiv K _ x)
    refine ⟨(AffineWeil.sectionsCoeffEquiv K _).symm b, ?_⟩
    rw [← cancel_mono ((BC).map j).hom.hom, Category.assoc, Category.assoc,
      ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, t.property.2]
    apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj M.G)).injective
    apply (Lie.affineBaseChangeEquiv F K M.G K).injective
    rw [sectionsCoeffEquiv_comp_hom, sectionsCoeffEquiv_comp_hom, MulEquiv.apply_symm_apply,
      Grp.comp_hom_hom, ← Category.assoc, affineBaseChangeEquiv_comp_baseChange, ← point_eq,
      ← point_eq, hb]
  obtain ⟨f, hf⟩ := C.isMaximalSplitTorus_torusIncl.exists_factor_of_rationalPoints
    M.p.toSplitPinning.isSplitTorus t.val hrat
  have : IsIso f := t.property.1.2 _ _ C.isMaximalSplitTorus_torusIncl.1 f hf
  refine ⟨CommGroupScheme.isoOfGroupIso (asIso f), ?_⟩
  rw [← Category.assoc _ _ ((BC).map j)]
  change f ≫ C.torusIncl ≫ (BC).map j = M.torusIncl
  rw [← Category.assoc, hf, t.property.2]

/-- The placement of the subgroup pinning of a restricted chart, with its own conjugator. -/
def Restricts.placement (hj : M.Restricts C h j) : M.Placement j where
  p := C.p
  g := C.g
  e := hj.exists_torusIso.choose
  square := hj.exists_torusIso.choose_spec

theorem Restricts.placement_square (hj : M.Restricts C h j) :
    C.p.toSplitPinning.inclusion ≫ hj.placement.pinnedMap =
      CommGroupScheme.groupHom hj.placement.e.inv ≫ M.p.toSplitPinning.inclusion := by
  rw [← hj.placement.pinnedMap_square, ← Category.assoc, ← Category.assoc]
  change _ = (CommGroupScheme.groupHom (hj.placement.e.inv ≫ hj.placement.e.hom) ≫ _) ≫ _
  rw [Iso.inv_hom_id, show CommGroupScheme.groupHom (𝟙 _) = 𝟙 _ from rfl, Category.id_comp]
  rfl

/-- In the pinned frames, the subgroup inclusion carries the raw root vectors of the subgroup
chart to those of the ambient chart. -/
theorem Restricts.pinnedMap_raw (hj : M.Restricts C h j) (a : R) :
    Lie.targetMapLinear hj.placement.pinnedMap K (C.raw a) = M.raw (Set.inclusion h a) := by
  apply (Placement.move M.g).injective
  rw [Placement.move_pinnedMap, Placement.move_apply, Placement.move_apply]
  exact hj.map_root a

/-- **Simple reflections of a chart normalized by words.** If a chart inherits word vectors from
an ambient chart and the order of its Weyl group is invertible in the residue field, then for
every family of Kostant root maps the simple lifts scale the chart's root vectors with factors
of valuation `-⟨l, j^∨⟩` times that of the pinned factor. -/
theorem reflectionScaling_of_normalizedBy (C : Chart R P) {w : Words S} (hC : C.NormalizedBy w)
    (hW : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k))
    (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)) : C.ReflectionScaling m := by
  obtain ⟨M, h, j, ⟨bM, mM, -, hraw⟩, hj⟩ := hC
  have hWK := isUnit_natCast_separableClosure A hW
  have : Infinite K := infinite_of_isSepClosed K
  have : Mono hj.placement.pinnedMap.hom.hom := hj.placement.mono hj.subsystem
  have hmem (l : C.p.toSplitPinning.rootIndex) : C.raw (C.L.index l) ∈
      weightSpace C.p.toSplitPinning.inclusion (C.p.toSplitPinning.rootDatum.root l) := by
    have hl := C.mem (C.L.index l)
    rwa [C.L.root l] at hl
  have hX (l : C.p.toSplitPinning.rootIndex) :
      Lie.targetMapLinear hj.placement.pinnedMap K (C.raw (C.L.index l)) =
        adjoint ((BC).obj M.G) K
          (((w.word (Set.inclusion h (C.L.index l))).map bM).map mM.simpleLift).prod
          (M.p.toSplitPinning.pinning.rootVector (bM (w.start (Set.inclusion h (C.L.index l))))) := by
    rw [hj.pinnedMap_raw, hraw, List.map_map]
    rfl
  intro j₀ c hc l
  obtain ⟨ε, hε⟩ := PinnedRankOne.adjoint_simpleLift_eq m mM
    (PinnedOrbit.two_ne_zero hWK j₀.val) (exists_ne_zero_one_add_ne_zero K)
    hj.placement.pinnedMap hj.placement.e.symm hj.placement_square
    (fun l => C.raw (C.L.index l)) hmem
    (fun l => (w.word (Set.inclusion h (C.L.index l))).map bM)
    (fun l => bM (w.start (Set.inclusion h (C.L.index l)))) hX j₀ c hc l
  set u : Kˣ := Units.map (Int.castRingHom K).toMonoidHom ε with hu
  have huu : u * u = 1 := by rw [hu, ← map_mul, Int.units_mul_self, map_one]
  refine ⟨u * c ^ (-C.p.toSplitPinning.rootDatum.pairing l j₀), ?_, ?_⟩
  · rw [hε, hu, Units.val_mul, Units.coe_map]
    rfl
  · rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have h1 := congrArg (fun z => unitOrd (Additive.ofMul z)) huu
    simp only [ofMul_mul, map_add, ofMul_one, map_zero] at h1
    linarith

end Chart

end Langlands.Endoscopy.Weighted.Facet

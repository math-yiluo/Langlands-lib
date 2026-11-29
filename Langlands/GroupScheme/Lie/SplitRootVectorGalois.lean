import Langlands.GroupScheme.Lie.SplitRootVector
import Langlands.GroupScheme.Lie.TangentGaloisTransport
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Mathlib.LinearAlgebra.DFinsupp

/-! # Galois invariance of split root lines -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

section LieWeights

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The actual tangent of a torus acts on each adjoint weight space by
scalars. -/
theorem exists_lie_targetMap_eq_smul_of_mem_weightSpace
    (t : T.toGrp ⟶ G) {x : Additive (lieKernel G k)}
    {α : characterLattice T} (hx : x ∈ weightSpace t α) (v : lieKernel T.toGrp k) :
    ∃ c : k, ⁅Additive.ofMul (targetMap t k v), x⁆ = c • x := by
  let C := finiteCoordinates G
  let e := C.equiv (CommAlgCat.of (CommRingCat.of k) k)
  refine ⟨(characterValue α v.val : DualNumber k).snd, e.injective ?_⟩
  rw [map_smul, ← adjointDifferentialLieHom_apply_bracket C]
  exact adjointDifferentialFamily_targetMap_of_mem_weightSpace C t hx v

/-- In characteristic zero a nonzero simultaneous eigenvector for the
cocharacters of a split torus belongs to a single algebraic weight space. -/
theorem exists_mem_weightSpace_of_lieEigenvector [CharZero k]
    (t : T.toGrp ⟶ G) (hT : IsSplitTorus T.toGrp) {x : Additive (lieKernel G k)}
    (hx : x ≠ 0)
    (heig : ∀ ν : cocharacterLattice T, ∃ c : k,
      ⁅cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t), x⁆ = c • x) :
    ∃ α : characterLattice T, x ∈ weightSpace t α := by
  classical
  let L := Additive (lieKernel G k)
  have : Module.IsTorsionFree k L := DivisionSemiring.to_moduleIsTorsionFree
  let W := weightSpace t
  have hI := isInternal_weightSpace_of_isSplitTorus k G T hT t
  obtain ⟨f, hf, hfSum⟩ := (Submodule.mem_iSup_iff_exists_finsupp W x).mp
    (hI.submodule_iSup_eq_top.symm ▸ show x ∈ (⊤ : Submodule k L) from Submodule.mem_top)
  have hSum : (∑ a ∈ f.support, f a) = x := hfSum
  have hSame (ν : cocharacterLattice T) (a b : characterLattice T)
      (ha : a ∈ f.support) (hb : b ∈ f.support) :
      latticePairing T a ν = latticePairing T b ν := by
    obtain ⟨c, hc⟩ := heig ν
    let H := cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t)
    let m (a : characterLattice T) : k := latticePairing T a ν
    have he (a : characterLattice T) : ⁅H, f a⁆ = m a • f a :=
      lie_cocharacterLieVector_of_mem_torusWeight t ν a (hf a)
    have hs : (∑ a ∈ f.support, m a • f a) = ∑ a ∈ f.support, c • f a := by
      calc
        _ = ∑ a ∈ f.support, ⁅H, f a⁆ := Finset.sum_congr rfl (fun a _ => (he a).symm)
        _ = ⁅H, x⁆ := by rw [← lie_sum, hSum]
        _ = c • x := hc
        _ = _ := by rw [← Finset.smul_sum, hSum]
    have hcoeff := (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hI.submodule_iSupIndep f.support
      (fun a => m a • f a) (fun a => c • f a)
      (fun a _ => ⟨(W a).smul_mem _ (hf a), (W a).smul_mem _ (hf a)⟩) hs
    have ha' : m a = c := smul_left_injective (R := k) (M := L) (Finsupp.mem_support_iff.mp ha) (hcoeff a ha)
    have hb' : m b = c := smul_left_injective (R := k) (M := L) (Finsupp.mem_support_iff.mp hb) (hcoeff b hb)
    exact Int.cast_injective (ha'.trans hb'.symm)
  have hOne (a b : characterLattice T) (ha : a ∈ f.support) (hb : b ∈ f.support) : a = b := by
    apply hT.isPerfPair_latticePairing.bijective_left.injective
    ext ν
    exact hSame ν a b ha hb
  obtain ⟨a, ha⟩ : f.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun he => hx ?_
    simpa only [he, Finset.sum_empty] using hSum.symm
  have he : f.support = {a} := by
    ext b
    simpa only [Finset.mem_singleton] using
      (show b ∈ f.support ↔ b = a from ⟨fun hb => hOne b a hb ha, fun h => h.symm ▸ ha⟩)
  rw [he, Finset.sum_singleton] at hSum
  exact ⟨a, hSum ▸ hf a⟩

end LieWeights

private theorem isExtremal_semilinear {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (τ : F ≃+* F)
    (e : letI := RingHomInvPair.of_ringEquiv τ
      letI := RingHomInvPair.symm (τ : F →+* F) (τ.symm : F →+* F)
      L ≃ₛₗ[(τ : F →+* F)] L)
    (he : ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆) {x : L} (hx : Langlands.Lie.IsExtremal F x) :
    Langlands.Lie.IsExtremal F (e x) := by
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.symm (τ : F →+* F) (τ.symm : F →+* F)
  obtain ⟨c, hc⟩ := hx
  let f : L →ₗ[F] F := τ.toSemilinearEquiv.toLinearMap.comp (c.comp e.symm.toLinearMap)
  refine ⟨f, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  have heq := congrArg e (hc y)
  rw [he, he, map_smulₛₗ] at heq
  have hf : f (e y) = τ (c y) := by
    change τ.toSemilinearEquiv (c (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [hf]
  exact heq

private theorem inSplitRootLine_semilinear_of_tangentTransport
    {k : Type u} [Field k] [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (τ : k ≃+* k)
    (e : letI := RingHomInvPair.of_ringEquiv τ
      letI := RingHomInvPair.symm (τ : k →+* k) (τ.symm : k →+* k)
      Additive (lieKernel G k) ≃ₛₗ[(τ : k →+* k)] Additive (lieKernel G k))
    (he : ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆) (hG : IsSemisimple G)
    (t : T.toGrp ⟶ G) (t' : T'.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (hT' : IsSplitTorus T'.toGrp)
    (ht : IsMaximalTorus t) (ht' : IsMaximalTorus t')
    (htan : ∀ z, e z ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range t') ↔
      z ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range t))
    {x : Additive (lieKernel G k)} {α : characterLattice T} (hx0 : x ≠ 0)
    (hx : x ∈ weightSpace t α) (hExt : Langlands.Lie.IsExtremal k x) : InSplitRootLine (e x) := by
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.symm (τ : k →+* k) (τ.symm : k →+* k)
  have hx0' : e x ≠ 0 := fun h => hx0 (e.injective (h.trans e.map_zero.symm))
  have hEigen (ν : cocharacterLattice T') : ∃ c : k,
      ⁅cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t'), e x⁆ = c • e x := by
    let z := cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t')
    have hz : z ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range t') := by
      rw [RelativeRoot.mem_tangentSubmodule]
      apply SubgroupFunctor.mem_range.mpr
      refine ⟨(targetMap (CommGroupScheme.groupHom ν) k (gmInfinitesimal 1)).val, ?_⟩
      change ((gmInfinitesimal (k := k) 1).val ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫
        t'.hom.hom = (gmInfinitesimal (k := k) 1).val ≫ (CommGroupScheme.groupHom ν ≫ t').hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    obtain ⟨z₀, hz₀⟩ := e.surjective z
    have hz₁ := (htan z₀).mp (hz₀.symm ▸ hz)
    let := hT.isAffineHom
    let : Mono t.hom.hom := ht.2.1.mono_overHom
    rw [RelativeRoot.tangentSubmodule_range t] at hz₁
    obtain ⟨v, hv⟩ := hz₁
    obtain ⟨s, hs⟩ := exists_lie_targetMap_eq_smul_of_mem_weightSpace t hx v.toMul
    change ⁅targetMapLinear t k v, x⁆ = s • x at hs
    refine ⟨τ s, ?_⟩
    change ⁅z, e x⁆ = τ s • e x
    rw [← hz₀, ← he, ← hv, hs]
    exact e.map_smulₛₗ s x
  obtain ⟨β, hβ⟩ := exists_mem_weightSpace_of_lieEigenvector t' hT' hx0' hEigen
  refine ⟨T', t', hT', ht', β, ⟨?_, ?_⟩, hβ⟩
  · rintro rfl
    exact not_mem_zeroWeight_of_isExtremal hG t' hT' ht' hx0' (isExtremal_semilinear τ e he hExt) hβ
  · intro hbot
    exact hx0' ((Submodule.mem_bot k).mp (hbot ▸ hβ))

private theorem isMaximalTorus_baseChange_of_split {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t)
    (a : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F)) :
    IsMaximalTorus (T := (CommGroupScheme.baseChange a).obj T) ((GroupScheme.baseChange a).map t) := by
  apply isMaximalTorus_of_torusCentralizer_eq (hT.baseChange a).isTorus (ht.2.1.baseChange a)
  rw [torusCentralizer_baseChange, maximalTorusCentralizer F G hG T t ht,
    SubgroupFunctor.range_baseChangeHom]

section Galois

variable (k K : Type u) [Field k] [Field K] [CharZero K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "V" => Additive (lieKernel GK K)

private local instance : IsAffineHom (GK).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private local instance : LocallyOfFiniteType (GK).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [CharZero K] in
private theorem exists_galoisTransport_maximalSplitTorus (hH : IsConnectedReductive GK)
    (σ : K ≃ₐ[k] K) {T : CommGroupScheme (Spec (CommRingCat.of K))} (t : T.toGrp ⟶ GK)
    (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t) :
    ∃ (T' : CommGroupScheme (Spec (CommRingCat.of K))) (t' : T'.toGrp ⟶ GK),
      IsSplitTorus T'.toGrp ∧ IsMaximalTorus t' ∧
        SubgroupFunctor.galoisTransport k K G σ (SubgroupFunctor.range t) =
          SubgroupFunctor.range t' := by
  let a := galoisBaseMap k K σ
  let T' := (CommGroupScheme.baseChange a).obj T
  let t₀ := (GroupScheme.baseChange a).map t
  let d := descentBaseChangeIso b a (galoisBaseMap_over k K σ) G
  have ht₀ := isMaximalTorus_baseChange_of_split hH t hT ht a
  exact ⟨T', t₀ ≫ d.hom, hT.baseChange a, ht₀.comp_iso d,
    SubgroupFunctor.descentTransport_range b a _ G t⟩

/-- Coefficient Galois automorphisms preserve the property of lying in a
root line of some split maximal torus. -/
theorem InSplitRootLine.galois (hH : IsSemisimple GK)
    (p : SplitPinning GK)
    (hsym : ∀ i j : p.base.support, p.rootDatum.pairing i.val j.val =
      p.rootDatum.pairing j.val i.val) (σ : K ≃ₐ[k] K) {x : V}
    (hx : InSplitRootLine x) : InSplitRootLine (baseChangeGaloisEquiv k K G σ x) := by
  let τ : K ≃+* K := σ.toRingEquiv
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.symm (τ : K →+* K) (τ.symm : K →+* K)
  let e : V ≃ₛₗ[(τ : K →+* K)] V := baseChangeGaloisEquiv k K G σ
  have he (x y : V) : e ⁅x, y⁆ = ⁅e x, e y⁆ := baseChangeGaloisEquiv_lie k K σ G x y
  have he0 : e (0 : V) = 0 := e.map_zero
  change InSplitRootLine (e x)
  by_cases hx0 : x = 0
  · simpa only [hx0, he0] using hx
  have hExt := hx.isExtremal p hsym hx0
  obtain ⟨T, t, hT, ht, α, _, hx⟩ := hx
  obtain ⟨T', t', hT', ht', hRange⟩ :=
    exists_galoisTransport_maximalSplitTorus k K G hH.isConnectedReductive σ t hT ht
  have htan (z : V) : e z ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range t') ↔
      z ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range t) :=
    hRange ▸ mem_tangentSubmodule_galoisTransport k K σ G (SubgroupFunctor.range t) z
  exact inSplitRootLine_semilinear_of_tangentTransport τ e he hH t t' hT hT' ht ht'
    htan hx0 hx hExt

/-- A split root line is carried to a split root line under the actual
semilinear coefficient action on the Lie algebra. -/
def SplitRootLineGaloisStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [CharZero K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    IsSemisimple H → ∀ (p : SplitPinning H),
      (∀ i j : p.base.support, p.rootDatum.pairing i.val j.val =
        p.rootDatum.pairing j.val i.val) → ∀ (σ : K ≃ₐ[k] K) (x : Additive (lieKernel H K)),
        InSplitRootLine x → InSplitRootLine (baseChangeGaloisEquiv k K G σ x)

theorem splitRootLineGalois : SplitRootLineGaloisStatement.{u} := by
  intro k K _ _ _ _ G _ _
  dsimp only
  intro hG p hsym σ x hx
  exact hx.galois k K G hG p hsym σ

end Galois
end Langlands.GroupScheme.Lie

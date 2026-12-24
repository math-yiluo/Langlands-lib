import Langlands.Endoscopy.Weighted.AssociatedCocharacterWeights
import Langlands.Endoscopy.Weighted.AssociatedCocharacterData
import Langlands.Endoscopy.Weighted.EigenvectorContraction
import Langlands.Endoscopy.Weighted.AdjointExponentialProof
import Langlands.Endoscopy.Weighted.RegularCurveAdRigidityProof
import Langlands.Endoscopy.Weighted.WordParabolicComparison
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.Lie.TangentGaloisTransport
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Endoscopy.Weighted.GradedJacobsonMorozovProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction

/-! # Associated cocharacters from geometric exponential data -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction

section BaseZero

attribute [local instance] baseChange_isAffineHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem lieBaseChange_zero (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    lieBaseChange k L G 0 = 0 := by
  unfold lieBaseChange
  rw [(lieKernelMapLinear G (Algebra.ofId k L)).map_zero]
  exact (Lie.kernelBaseChangeLinearEquiv k L G L).symm.map_zero

end BaseZero

section Zero

attribute [local instance] baseChange_isAffineHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem comp_trivial {S : Scheme.{u}} {G H J : GroupScheme S} (f : H ⟶ J) :
    (0 : G ⟶ H) ≫ f = 0 := by
  apply (CentralRigidity.hom_eq_one_iff_eq_zero _).mp
  rw [Grp.comp_hom_hom, CentralRigidity.zero_hom_hom, MonObj.one_comp]

theorem transport_trivial {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    (G : GroupScheme B) : transportCocharacter b a ha G 0 = 0 := by
  apply hom_ext_points
  intro T x
  apply (baseChangePointsEquiv b G T).injective
  rw [transportCocharacter_points]
  simp only [CentralRigidity.zero_hom_hom, MonObj.comp_one, map_one]

theorem weightSpace_trivial (L : Type u) [Field L]
    (H : GroupScheme (Spec (CommRingCat.of L))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (i : ℤ) (hi : i < 0)
    (c : Additive (lieKernel H L))
    (hc : c ∈ weightSpace (0 : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ H)
      (Gm.powerHom (Spec (CommRingCat.of L)) i)) : c = 0 := by
  let φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ H := 0
  have hne : Gm.powerHom (Spec (CommRingCat.of L)) i ≠ 0 := by
    rw [← map_zero (Gm.powerHom (Spec (CommRingCat.of L)))]
    exact (Gm.powerHom_injective L).ne hi.ne
  have hc0 : c ∈ weightSpace φ 0 := by
    rw [weightSpace_zero_eq_top_of_isCentral φ CentralRigidity.isCentral_zero]
    trivial
  exact Submodule.disjoint_def.mp (weightSpace_disjoint isSplitTorus_gm φ hne) c hc hc0

theorem associatedCocharacterData_zero (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) : IsAssociatedCocharacterData k L G 0 0 := by
  let b := algebraBaseMap k L
  let H := (GroupScheme.baseChange b).obj G
  let : Smooth G.X.hom := hG.smooth
  let : LocallyOfFiniteType H.X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom b)
    infer_instance
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lieBaseChange_zero]
    exact Submodule.zero_mem _
  · intro i hi c hc _
    exact weightSpace_trivial L H i hi c hc
  · intro α _
    exact ⟨1, Subgroup.one_mem _, (comp_trivial α.hom).trans (comp_trivial _).symm⟩
  · intro σ
    exact ⟨1, Subgroup.one_mem _, (transport_trivial b _ (galoisBaseMap_over k L σ) G).trans
      (comp_trivial _).symm⟩

end Zero

section GaloisCurve

set_option backward.isDefEq.respectTransparency false
attribute [local instance] baseChange_isAffineHom
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  (G : GroupScheme (Spec (CommRingCat.of k))) (σ : L ≃ₐ[k] L)
local notation "G_L" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k L)) G

def curveAut : MulAut (Lie.AffinePoints G_L L) :=
  (Lie.affineBaseChangeEquiv k L G L).trans
    ((G.affinePointAut σ).trans (Lie.affineBaseChangeEquiv k L G L).symm)

theorem curveAut_apply (x : Lie.AffinePoints G_L L) :
    Lie.affineBaseChangeEquiv k L G L (curveAut k L G σ x) =
      Lie.affineMap G σ.toAlgHom (Lie.affineBaseChangeEquiv k L G L x) := by
  unfold curveAut
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem curveAut_polynomial {f : L → Lie.AffinePoints G_L L} (hf : IsPolynomialCurve f) :
    IsPolynomialCurve (fun a => curveAut k L G σ (f (σ.symm a))) := by
  obtain ⟨p, hp⟩ := hf
  let q := (Lie.affineBaseChangeEquiv k L G (Polynomial L)).symm
    (Lie.affineMap G (Polynomial.mapAlgHom σ.toAlgHom) (Lie.affineBaseChangeEquiv k L G _ p))
  refine ⟨q, fun a => ?_⟩
  have he : ((Polynomial.aeval a).restrictScalars k).comp (Polynomial.mapAlgHom σ.toAlgHom) =
      σ.toAlgHom.comp ((Polynomial.aeval (σ.symm a)).restrictScalars k) := by
    apply AlgHom.toRingHom_injective
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.aeval a (Polynomial.map σ.toRingHom (Polynomial.C c)) =
        σ (Polynomial.aeval (σ.symm a) (Polynomial.C c))
      simp
    · change Polynomial.aeval a (Polynomial.map σ.toRingHom Polynomial.X) =
        σ (Polynomial.aeval (σ.symm a) Polynomial.X)
      simp
  apply (Lie.affineBaseChangeEquiv k L G L).injective
  simp only [q, curveAut_apply, ← hp, Lie.affineBaseChangeEquiv_naturality,
    MulEquiv.apply_symm_apply, ← Lie.affineMap_comp, he]

variable [IsAffineHom G.X.hom]

theorem curveAut_adjoint (x : Lie.AffinePoints G_L L) (z : Additive (lieKernel G_L L)) :
    Lie.baseChangeGaloisEquiv k L G σ (adjoint G_L L x z) =
      adjoint G_L L (curveAut k L G σ x) (Lie.baseChangeGaloisEquiv k L G σ z) := by
  apply (Lie.kernelBaseChangeLinearEquiv k L G L).injective
  rw [Lie.baseChangeGaloisEquiv_apply, Lie.baseChangeGaloisEquiv_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, curveAut_apply, adjoint_naturality]

theorem galois_lieBaseChange (X : Additive (lieKernel G k)) :
    Lie.baseChangeGaloisEquiv k L G σ (lieBaseChange k L G X) = lieBaseChange k L G X := by
  rw [Lie.baseChangeGaloisEquiv_apply, lieBaseChange, LinearEquiv.apply_symm_apply,
    Lie.lieKernelMapLinear_base_fixed]

set_option maxRecDepth 8192 in
theorem curveAut_exponential [IsAlgClosed L] [LocallyOfFiniteType G.X.hom]
    (hR : RegularCurveAdRigidityStatement.{u}) (hG : IsConnectedReductive G_L)
    (hp : 3 < ringChar L) {X : Additive (lieKernel G k)} {f : L → Lie.AffinePoints G_L L}
    (hf : IsAdjointExponential (lieBaseChange k L G X) f) (a : L) :
    curveAut k L G σ (f (σ.symm a)) = f a := by
  suffices he : (fun a => curveAut k L G σ (f (σ.symm a))) = f from congrFun he a
  apply hR L G_L hG hp _ _ (curveAut_polynomial k L G σ hf.1.1) hf.1.1
  · simp only [map_zero, IsAdditiveCurve.zero hf.1, map_one]
  intro b
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (Lie.baseChangeGaloisEquiv k L G σ).surjective z
  have hi := exponential_intertwine hf hf σ.toRingHom 1
    (Lie.baseChangeGaloisEquiv k L G σ).toAddEquiv.toAddMonoidHom
    (fun c x => (Lie.baseChangeGaloisEquiv k L G σ).map_smulₛₗ c x)
    (fun x => by
      change Lie.baseChangeGaloisEquiv k L G σ ⁅lieBaseChange k L G X,x⁆ =
        (1 : L) • ⁅lieBaseChange k L G X,Lie.baseChangeGaloisEquiv k L G σ x⁆
      rw [Lie.baseChangeGaloisEquiv_lie k L σ G (lieBaseChange k L G X) x,
        galois_lieBaseChange k L G σ X, one_smul]) (σ.symm b) y
  change Lie.baseChangeGaloisEquiv k L G σ (adjoint G_L L (f (σ.symm b)) y) =
    adjoint G_L L (f (1 * σ (σ.symm b))) (Lie.baseChangeGaloisEquiv k L G σ y) at hi
  rw [curveAut_adjoint, one_mul, AlgEquiv.apply_symm_apply] at hi
  exact hi

end GaloisCurve

section GaloisWord

set_option backward.isDefEq.respectTransparency false
attribute [local instance] baseChange_isAffineHom

theorem cocharacterValue_ext {K : Type u} [Field K] [IsAlgClosed K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {φ ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H}
    (h : ∀ t : Kˣ, cocharacterValue φ t = cocharacterValue ψ t) : φ = ψ := by
  have : Smooth (Gm (Spec (CommRingCat.of K))).X.hom := smooth_gm _
  have : IsReduced (Gm (Spec (CommRingCat.of K))).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (Gm (Spec (CommRingCat.of K))).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  have hself : Spec.algebraMap K K = 𝟙 (Spec (CommRingCat.of K)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  rw [← hself]
  intro x
  obtain ⟨t, rfl⟩ := (Gm.affinePointsEquiv (Spec.algebraMap K K)).symm.surjective x
  exact h t

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  (G : GroupScheme (Spec (CommRingCat.of k))) (σ : L ≃ₐ[k] L)
local notation "G_L" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k L)) G

theorem affine_cocharacterValue (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ G_L) (t : Lˣ) :
    Lie.affineBaseChangeEquiv k L G L (cocharacterValue φ t) = G.affineCocharacterValue φ t := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, affineCocharacterValue_left, cocharacterValue, Over.comp_left]
  have hself : Spec.algebraMap L L = 𝟙 (Spec (CommRingCat.of L)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap L L)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let F : (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L)) →
      (Spec (CommRingCat.of L) ⟶ (Gm (Spec (CommRingCat.of L))).X.left) := fun a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L) =>
    ((Gm.affinePointsEquiv a).symm t).left
  exact congrArg (fun x => (x ≫ φ.hom.hom.left) ≫ Limits.pullback.fst G.X.hom (algebraBaseMap k L))
    (congrArg F hself)

theorem curveAut_cocharacterValue (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ G_L) (t : Lˣ) :
    cocharacterValue (transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ)
      (galoisBaseMap_over k L σ) G φ) t =
      curveAut k L G σ (cocharacterValue φ (Units.map σ.symm.toMonoidHom t)) := by
  apply (Lie.affineBaseChangeEquiv k L G L).injective
  rw [curveAut_apply, affine_cocharacterValue, affine_cocharacterValue]
  exact G.affineCocharacterValue_transport σ φ (galoisBaseMap_over k L σ) t

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAlgClosed L]

theorem curveAut_weylWord (hR : RegularCurveAdRigidityStatement.{u}) (hG : IsConnectedReductive G_L)
    (hp : 3 < ringChar L) {X Y : Additive (lieKernel G k)} {f g : L → Lie.AffinePoints G_L L}
    (hf : IsAdjointExponential (lieBaseChange k L G X) f)
    (hg : IsAdjointExponential (lieBaseChange k L G Y) g) (t : Lˣ) :
    curveAut k L G σ (weylWord f g (Units.map σ.symm.toMonoidHom t)) = weylWord f g t := by
  have he : (↑(Units.map σ.symm.toMonoidHom t) : L) = σ.symm (t : L) := rfl
  have ht : -((σ.symm (t : L))⁻¹) = σ.symm (-(t : L)⁻¹) := by rw [map_neg, map_inv₀]
  rw [weylWord, he, map_mul, map_mul, ht,
    curveAut_exponential k L G σ hR hG hp hf, curveAut_exponential k L G σ hR hG hp hg]
  rfl

theorem galois_word (hR : RegularCurveAdRigidityStatement.{u}) (hG : IsConnectedReductive G_L)
    (hp : 3 < ringChar L) {X Y : Additive (lieKernel G k)} {f g : L → Lie.AffinePoints G_L L}
    (hf : IsAdjointExponential (lieBaseChange k L G X) f)
    (hg : IsAdjointExponential (lieBaseChange k L G Y) g)
    {φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ G_L} (hw : IsWeylWordCocharacter f g φ) :
    transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ) (galoisBaseMap_over k L σ) G φ = φ := by
  apply cocharacterValue_ext
  intro t
  have he := curveAut_weylWord k L G σ hR hG hp hf hg
  have h1 := he 1
  rw [map_one] at h1
  rw [curveAut_cocharacterValue, (hw.2.2 _).1, map_mul, map_inv, he, h1, (hw.2.2 t).1]

end GaloisWord

section RationalTriple

set_option backward.isDefEq.respectTransparency false
attribute [local instance] baseChange_isAffineHom
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  (G : GroupScheme (Spec (CommRingCat.of k)))
local notation "G_L" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k L)) G

theorem splitRank_le_geometric [Algebra.IsAlgebraic k L] :
    splitRank G_L ≤ splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) := by
  let e : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let c := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : c ≫ algebraBaseMap k L = toAlgebraicClosure k := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact e.commutes x
  let E : (GroupScheme.baseChange c).obj G_L ≅
      (GroupScheme.baseChange (toAlgebraicClosure k)).obj G :=
    (baseChangeCompIso (algebraBaseMap k L) c G).symm ≪≫
      eqToIso (congrArg (fun b => (GroupScheme.baseChange b).obj G) he)
  refine iSup_le fun I => iSup_le fun hI => iSup_le fun i => iSup_le fun hi => ?_
  exact card_le_splitRank I _ (((hi.baseChange c).iso_comp (splitTorus.baseChangeIso c I).symm).comp_iso E)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxRecDepth 8192 in
theorem lieBaseChange_triple {D X Y : Additive (lieKernel G k)} (tr : IsSl2Triple D X Y) :
    IsSl2Triple (lieBaseChange k L G D) (lieBaseChange k L G X) (lieBaseChange k L G Y) := by
  let T := (Lie.kernelFieldExtension (K := L) G).toAdditive
  have hne : T D ≠ 0 := by
    intro hd
    apply tr.h_ne_zero
    apply Lie.lieKernelMapLinear_base_injective k L G
    change (Lie.kernelBaseChangeLinearEquiv k L G L).symm (lieKernelMapLinear G (Algebra.ofId k L) D) = 0 at hd
    rw [← (Lie.kernelBaseChangeLinearEquiv k L G L).symm.map_zero] at hd
    rw [map_zero]
    exact (Lie.kernelBaseChangeLinearEquiv k L G L).symm.injective hd
  have hl (x y : Additive (lieKernel G k)) : T ⁅x,y⁆ = ⁅T x,T y⁆ :=
    ContractedAdNilpotence.kernelFieldExtension_lie (K := L) x y
  change IsSl2Triple (T D) (T X) (T Y)
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [← hl, tr.lie_e_f]
  · rw [← hl, tr.lie_h_e_nsmul, map_nsmul]
  · rw [← hl, tr.lie_h_f_nsmul, map_neg, map_nsmul]

theorem contracted_rational_triple (hG : IsConnectedReductive G) {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k))
    (hrank : splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {X : Additive (lieKernel G k)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) (hne : X ≠ 0) :
    3 < ringChar k ∧ ∃ D Y, IsSl2Triple D X Y := by
  obtain ⟨n, hn, hnp⟩ := ContractedAdNilpotence.exists_ad_pow_eq_zero_of_contracted k hG hN hrank ν hX hne
  obtain ⟨z, hz⟩ := mem_range_ad_sq_of_baseChange (AlgebraicClosure k)
    hG.baseChange_toAlgebraicClosure hN hrank ν hX hn (by omega)
  have h2 : 2 < n := by
    by_contra! le
    have he : LieAlgebra.ad k _ X ^ 2 = 0 := by
      calc
        _ = LieAlgebra.ad k _ X ^ (n + (2 - n)) := by rw [Nat.add_sub_of_le le]
        _ = 0 := by rw [pow_add, hn, zero_mul]
    rw [he, LinearMap.zero_apply] at hz
    exact hne hz.symm
  let D := ⁅X,(-2 : k) • z⁆
  have he : ⁅D,X⁆ = (2 : k) • X := by
    have he' : ⁅X,D⁆ = (-2 : k) • X := by
      change LieAlgebra.ad k _ X (LieAlgebra.ad k _ X ((-2 : k) • z)) = _
      rw [map_smul, map_smul, ← Module.End.mul_apply, ← pow_two, hz]
    rw [← lie_skew D X, he', neg_smul, neg_neg]
  exact ⟨by omega, D, Langlands.Algebra.exists_isSl2Triple_of_euler_mem_ad_range_bounded
    hne hn hnp he ⟨(-2 : k) • z, rfl⟩⟩

end RationalTriple

section Assembly

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local instance] baseChange_isAffineHom

theorem associated_of_exponentials (h : AssociatedExponentialStatement.{u}) :
    AssociatedCocharacterDataStatement.{u} := by
  obtain ⟨hc, he, hr, hw⟩ := h
  intro k _ _ G _ hG N hN hrank L _ _ _ _ X hX
  by_cases h0 : X = 0
  · subst X
    exact ⟨0, associatedCocharacterData_zero k L G hG⟩
  have : Smooth G.X.hom := hG.smooth
  have : PerfectField L := Algebra.IsAlgebraic.perfectField k
  have : IsAlgClosed L := IsSepClosed.isAlgClosed_of_perfectField L
  let H := (GroupScheme.baseChange (algebraBaseMap k L)).obj G
  have hH : IsConnectedReductive H := hG.baseChange_fieldPoint _
  have : Smooth H.X.hom := hH.smooth
  obtain ⟨ν, hν⟩ := hX
  obtain ⟨hp, D, Y, tr⟩ := contracted_rational_triple k G hG hN hrank ν hν h0
  have tr' := lieBaseChange_triple k L G tr
  rw [Algebra.ringChar_eq k L] at hp hN
  have hrank' := (splitRank_le_geometric k L G).trans hrank
  have exp (d x : Additive (lieKernel H L)) (hx : ⁅d,x⁆ = (2 : L) • x) :
      ∃ f : L → Lie.AffinePoints H L, IsAdjointExponential x f :=
    he L H hH N hN hp hrank' x (hc L H hH N hN hp hrank' d x hx)
  obtain ⟨f, hf⟩ := exp _ _ (tr'.lie_h_e_smul L)
  obtain ⟨g, hg⟩ := exp _ _ (tr'.symm.lie_h_e_smul L)
  obtain ⟨φ, hφ⟩ := (wordSwap_of_exponentials hr hH hp tr' hf hg).exists_cocharacter hf.1 hg.1 k
  refine ⟨φ, (word_weights hφ hp tr' hf hg).1, fun _ hi _ hz hzx =>
    centralizer_nonneg hφ hp tr' hf hg hi hz hzx, word_aut hr hw hH hp hf hφ, ?_⟩
  intro σ
  refine ⟨1, Subgroup.one_mem _, ?_⟩
  rw [innerIso_one_hom, Category.comp_id]
  exact galois_word k L G σ hr hH hp hf hg hφ

end Assembly

end Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- One associated cocharacter satisfies the weight, centralizer and both conjugacy conditions. -/
theorem associatedCocharacterData : AssociatedCocharacterDataStatement.{u} :=
  AssociatedConstruction.associated_of_exponentials
    ⟨eigenvectorContraction, adjointExponentialExistence, regularCurveAdRigidity,
      wordParabolicComparison⟩

end Langlands.Endoscopy.Weighted.GradedNilpotent

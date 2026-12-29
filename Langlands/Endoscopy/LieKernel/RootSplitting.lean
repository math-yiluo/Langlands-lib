import Langlands.Endoscopy.LieKernel.RootAdjoint
import Langlands.Endoscopy.LieKernel.OrdinaryChangeRoots
import Langlands.Endoscopy.LieKernel.WeilRootChange
import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.SplitRootWeightGaloisCoordinates
import Langlands.GroupScheme.Lie.TorusAdjointRootData

/-! # Adjoint weight splitting over the algebraic closure -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.RootWeil

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis TransferFactor TensorProduct Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G}

local notation "b" => algebraBaseMap F K
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private local instance : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom b)
  infer_instance

theorem extension_act (σ : K ≃ₐ[F] K) (z : K ⊗[F] Space G) :
    Lie.schemeScalarExtension (K := K) G (act σ z) =
      Lie.baseChangeGaloisEquiv F K G σ (Lie.schemeScalarExtension (K := K) G z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [LinearMap.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add, LinearEquiv.map_add]
  | tmul c v =>
    rw [act_tmul, Lie.schemeScalarExtension_tmul, Lie.schemeScalarExtension_tmul, LinearEquiv.map_smulₛₗ,
      Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
      Lie.lieKernelMapLinear_base_fixed]
    rfl

theorem extension_mem (σ : K ≃ₐ[F] K) (j : splitCharacters F K T)
    (z : K ⊗[F] Space G) (hz : Lie.schemeScalarExtension (K := K) G z ∈ weightSpace i_K j) :
    Lie.schemeScalarExtension (K := K) G (act σ z) ∈
      weightSpace i_K (characterLattice.galoisRepresentation F K T σ j) := by
  rw [extension_act]
  have h := RelativeRoot.galois_mem_actionWeightSpace F K
    (AutomorphicAction.conjugation i) σ j (x := Lie.schemeScalarExtension (K := K) G z)
  simp only [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation] at h
  exact h hz

private theorem internal_comap {V V' X : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [DecidableEq X]
    (e : V ≃ₗ[K] V') {U : X → Submodule K V'} (h : DirectSum.IsInternal U) :
    DirectSum.IsInternal (fun j => (U j).comap e.toLinearMap) := by
  let f := (Submodule.orderIsoMapComap e).symm
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.submodule_iSupIndep.map_orderIso f) ?_
  exact (f.map_iSup U).symm.trans ((congrArg f h.submodule_iSup_eq_top).trans f.map_top)

private theorem finrank_comap {V V' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V') (U : Submodule K V') :
    Module.finrank K (U.comap e.toLinearMap) = Module.finrank K U := by
  rw [Submodule.comap_equiv_eq_map_symm, ← (e.symm.submoduleMap _).finrank_eq]

private def from_weights {V V' X : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module K V'] [AddCommGroup X] [DecidableEq X]
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
    (e : K ⊗[F] V ≃ₗ[K] V') (U : X → Submodule K V')
    (hi : DirectSum.IsInternal U) (hs : IsGaloisRootSet ρ R)
    (hr : ∀ j, j ∈ R ↔ j ≠ 0 ∧ U j ≠ ⊥)
    (hl : ∀ j ∈ R, Module.finrank K (U j) = 1)
    (ha : ∀ σ j z, e z ∈ U j → e (act σ z) ∈ U (ρ σ j)) : Splitting V ρ R where
  W j := (U j).comap e.toLinearMap
  internal := internal_comap e hi
  stable := hs
  support j hj hn := by
    let f := (Submodule.orderIsoMapComap e).symm
    have hz : U j = ⊥ := by
      by_contra h
      exact hn ((hr j).mpr ⟨hj, h⟩)
    exact (congrArg f hz).trans f.map_bot
  line j hj := (finrank_comap e (U j)).trans (hl j hj)
  galois := ha

/-- The split weight spaces transported to the scalar extension of the rational Lie algebra. -/
def splitting (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus (T_K).toGrp) :
    Splitting (Space G) (characterLattice.galoisRepresentation F K T) (rootFinset K i) := by
  have hfin := roots_baseChange_finite hG i hT
  exact from_weights (Lie.schemeScalarExtension (K := K) G) (weightSpace i_K)
    (isInternal_weightSpace_of_isSplitTorus K G_K T_K hT i_K)
    (rootFinset_isGaloisRootSet hG hi hT) (fun _ => mem_rootFinset hfin)
    (fun j hj => finrank_splitRootWeight_eq_one F K i hG hi hT ⟨j, (mem_rootFinset hfin).mp hj⟩)
    (extension_mem (i := i))

set_option maxRecDepth 4096

local notation "extG" => Lie.schemeScalarExtension (K := K) G

theorem extension_lie (x y : K ⊗[F] Space G) : extG ⁅x, y⁆ = ⁅extG x, extG y⁆ := by
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [Lie.kernelBaseChangeLinearEquiv_lie]
  simp only [Lie.schemeScalarExtension, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Lie.kernelScalarExtension_lie]

set_option autoImplicit false

variable (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)

include hG hi hT in
theorem value_ne_zero [IsSepClosure F K] (t : lieKernel T.toGrp F)
    (hZ : (Lie.elementCentralizer G (Lie.targetMap i F t)).IsRepresentedBy i) :
    ∀ j ∈ rootFinset K i, chartValue (K := K) (T := T) t j ≠ 0 := by
  intro j hj
  have hm := (mem_rootFinset (roots_baseChange_finite hG i hT)).mp hj
  let p := (RegularCartan.pinning K hG i hi).toSplitPinning
  have h : Set.range p.rootDatum.root = roots p.inclusion :=
    (RegularCartan.pinning K hG i hi).isRootDatum.2.1
  obtain ⟨k, hk⟩ := (Set.ext_iff.mp h j).mpr hm
  exact (congrArg (chartValue (K := K) (T := T) t) hk) ▸
    RegularCartan.rootValue_ne_zero K hG i hi t hZ k

section Differential

variable (K) in
abbrev inclusion (f : T.toGrp ⟶ G) : (T_K).toGrp ⟶ G_K := (GroupScheme.baseChange b).map f

local notation "inclK" => inclusion K i

variable [hAff : IsAffineHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.hom]
  [hMono : Mono (inclusion K i).hom.hom]

local notation "H" => LieHom.range (Lie.targetMapLieHom inclK K)
local notation "d" => Lie.torusWeightDifferential inclK

theorem bracket_weight (Y : H) (j : splitCharacters F K T) (z : K ⊗[F] Space G)
    (hz : z ∈ (splitting hG hi hT).W j) :
    ⁅(extG).symm Y.val, z⁆ = d j Y • z := by
  apply (extG).injective
  rw [extension_lie, LinearEquiv.apply_symm_apply, LinearEquiv.map_smul]
  have hm : extG z ∈ weightSpace inclK j := hz
  exact (LieModule.mem_weightSpace _ _).mp
    (Lie.mem_adjointWeightSpace_of_mem_torusWeightSpace inclK hm) Y

def toral (t : lieKernel T.toGrp F) : H :=
  let y := Additive.ofMul (Lie.kernelFieldExtension (K := K) T.toGrp t)
  ⟨Lie.targetMapLinear inclK K y, ⟨y, rfl⟩⟩

omit [LocallyOfFiniteType G.X.hom] in
theorem value_eq (t : lieKernel T.toGrp F) (j : splitCharacters F K T) :
    chartValue (K := K) (T := T) t j = d j (toral (i := i) t) :=
  (Lie.torusWeightDifferential_targetMap inclK j
    (Additive.ofMul (Lie.kernelFieldExtension (K := K) T.toGrp t))).symm

omit [LocallyOfFiniteType G.X.hom] in
include hAff hMono in
theorem value_zero (t : lieKernel T.toGrp F) : chartValue (K := K) (T := T) t 0 = 0 := by
  rw [value_eq (i := i), Lie.torusWeightDifferential_zero]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
include hAff hMono in
theorem value_neg (t : lieKernel T.toGrp F) (j : splitCharacters F K T) :
    chartValue (K := K) (T := T) t (-j) = -chartValue (K := K) (T := T) t j := by
  rw [value_eq (i := i), value_eq (i := i), Lie.torusWeightDifferential_neg]
  rfl

theorem eigen (t : lieKernel T.toGrp F) (x : Space G) (ht : Lie.targetMap i F t = x.toMul) :
    (splitting hG hi hT).Eigen x (chartValue (K := K) (T := T) t) := by
  have he : (extG).symm (toral (K := K) (i := i) t).val = 1 ⊗ₜ[F] x := by
    apply (extG).injective
    rw [LinearEquiv.apply_symm_apply, Lie.schemeScalarExtension_one_tmul, ← ht,
      Lie.kernelFieldExtension_target]
    rfl
  intro j z hz
  rw [← he, bracket_weight hG hi hT _ j z hz, value_eq (i := i)]

theorem opposite [CharZero K] {B : LinearMap.BilinForm F (Space G)}
    (hs : ∀ t x y : Space G, B ⁅t, x⁆ y = -B x ⁅t, y⁆) : (splitting hG hi hT).Opposite B := by
  intro j k hne x hx y hy
  by_contra hxy
  apply hne
  apply Lie.torusWeightDifferential_injective inclK hT
  rw [Lie.torusWeightDifferential_neg]
  funext Y
  have h := skew_extension hs ((extG).symm Y.val) x y
  rw [bracket_weight hG hi hT Y j x hx, bracket_weight hG hi hT Y k y hy,
    map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  apply mul_right_cancel₀ hxy
  rw [Pi.neg_apply, neg_mul, h, neg_neg]

end Differential

end Langlands.Endoscopy.LieKernel.RootWeil

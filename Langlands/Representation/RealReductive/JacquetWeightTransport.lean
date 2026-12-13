import Langlands.Representation.RealReductive.CartanWeylTransport
import Langlands.Representation.RealReductive.InnerCartanTransport
import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.RegularReflectionOrbit

/-! # A common Cartan identification for all finite-dimensional shifts -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.LieEnvelopingEquiv Langlands.Algebra.HarishChandra
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe s

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H K : LieSubalgebra ℂ L}

private def CommonTransport (H K : LieSubalgebra ℂ L) : Prop :=
  ∃ e : L ≃ₗ⁅ℂ⁆ L, ∀ (V : Type s) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V), ∃ A : CartanModuleTransport d H K, A.e = e

private theorem common_exp (x : L) (hx : (expAd L x) '' (H : Set L) = (K : Set L)) :
    CommonTransport.{s} H K := by
  let b := Module.finBasis ℂ L
  obtain ⟨B, hB, hfix⟩ := exists_exp_ad_lift b x
  have hb : B.toLinearMap = expAd L x := (LinearMap.toMatrix b b).injective
    (hB.trans (toMatrix_expAd b x).symm)
  obtain ⟨u, huin, hu⟩ := exists_mem_innerAutomorphismGroup_val_eq_expAd L x
  let E : L ≃ₗ⁅ℂ⁆ L :=
    { LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ L u with
      map_lie' := by
        intro X Y
        change u.val ⁅X,Y⁆ = ⁅u.val X, u.val Y⁆
        rw [hu, ← hb]
        exact B.map_lie X Y }
  have he : E.toLieHom = B := LieHom.ext fun y => LinearMap.congr_fun (hu.trans hb.symm) y
  refine ⟨E, ?_⟩
  intro V _ _ _ d
  obtain ⟨T, ht⟩ := exists_intertwiner_of_inner d huin
  refine ⟨⟨E, ?_, ?_, T, ht⟩, rfl⟩
  · apply SetLike.coe_injective
    change (↑u : Module.End ℂ L) '' (H : Set L) = _
    rwa [hu]
  · intro z
    apply Subtype.ext
    change LieEnvelopingEquiv.map E.toLieHom z.val = z.val
    rw [he]
    exact hfix z.val fun v => (Subalgebra.mem_center_iff.mp z.property v).symm

private theorem common_transport (hH : IsSplitCartan H) (hK : IsSplitCartan K) :
    CommonTransport.{s} H K := by
  have h := @ExpCartanConjugate.of_isCartan L _ _ _ H K hH.isCartanSubalgebra hK.isCartanSubalgebra
  clear hH hK
  unfold ExpCartanConjugate at h
  induction h with
  | rel H K h => obtain ⟨x, hx⟩ := h; exact common_exp x hx
  | refl H => exact ⟨LieEquiv.refl, fun _ _ _ _ d => ⟨.refl d H, rfl⟩⟩
  | symm _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.symm, ?_⟩
    intro V _ _ _ d
    obtain ⟨A, rfl⟩ := he V d
    exact ⟨A.symm, rfl⟩
  | trans _ _ _ _ _ ih ij =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := ij
    refine ⟨e.trans f, ?_⟩
    intro V _ _ _ d
    obtain ⟨A, rfl⟩ := he V d
    obtain ⟨B, rfl⟩ := hf V d
    exact ⟨A.trans B, rfl⟩

open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof

/-- A Cartan identification chosen at the scalar parameter. It preserves all parameter
characters and transports all finite weight bases, with the same indexing after reordering. -/
theorem exists_jacquet_identification (hH : IsSplitCartan H) (hK : IsSplitCartan K)
    (Λ : H →ₗ[ℂ] ℂ) (lam : K →ₗ[ℂ] ℂ)
    (hc : highestWeightParameterCharacter hH Λ = highestWeightParameterCharacter hK lam) :
    ∃ (e : L ≃ₗ⁅ℂ⁆ L) (hm : H.map e.toLieHom = K),
      let τ := (e.ofSubalgebras H K hm).toLinearEquiv.dualMap
      τ lam = Λ ∧
      (∀ ν, highestWeightParameterCharacter hH (τ ν) = highestWeightParameterCharacter hK ν) ∧
      ∀ (V : Type s) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (I : Type) [Fintype I] (b : Module.Basis I ℂ V)
        (η : I → K →ₗ[ℂ] ℂ), (∀ i (x : K), d x (b i) = η i x • b i) →
        ∃ b' : Module.Basis I ℂ V, ∀ i (x : H), d x (b' i) = τ (η i) x • b' i := by
  obtain ⟨a, ha⟩ := common_transport.{s} hH hK
  obtain ⟨A, rfl⟩ := ha (ULift.{s} ℂ) 0
  obtain ⟨w, hw⟩ := (highestWeightParameterCharacter_eq_iff hK lam (A.formEquiv Λ)).mp
    (hc.symm.trans (A.parameterCharacter hH hK Λ).symm)
  let := hK.isLieAbelian
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift w
  let e := A.e.trans E
  let j := A.e.ofSubalgebras H K A.map_eq
  have he (x : H) : e x = (T (j x) : L) := hE (j x)
  have hm : H.map e.toLieHom = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he ⟨y, hy⟩).symm ▸ (T (j ⟨y, hy⟩)).property
    · intro hx
      obtain ⟨y, hy⟩ := (j.toLinearEquiv.trans T).surjective ⟨x, hx⟩
      exact ⟨y, y.property, (he y).trans (congrArg Subtype.val hy)⟩
  let τ := (e.ofSubalgebras H K hm).toLinearEquiv.dualMap
  have hτ (ν : K →ₗ[ℂ] ℂ) (x : H) : τ ν x = w.val ν (j x) := by
    rw [hT]
    exact congrArg ν (Subtype.ext (he x))
  refine ⟨e, hm, LinearMap.ext (fun x => (hτ lam x).trans ?_), ?_, ?_⟩
  · rw [hw]; exact A.formEquiv_apply Λ x
  · intro ν
    have hν : A.formEquiv (τ ν) = w.val ν := by
      ext y
      obtain ⟨x, rfl⟩ := j.surjective y
      exact (A.formEquiv_apply (τ ν) x).trans (hτ ν x)
    change highestWeightParameterCharacter hH (τ ν) = _
    rw [← A.parameterCharacter hH hK, hν]
    exact ((highestWeightParameterCharacter_eq_iff hK _ _).mpr ⟨w, rfl⟩).symm
  · intro V _ _ _ d I _ b η hb
    obtain ⟨p, hp⟩ := exists_perm_weightBasis b η hb hK w
    obtain ⟨C, hC⟩ := ha V d
    refine ⟨(b.reindex p.symm).map C.T.symm, ?_⟩
    intro i x
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
    change d x (C.T.symm (b (p i))) = τ (η i) x • C.T.symm (b (p i))
    apply C.T.injective
    rw [← C.intertwines, hC, map_smul, C.T.apply_symm_apply, hτ, ← hp]
    exact hb (p i) (j x)

omit [FiniteDimensional ℂ L] in
/-- Use the opposite of the transported compact chamber for the transpose convention. -/
theorem jacquet_opposite_chamber (B : WeightBasis H) (e : L ≃ₗ⁅ℂ⁆ L)
    (hm : H.map e.toLieHom = K) {D : K} (hD : IsRealRegular K D)
    (lam : K →ₗ[ℂ] ℂ) (hlam : ∀ i : ReflectionRoot K, 0 < (i.root D).re → 0 < (lam i.coroot).re) :
    let j := e.ofSubalgebras H K hm
    let Y := -(j.symm D)
    IsRealRegular H Y ∧ ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (lam (j i.coroot)).re := by
  let j := e.ofSubalgebras H K hm
  constructor
  · rw [B.isRealRegular_iff]
    intro i hi
    have hn : ⇑((B.mapLieEquiv e hm).w i) ≠ 0 := by
      intro h
      apply hi
      funext y
      have hy : B.w i (j.symm (j y)) = 0 := congrFun h (j y)
      rwa [LieEquiv.symm_apply_apply] at hy
    have hne : (B.w i (j.symm D)).re ≠ 0 := (B.mapLieEquiv e hm).re_ne_zero hD hn
    simpa only [map_neg, Complex.neg_re, neg_ne_zero] using hne
  · intro i hi
    let β := i.root.comp j.symm.toLinearEquiv.toLinearMap
    have hb (x : H) : β (j x) = i.root x := congrArg i.root (j.symm_apply_apply x)
    have hr : ∃ x y : L, x ∈ LieModule.weightSpace L ⇑β ∧ y ∈ LieModule.weightSpace L (-⇑β) ∧
        ⁅x, y⁆ = (j i.coroot : L) := by
      obtain ⟨x, y, hx, hy, hxy⟩ := i.bracket
      refine ⟨e x, e y, ?_, ?_, by rw [← LieEquiv.map_lie, hxy]; rfl⟩
      · apply (e.mem_weightSpace_apply_iff hm _ x).mpr
        rwa [show ⇑β ∘ j = ⇑i.root from funext hb]
      · apply (e.mem_weightSpace_apply_iff hm _ y).mpr
        rwa [show (-⇑β) ∘ j = -⇑i.root from funext fun z => congrArg Neg.neg (hb z)]
    apply le_of_lt (hlam ⟨β, j i.coroot, (hb _).trans i.two, hr⟩ ?_)
    rw [map_neg, Complex.neg_re, neg_lt_zero] at hi
    exact hi

end Langlands.RealReductive

import Langlands.Endoscopy.LieKernel.OrdinaryPairings
import Langlands.Endoscopy.LieKernel.OrdinaryImageIsometry
import Langlands.Endoscopy.LieKernel.OrdinaryInnerPairing
import Langlands.GroupScheme.Reductive.InvariantFormExistence

/-! # Proof of the transport of invariant pairings through ordinary endoscopic data

For an ordinary endoscopic context `C` whose pinned cocharacter isomorphism carries roots and
coroots of `H` to roots and coroots of `S`, the Lie algebra of `G` carries an invariant pairing,
and every invariant pairing `B` on it is matched by invariant pairings `D` on the Lie algebra of
`S` and `E` on the Lie algebra of `H` so that inner identifications of tori of regular charts and
admissible images induce isometries (`ordinaryPairings`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.LieTrace
  Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
  Langlands.GroupScheme.ToralCoordinates Langlands.GroupScheme.ToralRestrictionForm
  Langlands.LinearAlgebra.RootDatumTranspose
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances

attribute [local instance] RegularChart.isAffineHom

/-- The base change of an affine group scheme is affine. -/
theorem ordinaryPairings_baseChangeAffine {F K : Type u} [Field F] [Field K] [Algebra F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- The base change of a group scheme locally of finite type is locally of finite type. -/
theorem ordinaryPairings_baseChangeFiniteType {F K : Type u} [Field F] [Field K] [Algebra F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change LocallyOfFiniteType (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

attribute [local instance] ordinaryPairings_baseChangeAffine ordinaryPairings_baseChangeFiniteType

/-- A symmetric nondegenerate form pulled back along a linear equivalence is symmetric and
nondegenerate. -/
theorem compl₁₂_isSymm_nondegenerate {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (D : LinearMap.BilinForm k W) (e : V ≃ₗ[k] W)
    (hs : D.IsSymm) (hD : D.Nondegenerate) :
    LinearMap.BilinForm.IsSymm (D.compl₁₂ e.toLinearMap e.toLinearMap) ∧
      LinearMap.BilinForm.Nondegenerate (D.compl₁₂ e.toLinearMap e.toLinearMap) := by
  refine ⟨⟨fun a b => hs.eq _ _⟩, ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h0 : e a = 0 := hD.1 _ fun c => by simpa using ha (e.symm c)
    simpa using h0
  · have h0 : e a = 0 := hD.2 _ fun c => by simpa using ha (e.symm c)
    simpa using h0

/-- A form `D'` with `D' a b = D (e a) (e b)` for a nondegenerate form `D` and a bijection `e`
preserving `0` is nondegenerate. -/
theorem nondegenerate_of_apply {k V W : Type*} [CommRing k] {_ : AddCommGroup V}
    {_ : AddCommGroup W} {_ : Module k V} {_ : Module k W} (D : LinearMap.BilinForm k W)
    (hD : D.Nondegenerate) (D' : LinearMap.BilinForm k V) (e : V → W)
    (he : Function.Bijective e) (he0 : ∀ a, e a = 0 → a = 0)
    (h : ∀ a b, D' a b = D (e a) (e b)) : D'.Nondegenerate := by
  refine ⟨fun a ha => he0 a (hD.1 _ fun c => ?_), fun a ha => he0 a (hD.2 _ fun c => ?_)⟩
  · obtain ⟨b, rfl⟩ := he.2 c
    rw [← h]
    exact ha b
  · obtain ⟨b, rfl⟩ := he.2 c
    rw [← h]
    exact ha b

/-- In characteristic zero, the toral restriction of a symmetric nondegenerate form on the Lie
algebra of a split connected reductive group, invariant under the adjoint action, is
nondegenerate. -/
theorem toralForm_nondegenerate_of_adjoint {k : Type u} [Field k] [CharZero k]
    {M : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (p : SplitPinning M)
    {D : LinearMap.BilinForm k (Additive (lieKernel M k))} (hDs : D.IsSymm)
    (hD : D.Nondegenerate)
    (hinv : ∀ (g : AffinePoints M k) (x y : Additive (lieKernel M k)),
      D (adjoint M k g x) (adjoint M k g y) = D x y) :
    (toralForm p D).Nondegenerate :=
  haveI : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  toralForm_nondegenerate p hDs hD (lie_invariant_of_adjoint p.isConnectedReductive D hinv)

/-- A form on `Lie(M)(A)` invariant under `M(A)`, pulled back along the Lie algebra isomorphism
induced by an isomorphism `f : N ≅ M`, is invariant under `N(A)`. -/
theorem compl₁₂_targetEquiv_adjoint {R : CommRingCat.{u}} {N M : GroupScheme (Spec R)}
    [IsAffineHom N.X.hom] [IsAffineHom M.X.hom] (f : N ≅ M) (A : Type u) [CommRing A]
    [Algebra R A] (D : LinearMap.BilinForm A (Additive (lieKernel M A)))
    (hD : ∀ (g : AffinePoints M A) (x y : Additive (lieKernel M A)),
      D (adjoint M A g x) (adjoint M A g y) = D x y)
    (g : AffinePoints N A) (x y : Additive (lieKernel N A)) :
    (D.compl₁₂ (Lie.targetEquiv f A).toLinearMap (Lie.targetEquiv f A).toLinearMap)
        (adjoint N A g x) (adjoint N A g y) =
      (D.compl₁₂ (Lie.targetEquiv f A).toLinearMap (Lie.targetEquiv f A).toLinearMap) x y := by
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, Lie.targetEquiv_apply]
  rw [lieKernelHomLinear_adjoint, lieKernelHomLinear_adjoint]
  exact hD _ _ _

section Forms

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- **Existence of an invariant pairing on `G`.** Pulling back a split invariant form along
`G_K ≅ S_K` gives a nonsingular solution over `K` of the linear equations for symmetry and
`G(F)`-invariance. Since `F` is infinite, rational specialization with no prescribed values
gives a pairing on `Lie(G)(F)`. Its scalar extension need not equal the pullback. -/
theorem _root_.Langlands.Endoscopy.LieTrace.OrdinaryContext.nonempty_pairing [CharZero F] [CharZero K] (C : OrdinaryContext K G S H) :
    Nonempty (Pairing G) := by
  have : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨φ, -⟩ := C.algebraic
  obtain ⟨BS, hBSs, hBSnd, hBSinv⟩ :=
    InvariantFormExistence.exists_invariantForm C.pinS.toSplitPinning
  obtain ⟨hBGs, hBGnd⟩ := compl₁₂_isSymm_nondegenerate BS (Lie.targetEquiv φ K) hBSs hBSnd
  obtain ⟨P, -⟩ := exists_pairing_of_baseChange (M := G) _ hBGs hBGnd
    (compl₁₂_targetEquiv_adjoint φ K BS hBSinv) (I := Empty)
    Empty.elim Empty.elim Empty.elim (fun i => i.elim)
  exact ⟨P⟩

end Forms

set_option maxHeartbeats 1000000 in
/-- **Invariant pairings for ordinary endoscopic data.** -/
theorem ordinaryPairings : OrdinaryPairingsStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ hG hS hH C hRoots
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  refine ⟨C.nonempty_pairing, fun B => ?_⟩
  -- The pairing `D` on `Lie(S)(F)` given by the inner twist.
  obtain ⟨D, hD⟩ := C.exists_pairing_inner hG B
  have hB : ∀ (g : AffinePoints S F) (x y : Additive (lieKernel S F)),
      D.form (adjoint S F g x) (adjoint S F g y) = D.form x y := fun g x y => by
    obtain ⟨g, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F S).surjective g
    exact D.invariant g x y
  -- Its scalar extension `D_S` to `Lie(S_K)(K)` and the toral restriction of `D_S`.
  have hFE := (formExtension_nondegenerate_iff D.form K).mpr D.nonsingular
  have hFEinv := form_baseChange_adjoint (formExtension D.form K)
    (formExtension_adjoint D.form hS hB K)
  obtain ⟨DS, hDS⟩ : ∃ DS : LinearMap.BilinForm K
      (Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj S) K)),
      ∀ a b, DS a b = formExtension D.form K (kernelBaseChangeLinearEquiv F K S K a)
        (kernelBaseChangeLinearEquiv F K S K b) :=
    ⟨(formExtension D.form K).compl₁₂ (kernelBaseChangeLinearEquiv F K S K).toLinearMap
      (kernelBaseChangeLinearEquiv F K S K).toLinearMap, fun _ _ => rfl⟩
  have hDSs : DS.IsSymm := ⟨fun a b => by
    rw [hDS, hDS]
    exact (formExtension_isSymm D.form D.symmetric K).eq _ _⟩
  have hDSnd : DS.Nondegenerate := nondegenerate_of_apply _ hFE DS _
    (kernelBaseChangeLinearEquiv F K S K).bijective
    (fun a ha => (LinearEquiv.map_eq_zero_iff _).mp ha) hDS
  have hDSinv : ∀ (g : AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj S) K)
      (x y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj S) K)),
      DS (adjoint _ K g x) (adjoint _ K g y) = DS x y := fun g x y => by
    rw [hDS, hDS]
    exact hFEinv g x y
  have hqW := toralForm_weyl (p := C.pinS.toSplitPinning) hDSinv
  have hqS := toralForm_isSymm C.pinS.toSplitPinning hDSs
  have hqN := toralForm_nondegenerate_of_adjoint C.pinS.toSplitPinning hDSs hDSnd hDSinv
  -- The transferred toral form on `H` and an invariant form `D_H` on `Lie(H_K)(K)` extending it.
  obtain ⟨DH, hDHs, hDHnd, hDHinv, -, hDHQ⟩ := InvariantFormExtension.exists_invariantForm
    C.pinH.toSplitPinning
    (transferForm C.pinH.toSplitPinning.rootDatum C.pinS.toSplitPinning.rootDatum C.ell
      (toralForm C.pinS.toSplitPinning DS))
    (transferForm_isSymm hqS) (transferForm_nondegenerate hqN) (transferForm_weyl hRoots hqW)
  -- Descend using one rational admissible image if there is one.
  obtain ⟨E, hE⟩ := C.exists_pairing_of_image_values hH DH hDHs hDHnd hDHinv
    (fun Y t t' => D.form
      (targetMapLinear Y.Z.i F (targetMapLinear (CommGroupScheme.groupHom Y.a.hom) F t))
      (targetMapLinear Y.Z.i F (targetMapLinear (CommGroupScheme.groupHom Y.a.hom) F t')))
    (fun Y t t' => Y.form_eq C hS D.form hB DS hDS DH hDHinv
      (fun ξ ζ => hDHQ ξ ζ (coord ξ) (coord ζ) (fun _ => rfl) (fun _ => rfl)) t t')
  refine ⟨D, E, hD, fun {y z} Y => ?_⟩
  refine ⟨(Y.Y.cartanEquiv.symm.trans (Lie.targetEquiv (torusGroupIso Y.a) F)).trans
    Y.Z.cartanEquiv, fun v => ⟨(Y.Y.cartanEquiv.symm v).toMul, ?_, rfl⟩, fun v w => ?_⟩
  · have h := congrArg Subtype.val (Y.Y.cartanEquiv.apply_symm_apply v)
    rw [RegularChart.cartanEquiv_apply] at h
    exact congrArg Additive.toMul h
  · have h := hE Y (Y.Y.cartanEquiv.symm v) (Y.Y.cartanEquiv.symm w)
    have hv : v.val = targetMapLinear Y.Y.i F (Y.Y.cartanEquiv.symm v) :=
      (congrArg Subtype.val (Y.Y.cartanEquiv.apply_symm_apply v)).symm
    have hw : w.val = targetMapLinear Y.Y.i F (Y.Y.cartanEquiv.symm w) :=
      (congrArg Subtype.val (Y.Y.cartanEquiv.apply_symm_apply w)).symm
    rw [hv, hw]
    exact h.symm

end Langlands.Endoscopy.LieKernel

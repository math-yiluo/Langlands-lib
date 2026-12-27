import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingIsometry
import Langlands.Endoscopy.LieKernel.InvariantPairingBaseChange
import Langlands.Endoscopy.LieTrace.CartanChart
import Langlands.GroupScheme.Lie.BilinearFormExtensionInvariance
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal

/-! # Rational values of transferred forms on admissible images

Let `C` be an ordinary endoscopic context for groups `G`, `S`, `H` over `F` with algebraic closure
`K`, and let `B` be an `Ad(S(F))`-invariant form on `Lie(S)(F)`. Its scalar extension to
`Lie(S)(K)`, viewed on `Lie(S_K)(K)`, restricts on the pinned torus of `S_K` to a Weyl-invariant
form; transferring this toral form along the transpose of the cocharacter isomorphism `ℓ` of `C`
gives a form on the toral points of the pinned torus of `H_K`. Suppose `D_H` is an
`Ad(H(K))`-invariant form on `Lie(H_K)(K)` restricting to this transferred form on the pinned
torus. Then for every admissible image `Y` of `C`, with tori `T_H → H` and `T → S` and admissible
embedding `a : T_H ≅ T`, and for rational tangent vectors `t`, `t'` of `T_H`, the value of `D_H` on
the images of `t ⊗ 1`, `t' ⊗ 1` in `Lie(H_K)(K)` is the image in `K` of the rational number
`B(da(t), da(t'))`, where `da(t)` is viewed in `Lie(S)(F)` (`OrdinaryContext.ImageAt.form_eq`).

For a symmetric nondegenerate invariant form in characteristic zero, one rational admissible
image suffices for descent: two invariant forms agreeing on its rational torus agree after base
change. In the absence of an admissible image the compatibility clause is vacuous
(`OrdinaryContext.exists_pairing_of_image_values`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieTrace

open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.LieKernel
  Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.TransferFactor
  Langlands.GroupScheme.ToralCoordinates Langlands.GroupScheme.ToralRestrictionForm
  Langlands.LinearAlgebra.RootDatumTranspose
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

local instance ordinaryImageIsometry_baseChangeAffine (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance ordinaryImageIsometry_baseChangeFiniteType
    (M : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((BC).obj M).X.hom := by
  change LocallyOfFiniteType (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance ordinaryImageIsometry_commBaseChangeAffine
    (M : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.toGrp.X.hom] :
    IsAffineHom ((CBC).obj M).toGrp.X.hom := by
  change IsAffineHom (pullback.snd M.toGrp.X.hom (algebraBaseMap F K))
  infer_instance

/-- The base change identification carries the scalar extension of the differential of
`i : P → M` to the differential of the base change of `i`. -/
theorem baseChange_targetMapLinear {P M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom P.X.hom] [IsAffineHom M.X.hom] (i : P ⟶ M) (t : Additive (lieKernel P F)) :
    (kernelBaseChangeLinearEquiv F K M K).symm
        (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t)) =
      targetMapLinear ((BC).map i) K ((kernelBaseChangeLinearEquiv F K P K).symm
        (lieKernelMapLinear P (Algebra.ofId F K) t)) := by
  apply (kernelBaseChangeLinearEquiv F K M K).injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_target,
    LinearEquiv.apply_symm_apply, lieKernelMapLinear_targetMapLinear]

/-- The base change identification carries the scalar extension of the differential of
`T → T' → M`, for a homomorphism `f` of commutative group schemes, to the differential of the base
change of the composite. -/
theorem baseChange_targetMapLinear_comm {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    [IsAffineHom T'.toGrp.X.hom] [IsAffineHom M.X.hom] (f : T ⟶ T') (i : T'.toGrp ⟶ M)
    (s : Additive (lieKernel T.toGrp F)) :
    kernelBaseChangeLinearEquiv F K M K (targetMapLinear ((BC).map i) K
        (targetMapLinear (CommGroupScheme.groupHom ((CBC).map f)) K
          ((kernelBaseChangeLinearEquiv F K T.toGrp K).symm
            (lieKernelMapLinear T.toGrp (Algebra.ofId F K) s)))) =
      lieKernelMapLinear M (Algebra.ofId F K)
        (targetMapLinear i F (targetMapLinear (CommGroupScheme.groupHom f) F s)) := by
  change kernelBaseChangeLinearEquiv F K M K (targetMapLinear ((BC).map i) K
      (targetMapLinear ((BC).map (CommGroupScheme.groupHom f)) K
        ((kernelBaseChangeLinearEquiv F K T.toGrp K).symm
          (lieKernelMapLinear T.toGrp (Algebra.ofId F K) s)))) = _
  rw [← baseChange_targetMapLinear, ← baseChange_targetMapLinear, LinearEquiv.apply_symm_apply]

private theorem bilin_eq_of_eq_on_basis {k V I : Type*} [Field k] [AddCommGroup V]
    [Module k V] (b : Module.Basis I k V) {D E : LinearMap.BilinForm k V}
    (h : ∀ i j, D (b i) (b j) = E (b i) (b j)) : D = E := by
  apply b.ext
  intro i
  apply b.ext
  exact h i

set_option maxHeartbeats 2000000 in
/-- Two invariant forms over `K` are equal if they agree on the images of all pairs of
rational tangent vectors of a torus conjugate over `K` to the pinned torus. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsConjugatingIso.eq_of_rational_tangent
    [CharZero K] [Infinite K] [IsAlgClosed K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] {d : GaloisPinningData F K M}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    [LocallyOfFiniteType T.toGrp.X.hom] {i : T.toGrp ⟶ M}
    {g : affinePoints M (CommAlgCat.of F K)} {e : d.toSplitPinning.torus ≅ (CBC).obj T}
    (hc : IsConjugatingIso d i g e)
    {D E : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj M) K))}
    (hDs : D.IsSymm) (hEs : E.IsSymm)
    (hD : ∀ (g : AffinePoints ((BC).obj M) K) (x y : Additive (lieKernel ((BC).obj M) K)),
      D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    (hE : ∀ (g : AffinePoints ((BC).obj M) K) (x y : Additive (lieKernel ((BC).obj M) K)),
      E (adjoint _ K g x) (adjoint _ K g y) = E x y)
    (h : ∀ t t' : Additive (lieKernel T.toGrp F),
      D ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t)))
        ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t'))) =
      E ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t)))
        ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t')))) : D = E := by
  let κ := kernelBaseChangeLinearEquiv F K T.toGrp K
  let f := (targetMapLinear ((BC).map i) K).comp κ.symm.toLinearMap
  have heq : D.compl₁₂ f f = E.compl₁₂ f f := by
    refine bilin_eq_of_eq_on_basis (lieCoordinateBasis T.toGrp K) (fun a b => ?_)
    have h' := h (lieCoordinateBasis T.toGrp F a) (lieCoordinateBasis T.toGrp F b)
    rw [baseChange_targetMapLinear, baseChange_targetMapLinear,
      lieKernelMapLinear_lieCoordinateBasis, lieKernelMapLinear_lieCoordinateBasis] at h'
    exact h'
  have ht (x y : Additive (lieKernel ((CBC).obj T).toGrp K)) :
      D (targetMapLinear ((BC).map i) K x) (targetMapLinear ((BC).map i) K y) =
        E (targetMapLinear ((BC).map i) K x) (targetMapLinear ((BC).map i) K y) := by
    have h' := congrArg (fun B : LinearMap.BilinForm K (Additive (lieKernel T.toGrp K)) =>
      B (κ x) (κ y)) heq
    simpa only [LinearMap.compl₁₂_apply, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using h'
  have : IsAffineHom d.toSplitPinning.torus.toGrp.X.hom := d.toSplitPinning.isSplitTorus.isAffineHom
  apply eq_of_toralVector d.toSplitPinning hDs hEs hD hE
  intro ξ ζ
  have h' := ht (targetMapLinear (CommGroupScheme.groupHom e.hom) K (Additive.ofMul ξ))
    (targetMapLinear (CommGroupScheme.groupHom e.hom) K (Additive.ofMul ζ))
  rw [hc.targetMapLinear_eq, hc.targetMapLinear_eq, hD, hE] at h'
  exact h'

set_option maxHeartbeats 2000000 in
/-- Rational values on the tangent of a rational torus conjugate over `K` to the pinned torus
suffice to descend a symmetric nondegenerate invariant form: the scalar extension of the
resulting pairing agrees with the given form on the whole Lie algebra. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsConjugatingIso.exists_pairing_of_rational_tangent
    [Infinite F] [CharZero K] [Infinite K] [IsAlgClosed K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] {d : GaloisPinningData F K M}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    [LocallyOfFiniteType T.toGrp.X.hom] {i : T.toGrp ⟶ M}
    {g : affinePoints M (CommAlgCat.of F K)} {e : d.toSplitPinning.torus ≅ (CBC).obj T}
    (hc : IsConjugatingIso d i g e) (hM : IsConnectedReductive M)
    (D : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj M) K)))
    (hDs : D.IsSymm) (hDn : D.Nondegenerate)
    (hD : ∀ (g : AffinePoints ((BC).obj M) K) (x y : Additive (lieKernel ((BC).obj M) K)),
      D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    (r : Additive (lieKernel T.toGrp F) → Additive (lieKernel T.toGrp F) → F)
    (h : ∀ t t', D ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t)))
        ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (targetMapLinear i F t'))) =
      algebraMap F K (r t t')) :
    ∃ P : Pairing M, ∀ x y : Additive (lieKernel M F),
      D ((kernelBaseChangeLinearEquiv F K M K).symm (lieKernelMapLinear M (Algebra.ofId F K) x))
        ((kernelBaseChangeLinearEquiv F K M K).symm (lieKernelMapLinear M (Algebra.ofId F K) y)) =
      algebraMap F K (P.form x y) := by
  obtain ⟨P, hP⟩ := exists_pairing_of_baseChange (M := M) D hDs hDn hD
    (I := Additive (lieKernel T.toGrp F) × Additive (lieKernel T.toGrp F))
    (fun p => targetMapLinear i F p.1) (fun p => targetMapLinear i F p.2)
    (fun p => r p.1 p.2) (fun p => h p.1 p.2)
  have hPinv (g : AffinePoints M F) (x y : Additive (lieKernel M F)) :
      P.form (adjoint M F g x) (adjoint M F g y) = P.form x y := by
    obtain ⟨g, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F M).surjective g
    exact P.invariant g x y
  let κ := kernelBaseChangeLinearEquiv F K M K
  obtain ⟨E, hE⟩ : ∃ E : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj M) K)),
      ∀ x y, E x y = formExtension P.form K (κ x) (κ y) :=
    ⟨(formExtension P.form K).compl₁₂ κ.toLinearMap κ.toLinearMap, fun _ _ => rfl⟩
  have hEs : E.IsSymm := ⟨fun x y => by
    rw [hE, hE]
    exact (formExtension_isSymm P.form P.symmetric K).eq _ _⟩
  have hEinv (g : AffinePoints ((BC).obj M) K) (x y : Additive (lieKernel ((BC).obj M) K)) :
      E (adjoint _ K g x) (adjoint _ K g y) = E x y := by
    rw [hE, hE]
    exact form_baseChange_adjoint (formExtension P.form K)
      (formExtension_adjoint P.form hM hPinv K) g x y
  have hEr (x y : Additive (lieKernel M F)) :
      E (κ.symm (lieKernelMapLinear M (Algebra.ofId F K) x))
        (κ.symm (lieKernelMapLinear M (Algebra.ofId F K) y)) =
      algebraMap F K (P.form x y) := by
    rw [hE, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, formExtension_base]
  have hDE : D = E := hc.eq_of_rational_tangent hDs hEs hD hEinv (fun t t' => by
    rw [h t t', hEr]
    exact congrArg (algebraMap F K) (hP (t, t')).symm)
  exact ⟨P, fun x y => hDE.symm ▸ hEr x y⟩

variable {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- **Rational values on admissible images.** The transferred form `D_H` takes, on the images of
rational tangent vectors of the torus of an admissible image, the rational values of `B` on their
images in `Lie(S)(F)`. -/
theorem OrdinaryContext.ImageAt.form_eq [Infinite F] [IsAlgClosed K] (C : OrdinaryContext K G S H)
    (hS : IsConnectedReductive S) {y : Space H} {z : Space S} (Y : C.ImageAt y z)
    [IsAffineHom Y.Y.T.toGrp.X.hom] [IsAffineHom Y.Z.T.toGrp.X.hom]
    (B : LinearMap.BilinForm F (Additive (lieKernel S F)))
    (hB : ∀ (g : AffinePoints S F) (x y : Additive (lieKernel S F)),
      B (adjoint S F g x) (adjoint S F g y) = B x y)
    (DS : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj S) K)))
    (hDS : ∀ a b, DS a b = formExtension B K (kernelBaseChangeLinearEquiv F K S K a)
      (kernelBaseChangeLinearEquiv F K S K b))
    (DH : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)))
    (hDH : ∀ (g : AffinePoints ((BC).obj H) K) (x y : Additive (lieKernel ((BC).obj H) K)),
      DH (adjoint ((BC).obj H) K g x) (adjoint ((BC).obj H) K g y) = DH x y)
    (hQ : ∀ ξ ζ : lieKernel C.pinH.toSplitPinning.torus.toGrp K,
      DH (Ngo.toralVector C.pinH.toSplitPinning ξ) (Ngo.toralVector C.pinH.toSplitPinning ζ) =
        transferForm C.pinH.toSplitPinning.rootDatum C.pinS.toSplitPinning.rootDatum C.ell
          (toralForm C.pinS.toSplitPinning DS) (coord ξ) (coord ζ))
    (t t' : Additive (lieKernel Y.Y.T.toGrp F)) :
    DH ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear Y.Y.i F t)))
        ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear Y.Y.i F t'))) =
      algebraMap F K
        (B (targetMapLinear Y.Z.i F (targetMapLinear (CommGroupScheme.groupHom Y.a.hom) F t))
          (targetMapLinear Y.Z.i F (targetMapLinear (CommGroupScheme.groupHom Y.a.hom) F t'))) := by
  have hS' := form_baseChange_adjoint (formExtension B K) (formExtension_adjoint B hS hB K)
  have hDSinv : ∀ (g : AffinePoints ((BC).obj S) K) (x y : Additive (lieKernel ((BC).obj S) K)),
      DS (adjoint _ K g x) (adjoint _ K g y) = DS x y := fun g x y => by
    rw [hDS, hDS]
    exact hS' g x y
  rw [baseChange_targetMapLinear, baseChange_targetMapLinear,
    ← IsAdmissibleEmbedding.isometry Y.admissible DS hDSinv DH hDH hQ]
  rw [hDS, baseChange_targetMapLinear_comm, baseChange_targetMapLinear_comm]
  exact formExtension_base B K _ _

attribute [local instance] RegularChart.isAffineHom

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 2000000 in
/-- **Descent using a rational admissible image.** If any image exists, use its rational torus
for descent; the resulting pairing agrees with the geometric form on all rational vectors, hence
on all admissible images. If there is no image, there are no values to prescribe. -/
theorem OrdinaryContext.exists_pairing_of_image_values
    [Infinite F] [CharZero K] [Infinite K] [IsAlgClosed K] (C : OrdinaryContext K G S H)
    (hH : IsConnectedReductive H)
    (D : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)))
    (hDs : D.IsSymm) (hDn : D.Nondegenerate)
    (hD : ∀ (g : AffinePoints ((BC).obj H) K) (x y : Additive (lieKernel ((BC).obj H) K)),
      D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    (r : ∀ {y z} (Y : C.ImageAt y z),
      Additive (lieKernel Y.Y.T.toGrp F) → Additive (lieKernel Y.Y.T.toGrp F) → F)
    (hr : ∀ {y z} (Y : C.ImageAt y z) (t t' : Additive (lieKernel Y.Y.T.toGrp F)),
      D ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear Y.Y.i F t)))
        ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear Y.Y.i F t'))) =
      algebraMap F K (r Y t t')) :
    ∃ P : Pairing H, ∀ {y z} (Y : C.ImageAt y z) (t t' : Additive (lieKernel Y.Y.T.toGrp F)),
      P.form (targetMapLinear Y.Y.i F t) (targetMapLinear Y.Y.i F t') = r Y t t' := by
  by_cases h : ∃ (y : Space H) (z : Space S), Nonempty (C.ImageAt y z)
  · obtain ⟨y₀, z₀, ⟨Y₀⟩⟩ := h
    obtain ⟨_, _, _, _, _, hc, _⟩ := Y₀.admissible
    have : Smooth Y₀.Y.T.toGrp.X.hom := Y₀.Y.maximal.1.smooth
    have : LocallyOfFiniteType Y₀.Y.T.toGrp.X.hom := inferInstance
    obtain ⟨P, hP⟩ := hc.exists_pairing_of_rational_tangent hH D hDs hDn hD (r Y₀) (hr Y₀)
    refine ⟨P, fun Y t t' => ?_⟩
    exact (algebraMap F K).injective ((hP _ _).symm.trans (hr Y t t'))
  · obtain ⟨P, -⟩ := exists_pairing_of_baseChange (M := H) D hDs hDn hD (I := Empty)
      Empty.elim Empty.elim Empty.elim (fun i => i.elim)
    exact ⟨P, fun Y _ _ => (h ⟨_, _, ⟨Y⟩⟩).elim⟩

end Langlands.Endoscopy.LieTrace

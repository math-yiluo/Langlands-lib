import Langlands.Endoscopy.LieKernel.OrdinaryPairingsProof
import Langlands.Endoscopy.TransferFactor.WeilRootCorrespondenceProof

/-! # Recovering root compatibility from a rational isometry -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieKernel.OrdinaryRootRecovery

open GroupScheme GroupScheme.Lie LieTrace Weighted Weighted.RationalLie TransferFactor
  GroupScheme.ToralCoordinates GroupScheme.ToralRestrictionForm
  Langlands.LinearAlgebra.RootDatumTranspose
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

section Reflection

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)
  {K : Type*} [Field K]

/-- View a cocharacter as a tangent vector in character coordinates. -/
def tangent (K : Type*) [Field K] (y : Y) : X →+ K where
  toFun χ := P.toLinearMap χ y
  map_zero' := by simp
  map_add' := by intros; simp

theorem reflect (i : I) (U : X →+ K) :
    U.comp (P.reflection i).toLinearMap.toAddMonoidHom =
      U - U (P.root i) • tangent P K (P.coroot i) := by
  ext χ
  change U (P.reflection i χ) = U χ - U (P.root i) * (P.toLinearMap χ (P.coroot i) : K)
  rw [RootPairing.reflection_apply, map_sub, map_zsmul, zsmul_eq_mul, mul_comm]
  rfl

theorem root_formula (i : I) (B : LinearMap.BilinForm K (X →+ K))
    (hw : ∀ w : P.weylGroup, ∀ U V : X →+ K,
      B (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = B U V)
    (U : X →+ K) :
    U (P.root i) * B (tangent P K (P.coroot i)) (tangent P K (P.coroot i)) =
      2 * B (tangent P K (P.coroot i)) U := by
  let v := tangent P K (P.coroot i)
  have hv : v (P.root i) = 2 := by
    change (P.toLinearMap (P.root i) (P.coroot i) : K) = _
    rw [P.root_coroot_two, Int.cast_ofNat]
  have h := hw (RootPairing.weylGroup.ofIdx P i) v U
  change B (v.comp (RootPairing.Equiv.reflection P i).weightEquiv.toLinearMap.toAddMonoidHom)
    (U.comp (RootPairing.Equiv.reflection P i).weightEquiv.toLinearMap.toAddMonoidHom) = B v U at h
  rw [RootPairing.Equiv.reflection_weightEquiv, reflect, reflect, hv, two_smul,
    show v - (v + v) = -v by abel, map_neg, LinearMap.neg_apply, map_sub, map_smul,
    smul_eq_mul] at h
  change U (P.root i) * B v v = 2 * B v U
  linear_combination h

theorem norm_ne_zero [CharZero K] (i : I) (B : LinearMap.BilinForm K (X →+ K))
    (hB : B.Nondegenerate)
    (hw : ∀ w : P.weylGroup, ∀ U V : X →+ K,
      B (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = B U V) :
    B (tangent P K (P.coroot i)) (tangent P K (P.coroot i)) ≠ 0 := by
  intro h
  have he := hB.1 (tangent P K (P.coroot i)) fun U => by
    have hh := root_formula P i B hw U
    rw [h, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left two_ne_zero
  have h2 := DFunLike.congr_fun he (P.root i)
  change (P.toLinearMap (P.root i) (P.coroot i) : K) = 0 at h2
  rw [P.root_coroot_two, Int.cast_ofNat] at h2
  exact two_ne_zero h2

variable {J Z W : Type*} [AddCommGroup Z] [AddCommGroup W] (Q : RootDatum J Z W) (e : Y ≃+ W)

theorem tangent_transpose (y : Y) :
    (tangent P K y).comp (transpose P Q e).toAddEquiv.toAddMonoidHom = tangent Q K (e y) := by
  ext χ
  exact congrArg (Int.cast (R := K)) (pairing_transpose P Q e χ y)

/-- A common invariant form and the coroot determine the root, including
its restriction to central directions. -/
theorem recover [CharZero K] (B : LinearMap.BilinForm K (X →+ K))
    (D : LinearMap.BilinForm K (Z →+ K)) (hB : B.Nondegenerate)
    (hw : ∀ w : P.weylGroup, ∀ U V : X →+ K,
      B (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = B U V)
    (hd : ∀ w : Q.weylGroup, ∀ U V : Z →+ K,
      D (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = D U V)
    (he : ∀ U V, B U V = transferForm P Q e D U V) (i : I) (j : J)
    (hij : e (P.coroot i) = Q.coroot j) (y : Y) :
    P.toLinearMap (P.root i) y = Q.toLinearMap (Q.root j) (e y) := by
  apply Int.cast_injective (α := K)
  apply mul_right_cancel₀ (norm_ne_zero P i B hB hw)
  change tangent P K y (P.root i) * _ = tangent Q K (e y) (Q.root j) * _
  rw [root_formula P i B hw, he, he, transferForm_apply, transferForm_apply,
    tangent_transpose, tangent_transpose, hij, root_formula Q j D hd]

end Reflection

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

attribute [local instance] RegularChart.isAffineHom ordinaryPairings_baseChangeAffine
  ordinaryPairings_baseChangeFiniteType

private local instance (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom T.toGrp.X.hom] : IsAffineHom ((CBC).obj T).toGrp.X.hom := by
  change IsAffineHom (Limits.pullback.snd T.toGrp.X.hom (algebraBaseMap F K))
  infer_instance

/-- Extend a pairing to the geometric Lie algebra, retaining its rational values. -/
theorem extend_form [CharZero F] (hH : IsConnectedReductive H) (B : Pairing H) :
    ∃ D : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)),
      D.IsSymm ∧ D.Nondegenerate ∧
      (∀ (g : AffinePoints ((BC).obj H) K) x y, D (adjoint _ K g x) (adjoint _ K g y) = D x y) ∧
      ∀ x y, D ((kernelBaseChangeLinearEquiv F K H K).symm (lieKernelMapLinear H (Algebra.ofId F K) x))
        ((kernelBaseChangeLinearEquiv F K H K).symm (lieKernelMapLinear H (Algebra.ofId F K) y)) =
        algebraMap F K (B.form x y) := by
  have : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  have hinv (g : AffinePoints H F) (x y : Space H) :
      B.form (adjoint H F g x) (adjoint H F g y) = B.form x y := by
    obtain ⟨g, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F H).surjective g
    exact B.invariant g x y
  let κ := kernelBaseChangeLinearEquiv F K H K
  have hs := compl₁₂_isSymm_nondegenerate (formExtension B.form K) κ
    (formExtension_isSymm B.form B.symmetric K)
    ((formExtension_nondegenerate_iff B.form K).mpr B.nonsingular)
  refine ⟨_, hs.1, hs.2, form_baseChange_adjoint (formExtension B.form K)
    (formExtension_adjoint B.form hH hinv K), fun x y => ?_⟩
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, κ, LinearEquiv.apply_symm_apply,
    formExtension_base]

omit [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The two restrictions on the geometric tangent of the same rational torus
agree as soon as their values agree on pairs of rational vectors. -/
theorem extend_restriction {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (i : T ⟶ H) (j : T ⟶ S)
    (B : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)))
    (D : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj S) K)))
    (he : ∀ x y : Additive (lieKernel T F),
      B ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear i F x)))
        ((kernelBaseChangeLinearEquiv F K H K).symm
          (lieKernelMapLinear H (Algebra.ofId F K) (targetMapLinear i F y))) =
      D ((kernelBaseChangeLinearEquiv F K S K).symm
          (lieKernelMapLinear S (Algebra.ofId F K) (targetMapLinear j F x)))
        ((kernelBaseChangeLinearEquiv F K S K).symm
          (lieKernelMapLinear S (Algebra.ofId F K) (targetMapLinear j F y))))
    (x y : Additive (lieKernel ((BC).obj T) K)) :
    B (targetMapLinear ((BC).map i) K x) (targetMapLinear ((BC).map i) K y) =
      D (targetMapLinear ((BC).map j) K x) (targetMapLinear ((BC).map j) K y) := by
  let κ := kernelBaseChangeLinearEquiv F K T K
  let f := (targetMapLinear ((BC).map i) K).comp κ.symm.toLinearMap
  let g := (targetMapLinear ((BC).map j) K).comp κ.symm.toLinearMap
  have hh : B.compl₁₂ f f = D.compl₁₂ g g := by
    refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis T K) fun a b => ?_
    have h := he (lieCoordinateBasis T F a) (lieCoordinateBasis T F b)
    simp only [baseChange_targetMapLinear, lieKernelMapLinear_lieCoordinateBasis] at h
    exact h
  have h := congrArg (fun E : LinearMap.BilinForm K (Additive (lieKernel T K)) => E (κ x) (κ y)) hh
  simpa only [LinearMap.compl₁₂_apply, f, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

variable {C : OrdinaryContext K G S H} {y : Space H} {z : Space S}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Put the comparison in pinned coordinates by conjugating the two restrictions. -/
theorem pinned_eq [IsAlgClosed K] (A : C.ImageAt y z)
    (B : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)))
    (D : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj S) K)))
    (hB : ∀ (g : AffinePoints ((BC).obj H) K) x y, B (adjoint _ K g x) (adjoint _ K g y) = B x y)
    (hD : ∀ (g : AffinePoints ((BC).obj S) K) x y, D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    (he : ∀ x y : Additive (lieKernel ((BC).obj A.Y.T.toGrp) K),
      B (targetMapLinear ((BC).map A.Y.i) K x) (targetMapLinear ((BC).map A.Y.i) K y) =
      D (targetMapLinear ((BC).map (CommGroupScheme.groupHom A.a.hom ≫ A.Z.i)) K x)
        (targetMapLinear ((BC).map (CommGroupScheme.groupHom A.a.hom ≫ A.Z.i)) K y))
    (U V : characterLattice C.pinH.toSplitPinning.torus →+ K) :
    toralForm C.pinH.toSplitPinning B U V =
      transferForm C.pinH.toSplitPinning.rootDatum C.pinS.toSplitPinning.rootDatum C.ell
        (toralForm C.pinS.toSplitPinning D) U V := by
  obtain ⟨g, e, h, f, hg, hh, ht⟩ := A.admissible
  have := C.pinH.toSplitPinning.isSplitTorus.isAffineHom
  have := C.pinS.toSplitPinning.isSplitTorus.isAffineHom
  let a := f.hom ≫ (CBC).map A.a.hom ≫ e.inv
  have ha (t : cocharacterLattice C.pinH.toSplitPinning.torus) : t ≫ a = C.ell t := by
    apply (cancel_mono e.hom).mp
    simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ht t
  let L := targetMapLinear (CommGroupScheme.groupHom a) K
  let M := targetMapLinear (CommGroupScheme.groupHom f.hom) K
  have hL (v : Additive (lieKernel C.pinH.toSplitPinning.torus.toGrp K)) :
      targetMapLinear ((BC).map (CommGroupScheme.groupHom A.a.hom ≫ A.Z.i)) K (M v) =
        targetMapLinear ((BC).map A.Z.i) K (targetMapLinear (CommGroupScheme.groupHom e.hom) K (L v)) := by
    have hab : CommGroupScheme.groupHom f.hom ≫ (BC).map (CommGroupScheme.groupHom A.a.hom) =
        CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom e.hom := by
      change CommGroupScheme.groupHom (f.hom ≫ (CBC).map A.a.hom) =
        CommGroupScheme.groupHom (a ≫ e.hom)
      simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Functor.map_comp, targetMapLinear_comp, LinearMap.comp_apply]
    have hm := congrArg (fun m => targetMapLinear m K v) hab
    rw [targetMapLinear_comp, targetMapLinear_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hm
    exact congrArg (targetMapLinear ((BC).map A.Z.i) K) hm
  have hc (v : Additive (lieKernel C.pinH.toSplitPinning.torus.toGrp K)) :
      coord (L v).toMul = (coord v.toMul).comp
        (transpose C.pinH.toSplitPinning.rootDatum C.pinS.toSplitPinning.rootDatum C.ell).toAddEquiv.toAddMonoidHom := by
    ext χ
    have hχ := toralCoord_targetMapLinear a v χ
    rw [comp_eq_transpose C.pinS.toSplitPinning C.pinH.toSplitPinning C.ell a ha χ] at hχ
    exact hχ
  obtain ⟨u, hu⟩ := (toralCoord_bijective C.pinH.toSplitPinning.isSplitTorus).2 U
  obtain ⟨v, hv⟩ := (toralCoord_bijective C.pinH.toSplitPinning.isSplitTorus).2 V
  change coord u.toMul = U at hu
  change coord v.toMul = V at hv
  have hh' := he (M u) (M v)
  rw [hL, hL, hg.targetMapLinear_eq, hg.targetMapLinear_eq, hD] at hh'
  dsimp only [M] at hh'
  rw [hh.targetMapLinear_eq, hh.targetMapLinear_eq, hB, toralVector_eq, toralVector_eq,
    toralVector_eq, toralVector_eq, ← toralForm_apply, ← toralForm_apply, hc, hc, hu, hv] at hh'
  exact hh'

open HarmonicAnalysis in
/-- One rational image on which the chart differential is isometric is enough. -/
theorem carriesRoots [CharZero F] [CharZero K] [IsAlgClosed K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
    (h : C.Compatible P R Q) (A : C.ImageAt y z) : C.CarriesRoots := by
  obtain ⟨E, hE, hq, -⟩ := h.2.2.2.2 A
  obtain ⟨B, hs, hn, hb, hb'⟩ := extend_form (K := K) hH Q.pairing
  obtain ⟨D, _, _, hd, hd'⟩ := extend_form (K := K) hS R.pairing
  let i := A.Y.i
  let j := CommGroupScheme.groupHom A.a.hom ≫ A.Z.i
  have hi (x : Additive (lieKernel A.Y.T.toGrp F)) :
      targetMapLinear j F x = (E (A.Y.cartanEquiv x)).val := by
    obtain ⟨t, ht, ht'⟩ := hE (A.Y.cartanEquiv x)
    have : Mono A.Y.i.hom.hom := A.Y.represents.1
    have he : t = x.toMul := Subtype.ext ((cancel_mono A.Y.i.hom.hom).mp (congrArg Subtype.val ht))
    rw [he] at ht'
    dsimp only [j]
    rw [targetMapLinear_comp, LinearMap.comp_apply]
    exact congrArg Additive.ofMul ht'
  have : Smooth A.Y.T.toGrp.X.hom := A.Y.maximal.1.smooth
  have htransfer := pinned_eq A B D hb hd (extend_restriction i j B D (fun x y => by
    rw [hb', hd', hi, hi, hq]
    rfl))
  have hnd := toralForm_nondegenerate_of_adjoint C.pinH.toSplitPinning hs hn hb
  obtain ⟨_, _, _, _, hpos⟩ := C.dualS
  intro k
  obtain ⟨l, hl⟩ := Weil.RootCorrespondence.exists_coroot_eq _ _ C.ell.toAddMonoidHom hpos.positive k
  exact ⟨l, hl, recover C.pinH.toSplitPinning.rootDatum C.pinS.toSplitPinning.rootDatum C.ell
    _ _ hnd (toralForm_weyl (p := C.pinH.toSplitPinning) hb)
    (toralForm_weyl (p := C.pinS.toSplitPinning) hd) htransfer k l hl⟩

end Langlands.Endoscopy.LieKernel.OrdinaryRootRecovery

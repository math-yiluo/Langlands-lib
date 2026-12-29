import Langlands.Endoscopy.Weighted.FacetPositionDescentInputs
import Langlands.Endoscopy.Weighted.GoodPrimeProof
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.Endoscopy.Nonstandard.AnnihilatorSaturation
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.Geometry.Building.Kottwitz.CocenterCharacters
import Langlands.Geometry.Building.CocharacterUniformizerProof
import Langlands.GroupScheme.Torus.CharacterPullbackAnnihilator
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # Tame representatives of positions on roots and rational characters -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe i x y r u

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted.Facet

section Lattice

variable {D : BasedDatum} {N p a : ℕ}

private def rootVector (D : BasedDatum) (i : D.I) : D.XQ := ratMap D.X (D.datum.root i)

/-- Select a linearly independent spanning subfamily, indexed as in the tests. -/
private theorem select_roots (S : Set D.I) :
    ∃ (a : ℕ) (i : Fin a → D.I), (∀ t, i t ∈ S) ∧ LinearIndependent ℚ (rootVector D ∘ i) ∧
      ∀ j ∈ S, rootVector D j ∈ Submodule.span ℚ (Set.range (rootVector D ∘ i)) := by
  classical
  let u : S → D.XQ := fun j => rootVector D j
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ u
  have : Finite κ := Finite.of_injective f hf
  let := Fintype.ofFinite κ
  let E := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun t => f (E t), fun t => (f (E t)).property,
    hi.comp E E.injective, ?_⟩
  intro j hj
  change u ⟨j, hj⟩ ∈ Submodule.span ℚ (Set.range ((u ∘ f) ∘ E))
  rw [E.surjective.range_comp, hs]
  exact Submodule.subset_span (Set.mem_range_self _)

/-- A functional prime-integral on the lattice in a rational subspace has a
prime-integral extension from that sublattice. -/
private theorem extend_tame (S : Submodule ℚ D.XQ) (v : ToralPoint D ℚ)
    (hv : ∀ χ, ratMap D.X χ ∈ S → ¬ p ∣ (v χ).den) :
    ∃ u : ToralPoint D ℚ, TamePoint p u ∧ ∀ χ, ratMap D.X χ ∈ S → u χ = v χ := by
  let q := (S.mkQ.restrictScalars ℤ).comp (ratMap D.X)
  have ht : Module.IsTorsionFree ℤ (D.XQ ⧸ S) := Module.IsTorsionFree.trans ℚ
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let π : D.X →ₗ[ℤ] D.X := LinearMap.id - s.comp q.rangeRestrict
  refine ⟨v.comp π, fun χ => hv (π χ) ?_, ?_⟩
  · apply (Submodule.Quotient.mk_eq_zero S).mp
    change q (π χ) = 0
    have h : q (s (q.rangeRestrict χ)) = q χ :=
      congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict χ))
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h,
      sub_self]
  · intro χ hχ
    have hq : q.rangeRestrict χ = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero S).mpr hχ)
    simp [π, hq]

/-- A lattice point whose rationalization is a rational combination of points of `B`
has a positive multiple in `B`. -/
private theorem clear_relations {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    (B : AddSubgroup X) {x : X}
    (hx : ratMap X x ∈ Submodule.span ℚ (ratMap X '' (B : Set X))) :
    x ∈ latticeSaturation B := by
  let C := B.map (ratMap X).toAddMonoidHom
  have aux {v : TensorProduct ℤ ℚ X} (hv : v ∈ Submodule.span ℚ (ratMap X '' (B : Set X))) :
      v ∈ latticeSaturation C := by
    induction hv using Submodule.span_induction with
    | mem _ h => exact le_latticeSaturation C h
    | zero => exact (latticeSaturation C).zero_mem
    | add _ _ _ _ h k => exact (latticeSaturation C).add_mem h k
    | smul r v _ h =>
      obtain ⟨n, hn, hn'⟩ := h
      refine ⟨r.den * n, Nat.mul_pos r.den_pos hn, ?_⟩
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ n, smul_comm (n : ℚ) r,
        ← Nat.cast_smul_eq_nsmul ℚ r.den, smul_smul, Rat.den_mul_eq_num,
        Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
      exact C.zsmul_mem hn' _
  obtain ⟨n, hn, y, hy, he⟩ := aux hx
  have hi : Function.Injective (ratMap X) := Module.Flat.tensorProduct_mk_injective ℤ X ℚ
  refine ⟨n, hn, ?_⟩
  rwa [← hi (show ratMap X y = ratMap X (n • x) by rw [map_nsmul]; exact he)]

/-- The absolute prime tests, applied to an arbitrary root datum on a lattice of rank at
most `N`. -/
private theorem datum_tests (hp : WaldspurgerGood N p) {ι X Y : Type*} [Finite ι]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (hn : Module.finrank ℤ X ≤ N) {i : Fin a → ι}
    (hi : LinearIndependent ℤ (P.root ∘ i)) (c : Fin a → ℚ)
    (hc : ∀ j, ∃ z : ℤ, ∑ t, c t * (P.pairing (i t) j : ℚ) = z) :
    ∀ t, ¬ p ∣ (c t).den := by
  classical
  let := Fintype.ofFinite ι
  let m := Fintype.card ι
  let n := Module.finrank ℤ X
  let E : ι ≃ Fin m := Fintype.equivFin ι
  let B := Module.finBasis ℤ X
  let F : X ≃ₗ[ℤ] (Fin n → ℤ) := B.equivFun
  let G : Y ≃ₗ[ℤ] (Fin n → ℤ) := P.flip.toPerfPair.trans B.dualBasis.equivFun
  let P' := P.map E F G
  have hroot (j : ι) : P'.root (E j) = F (P.root j) := by
    change F (P.root (E.symm (E j))) = _
    rw [E.symm_apply_apply]
  have hP : LinearIndependent ℤ (P'.root ∘ E ∘ i) := by
    simpa only [Function.comp_def, hroot] using! hi.map' F.toLinearMap F.ker
  have ht := (hp.2.2 m n hn P').1 a (E ∘ i) (linearIndependent_corootValues P' _ hP) c
  have hv (j : ι) (k : Fin m) : corootValues P' (E j) k = P.pairing j (E.symm k) := by
    rw [corootValues, ← RootPairing.root_coroot_eq_pairing, hroot]
    change ((P.toLinearMap (F.symm (F (P.root j)))
      (G.symm (G (P.coroot (E.symm k)))) : ℤ) : ℚ) = _
    rw [F.symm_apply_apply, G.symm_apply_apply, RootPairing.root_coroot_eq_pairing]
  apply ht.1
  intro k
  simp only [Function.comp_apply, hv]
  exact hc (E.symm k)

/-- A position prime-integral on the roots of a subsystem carried by a sub-root datum and
on a saturated lattice of characters orthogonal to its coroots agrees there with a
prime-integral position. -/
private theorem tame_extension (hp : WaldspurgerGood N p) (hn : Module.finrank ℤ D.X ≤ N)
    {R : Set D.I} {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (e : D.X ≃ₗ[ℤ] X) (idx : ι ≃ R)
    (hroot : ∀ j, e (D.datum.root (idx j)) = P.root j)
    (hpair : ∀ j χ, P.toLinearMap (e χ) (P.coroot j) =
      D.datum.toLinearMap χ (D.datum.coroot (idx j)))
    (Ξ : AddSubgroup D.X)
    (hΞ : ∀ ξ ∈ Ξ, ∀ j : ι, D.datum.toLinearMap ξ (D.datum.coroot (idx j)) = 0)
    (hsat : latticeSaturation Ξ ≤ Ξ)
    (w : ToralPoint D ℚ) (hw : ∀ a : R, ¬ p ∣ (w (D.datum.root a)).den)
    (hwΞ : ∀ ξ ∈ Ξ, ¬ p ∣ (w ξ).den) :
    ∃ u : ToralPoint D ℚ, TamePoint p u ∧
      (∀ a : R, u (D.datum.root a) = w (D.datum.root a)) ∧ ∀ ξ ∈ Ξ, u ξ = w ξ := by
  classical
  obtain ⟨a, i, hiR, hli, hspan⟩ := select_roots (D := D) R
  let V := Submodule.span ℚ (Set.range (rootVector D ∘ i))
  let Z := Submodule.span ℚ (ratMap D.X '' (Ξ : Set D.X))
  have hp' := hp.1
  let i' : Fin a → ι := fun t => idx.symm ⟨i t, hiR t⟩
  have hidx (t : Fin a) : ((idx (i' t)) : D.I) = i t := by simp [i']
  have : Module.Free ℤ X := Module.Free.of_equiv e
  have : Module.Finite ℤ X := Module.Finite.equiv e
  have hnX : Module.finrank ℤ X ≤ N := by rw [← e.finrank_eq]; exact hn
  have hZ : LinearIndependent ℤ (D.datum.root ∘ i) :=
    LinearIndependent.of_comp (ratMap D.X) (hli.restrict_scalars' ℤ)
  have hP : LinearIndependent ℤ (P.root ∘ i') := by
    have h := hZ.map' e.toLinearMap e.ker
    convert h using 1
    funext t
    simp only [Function.comp_apply, LinearEquiv.coe_coe, ← hroot, hidx]
  let v (j : ι) : ToralPoint D ℚ := (Algebra.linearMap ℤ ℚ).comp
    (D.datum.toLinearMap.flip (D.datum.coroot (idx j)))
  have hv (j : ι) (χ : D.X) :
      v j χ = (D.datum.toLinearMap χ (D.datum.coroot (idx j)) : ℚ) := rfl
  have hlift (u : ToralPoint D ℚ) (x : D.X) : u.liftBaseChange ℚ (ratMap D.X x) = u x :=
    one_smul ℚ _
  have hvZ (j : ι) {z : D.XQ} (hz : z ∈ Z) : (v j).liftBaseChange ℚ z = 0 := by
    have hle : Z ≤ LinearMap.ker ((v j).liftBaseChange ℚ) := by
      rw [Submodule.span_le]
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hlift, hv, hΞ ξ hξ j, Int.cast_zero]
    exact hle hz
  have key : ∀ χ, ratMap D.X χ ∈ V ⊔ Z → ¬ p ∣ (w χ).den := by
    intro χ hχ
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hχ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
    have hexp (u : ToralPoint D ℚ) :
        u χ = ∑ t, c t * u (D.datum.root (i t)) + u.liftBaseChange ℚ z := by
      rw [← hlift u χ, ← hyz, map_add, map_sum]
      simp only [map_smul, Function.comp_apply, rootVector, hlift, smul_eq_mul]
    have hc : ∀ t, ¬ p ∣ (c t).den := by
      refine datum_tests hp P hnX hP c fun j =>
        ⟨D.datum.toLinearMap χ (D.datum.coroot (idx j)), ?_⟩
      have h := hexp (v j)
      rw [hvZ j hz, add_zero] at h
      rw [← hv, h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hv, ← RootPairing.root_coroot_eq_pairing, ← hroot, hpair, hidx]
    let m : ℕ := ∏ t, (c t).den
    have hm : ¬ p ∣ m := by
      intro h
      obtain ⟨t, -, ht⟩ := (Prime.dvd_finsetProd_iff hp'.prime _).mp h
      exact hc t ht
    have hm0 : (m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => (c t).den_nz)
    have hk (t : Fin a) : ∃ k : ℤ, (k : ℚ) = m * c t := by
      have hd : (c t).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
      refine ⟨((m / (c t).den : ℕ) : ℤ) * (c t).num, ?_⟩
      rw [show (m : ℚ) = ((m / (c t).den : ℕ) : ℚ) * (c t).den by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd], mul_assoc, Rat.den_mul_eq_num]
      simp only [Int.cast_mul, Int.cast_natCast]
    choose k hk using hk
    let y : D.X := (m : ℤ) • χ - ∑ t, k t • D.datum.root (i t)
    have hy : ratMap D.X y = (m : ℚ) • z := by
      have hyz' : ratMap D.X χ = ∑ t, c t • rootVector D (i t) + z := hyz.symm
      simp only [y, map_sub, map_zsmul, map_sum, hyz']
      simp only [← Int.cast_smul_eq_zsmul ℚ, hk, Int.cast_natCast, smul_add, Finset.smul_sum,
        mul_smul, rootVector]
      abel
    have hyΞ : y ∈ Ξ := hsat (clear_relations Ξ (hy ▸ Z.smul_mem _ hz))
    have hwz : w.liftBaseChange ℚ z = (m : ℚ)⁻¹ * w y := by
      rw [← hlift w y, hy, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hm0]
    rw [hexp w, hwz]
    refine primeDen_add hp' (primeDen_sum hp' _ _ fun t _ =>
      primeDen_mul hp' (hc t) (hw ⟨i t, hiR t⟩)) ?_
    exact primeDen_mul hp' (primeDen_inv_nat hm) (hwΞ y hyΞ)
  obtain ⟨u, hu, huw⟩ := extend_tame (V ⊔ Z) w key
  refine ⟨u, hu, fun a => huw _ ?_, fun ξ hξ => huw ξ ?_⟩
  · exact Submodule.mem_sup_left (hspan a a.2)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨ξ, hξ, rfl⟩)

end Lattice

section Saturation

variable {F : Type u} [Field F] {D : BasedDatum} {S : Set D.I}
  {M : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F

/-- Base change of characters commutes with pulling back along a homomorphism. -/
private theorem baseChange_comp {T Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ Q) (χ : characterLattice Q) :
    characterLattice.baseChange (algebraBaseMap F K) T (f ≫ χ) =
      characterLattice.precompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
        (characterLattice.baseChange (algebraBaseMap F K) Q χ) := by
  simp only [characterLattice.baseChange_apply, Functor.map_comp, Category.assoc]
  rfl

/-- The restrictions to the torus of the rational characters of a connected reductive
group form a saturated sublattice of the character lattice of the split torus. -/
theorem restrict_saturated [IsAffineHom M.X.hom] [IsAffine M.X.left]
    (hM : IsConnectedReductive M)
    (P : GaloisPinningData F K M) (L : LeviCoordinates P.toSplitPinning D S) :
    latticeSaturation (LeviHeight.restrict P L).range ≤ (LeviHeight.restrict P L).range := by
  rintro x ⟨n, hn, χ, hχ⟩
  let b := algebraBaseMap F K
  let T := P.torus
  let t := P.inclusion
  let TK := (CommGroupScheme.baseChange b).obj T
  have hTK : IsSplitTorus TK.toGrp := P.isSplitTorus
  have hTor : IsTorus T.toGrp := ⟨K, inferInstance, inferInstance, P.isSplitTorus⟩
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hTor
  obtain ⟨hs, hfl, -⟩ := fieldExtension_fpqc F K
  have hcl : IsClosedSubgroup t :=
    IsClosedSubgroup.of_baseChange_of_isAffine (Spec.map (CommRingCat.ofHom (algebraMap F K)))
      P.isMaximalTorus.2.1
  have hmax : IsMaximalTorus t := IsMaximalTorus.of_baseChange hcl P.isMaximalTorus
  let a := AlgebraicFundamentalGroup.chosenChoice F M hM
  obtain ⟨Q, q, -, hq, hQ, hsplit⟩ := cocenterQuotientExistence F M a.derived
    a.derivedInclusion hM a.isCover.isDerivedSubgroup
  let c : Geometry.Building.Kottwitz.Cocenter F M :=
    ⟨Q, q, hQ, by simpa only [a.isCover.isDerivedSubgroup.2] using hq⟩
  obtain ⟨hQK, hf⟩ := hsplit T t hmax K hTK
  let QK := (CommGroupScheme.baseChange b).obj Q
  let f : TK ⟶ QK := (CommGroupScheme.baseChange b).map (Additive.ofMul (t ≫ q) : T ⟶ Q)
  have hf' : Function.Surjective (fun ν : cocharacterLattice TK => ν ≫ f) := hf
  have : (latticePairing TK).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair K TK hTK
  have : (latticePairing QK).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair K QK hQK
  obtain ⟨χ', rfl⟩ := c.characterRestrict_surjective hM χ
  let W : D.X ≃ₗ[ℤ] characterLattice TK := L.weight
  have hres (ψ : rationalCharacters Q.toGrp) :
      W (LeviHeight.restrict P L (characterRestrict q ψ)) =
        characterLattice.precompose f (characterLattice.baseChange b Q ψ) := by
    change W (W.symm (characterLattice.baseChange b T
      (characterRestrict t (characterRestrict q ψ)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rw [show (characterRestrict t (characterRestrict q ψ) : characterLattice T) =
      (Additive.ofMul (t ≫ q) : T ⟶ Q) ≫ ψ by
        apply congrArg Additive.ofMul
        exact (Category.assoc _ _ _).symm]
    exact baseChange_comp _ _
  have hny : n • W x = characterLattice.precompose f (characterLattice.baseChange b Q χ') := by
    rw [← hres, hχ, map_nsmul]
  have hy : W x ∈ (characterLattice.precompose f).toIntLinearMap.range := by
    rw [characterLattice.mem_range_precompose_iff f hf']
    have h := (characterLattice.mem_range_precompose_iff f hf' (n • W x)).mp
      ⟨_, hny.symm⟩
    rw [characterLattice.mem_cocharacterKernelAnnihilator] at h ⊢
    intro ν hν
    have h' := h ν hν
    rw [map_nsmul, LinearMap.smul_apply] at h'
    exact (smul_eq_zero.mp h').resolve_left (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨ψ, hψ⟩ := hy
  have hinj := characterLattice.precompose_injective_of_cocharacter_surjective f hf'
  have hnψ : n • ψ = characterLattice.baseChange b Q χ' := by
    apply hinj
    rw [map_nsmul, ← hny]
    exact congrArg (n • ·) hψ
  have htf (φ φ' : characterLattice QK) (h : n • φ = n • φ') : φ = φ' := by
    apply (LinearMap.IsPerfPair.bijective_left (latticePairing QK)).injective
    ext ν
    have h' := congrArg (fun χ => latticePairing QK χ ν) h
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h'
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h'
  have hinv : ψ ∈ (characterLattice.galoisRepresentation F K Q).invariants := by
    intro σ
    apply htf
    rw [← map_nsmul, hnψ, characterLattice.galoisRepresentation_baseChange]
  have : IsAffineHom Q.X.hom := hQ.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨ψ', hψ'⟩ := (galoisInvariantLattices F K Q).1.2 ⟨ψ, hinv⟩
  have hψ'' : characterLattice.baseChange b Q ψ' = ψ := congrArg Subtype.val hψ'
  refine ⟨characterRestrict q ψ', W.injective ?_⟩
  rw [hres, hψ'']
  exact hψ

end Saturation

/-- Under the prime bound, a position whose values on the roots of the chart and on the
restrictions of the rational characters of the chart group have denominators prime to the
residue characteristic agrees there with a position all of whose values have such
denominators. -/
theorem facetTameRepresentative : FacetTameRepresentativeStatement.{i,x,y,r,u} := by
  intro D R k _ _ N hp hn F _ _ _ _ A B P C w hw hχ
  obtain ⟨u, hu, hroot, hΞ⟩ := tame_extension hp hn C.p.toSplitPinning.rootDatum C.L.weight
    C.L.index C.L.root C.L.pairing (LeviHeight.restrict C.p C.L).range
    (by
      rintro _ ⟨χ, rfl⟩ j
      exact LeviHeight.restrict_coroot C.p C.L χ (C.L.index j).2)
    (restrict_saturated C.redG C.p C.L) w hw (by rintro _ ⟨χ, rfl⟩; exact hχ χ)
  exact ⟨u, hu, hroot, fun χ => hΞ _ ⟨χ, rfl⟩⟩

end Langlands.Endoscopy.Weighted.Facet

import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Weyl elements on cocharacters divisible on the roots

A Weyl element `w` of an integral root pairing moves a coweight `y` whose pairings with all roots
are divisible by `k` by `k` times an element of the coroot span. -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace AlgebraicFundamentalGroup

/-- If all roots pair with the coweight `y` into `k ℤ`, then the same holds for `w y`, and
`w y - y` is `k` times an element of the coroot span, for every Weyl element `w`: for a
reflection, `s_α y - y = -⟨α, y⟩ α^∨`. -/
theorem coweightEquiv_sub_eq_smul_of_dvd {Idx M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing Idx ℤ M N) {w : RootPairing.Aut P} (hw : w ∈ P.weylGroup) (k : ℤ) (y : N)
    (hy : ∀ i, k ∣ P.toLinearMap (P.root i) y) :
    (∀ i, k ∣ P.toLinearMap (P.root i) (w.coweightEquiv y)) ∧
      ∃ d ∈ P.corootSpan ℤ, w.coweightEquiv y - y = k • d := by
  induction hw using RootPairing.weylGroup.induction generalizing y with
  | mem j =>
    obtain ⟨c, hc⟩ := hy j
    rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply]
    refine ⟨fun i => ?_, -(c • P.coroot j),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))), ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul]
      rw [hc]
      exact dvd_sub (hy i) (dvd_mul_of_dvd_left (dvd_mul_right k c) _)
    · rw [sub_sub_cancel_left, smul_neg, smul_smul]
      congr 2
  | one => exact ⟨by simpa using hy, 0, zero_mem _, by simp⟩
  | mul x z _ _ hx hz =>
    rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
      LinearEquiv.trans_apply]
    obtain ⟨h1, d1, hd1, e1⟩ := hx y hy
    obtain ⟨h2, d2, hd2, e2⟩ := hz _ h1
    refine ⟨h2, d2 + d1, add_mem hd2 hd1, ?_⟩
    rw [smul_add, ← e1, ← e2]
    abel

/-- **A normalizing point moves cocharacters divisible on the roots by divisible coroot
combinations.** Let `n` normalize the split maximal torus `i : T → H` through `σ`, and let `P`
be a root datum of `i`. If `k` divides `⟨α, ξ⟩` for every root `α`, then `σ_* ξ - ξ = k d` with
`d` in the coroot span. -/
theorem IsNormalizingPoint.exists_sub_eq_smul_of_dvd {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (hH : IsConnectedReductive H)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {i : T.toGrp ⟶ H} (hi : IsMaximalTorus i) {J : Type u}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hP : haveI := hH.isAffineHom; IsRootDatumOf i P)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint i n σ) (k : ℤ) (ξ : cocharacterLattice T)
    (hξ : ∀ j, k ∣ P.toLinearMap (P.root j) ξ) :
    ∃ d ∈ P.corootSpan ℤ, ξ ≫ σ.hom - ξ = k • d := by
  obtain ⟨w, hw, hweight⟩ := IsNormalizingPoint.exists_weylGroup hH hT hi hP hn
  have hcoweight : ∀ y : cocharacterLattice T, w.coweightEquiv y = y ≫ σ.inv := fun y => by
    apply (LinearMap.IsPerfPair.bijective_right P.toLinearMap).1
    apply LinearMap.ext
    intro χ
    rw [LinearMap.flip_apply, LinearMap.flip_apply, ← RootPairing.Equiv.toLinearMap_weightEquiv,
      hweight, hP.1, latticePairing_apply, latticePairing_apply, Category.assoc]
  have hinv : (w⁻¹).coweightEquiv ξ = ξ ≫ σ.hom := by
    have h1 := hcoweight (ξ ≫ σ.hom)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    have h2 : (w * w⁻¹).coweightEquiv (ξ ≫ σ.hom) = ξ ≫ σ.hom := by
      rw [mul_inv_cancel]
      simp
    rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
      LinearEquiv.trans_apply, h1] at h2
    exact h2
  obtain ⟨-, d, hd, he⟩ := coweightEquiv_sub_eq_smul_of_dvd P
    (inv_mem hw) k ξ hξ
  exact ⟨d, hd, hinv ▸ he⟩

end AlgebraicFundamentalGroup

end Langlands.GroupScheme

namespace Langlands.Endoscopy.TransferFactor

open Langlands.GroupScheme

section ConjugatingPoints

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Over an algebraically closed field, a maximal torus contained on rational points in a
maximal torus `j` identifies with it over the ambient group. -/
theorem torusIso_of_points_containment [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {T Z : CommGroupScheme (Spec (CommRingCat.of K))}
    {i : T.toGrp ⟶ G} {j : Z.toGrp ⟶ G}
    (hi : IsMaximalTorus i) (hj : IsMaximalTorus j)
    (h : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Z.toGrp.X,
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.toGrp.X, x ≫ i.hom.hom = z ≫ j.hom.hom) :
    ∃ e : T ≅ Z, CommGroupScheme.groupHom e.hom ≫ j = i := by
  have : Smooth Z.toGrp.X.hom := hj.1.smooth
  have : IsReduced Z.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ Z.toGrp.X.hom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (i := j) hi.2.1 (by
    intro y hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr (h z))
  have : IsIso f := hj.2.2 T i f hi.1 hi.2.1 hf
  let e : T ≅ Z :=
    { hom := Additive.ofMul (asIso f).inv
      inv := Additive.ofMul (asIso f).hom
      hom_inv_id := congrArg Additive.ofMul (asIso f).inv_hom_id
      inv_hom_id := congrArg Additive.ofMul (asIso f).hom_inv_id }
  refine ⟨e, ?_⟩
  change (asIso f).inv ≫ j = i
  rw [Iso.inv_comp_eq]
  exact hf.symm

/-- **Conjugating isomorphisms from points.** Over an algebraically closed `K`, if conjugation by
`h ∈ G(K)` carries the rational points of the pinned torus onto those of the maximal torus
`i : Z → G` (maximal after base change), there is an isomorphism `e` of the pinned torus onto
`Z_K` that is conjugation by `h`. -/
theorem exists_conjugatingIso_of_rationalPoints [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (i : Z.toGrp ⟶ G)
    (pin : GaloisPinningData F K G) (h : affinePoints G (CommAlgCat.of F K))
    (hK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i))
    (hc : ∀ z : affinePoints Z.toGrp (CommAlgCat.of F K),
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ pin.toSplitPinning.torus.toGrp.X,
        h * basePoints F K G (x ≫ pin.toSplitPinning.inclusion.hom.hom) * h⁻¹ =
          affinePointsTarget Z.toGrp i (CommAlgCat.of F K) z) :
    ∃ e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z,
      IsConjugatingIso pin i h e := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let g := (basePoints F K G).symm h
  let j := pin.toSplitPinning.inclusion ≫ ((B.obj G).innerIso g).hom
  have he (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ pin.toSplitPinning.torus.toGrp.X) :
      basePoints F K G (x ≫ j.hom.hom) =
        h * basePoints F K G (x ≫ pin.toSplitPinning.inclusion.hom.hom) * h⁻¹ := by
    unfold j
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      ConjugatingIsoRoots.constantPoint_self, map_mul, map_mul, map_inv]
    simp only [g, MulEquiv.apply_symm_apply]
  have hj := pin.toSplitPinning.isMaximalTorus.comp_iso ((B.obj G).innerIso g)
  obtain ⟨e, heq⟩ := torusIso_of_points_containment (i := j) hj hK (fun z => by
    obtain ⟨x, hx⟩ := hc (basePoints F K Z.toGrp z)
    refine ⟨x, (basePoints F K G).injective ?_⟩
    rw [he, hx]
    exact (Splitting.basePoints_map i z).symm)
  refine ⟨e, fun x => ?_⟩
  rw [heq]
  exact he x

/-- A torus admitting a conjugating isomorphism from the pinned torus is maximal after base
change. -/
theorem isMaximalTorus_baseChange_of_isConjugatingIso [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (dH : GaloisPinningData F K H) {TH : CommGroupScheme (Spec (CommRingCat.of F))}
    {iH : TH.toGrp ⟶ H} {h : affinePoints H (CommAlgCat.of F K)}
    {e : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) :
    IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map iH) := by
  let eG : dH.toSplitPinning.torus.toGrp ≅
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH).toGrp :=
    { hom := CommGroupScheme.groupHom e.hom
      inv := CommGroupScheme.groupHom e.inv
      hom_inv_id := by
        change CommGroupScheme.groupHom (e.hom ≫ e.inv) = _
        rw [e.hom_inv_id]
        rfl
      inv_hom_id := by
        change CommGroupScheme.groupHom (e.inv ≫ e.hom) = _
        rw [e.inv_hom_id]
        rfl }
  have h1 := dH.toSplitPinning.isMaximalTorus.comp_iso
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso ((basePoints F K H).symm h))
  rw [ConjugatingIsoRoots.square dH iH h e he] at h1
  exact (IsMaximalTorus.iso_comp_iff eG _).mp h1

/-- A homomorphism that is a maximal torus after base change is injective on `K`-points. -/
theorem affinePointsTarget_injective_of_baseChange {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (hK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i)) :
    Function.Injective (affinePointsTarget T.toGrp i (CommAlgCat.of F K)) := by
  let := hK.2.1.mono
  intro x y hxy
  apply (basePoints F K T.toGrp).symm.injective
  have h1 := Splitting.basePoints_map i ((basePoints F K T.toGrp).symm x)
  have h2 := Splitting.basePoints_map i ((basePoints F K T.toGrp).symm y)
  rw [MulEquiv.apply_symm_apply] at h1 h2
  rw [hxy, ← h2] at h1
  have h3 := (basePoints F K G).injective h1
  apply Over.OverMorphism.ext
  apply (cancel_mono ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left).mp
  exact congrArg (fun z => z.left) h3

/-- Every rational point of `T_H` is the conjugate by `h` of a rational point of the pinned
torus when `e` is conjugation by `h`. -/
theorem exists_embed_of_isConjugatingIso {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (dH : GaloisPinningData F K H)
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} {iH : TH.toGrp ⟶ H}
    {h : affinePoints H (CommAlgCat.of F K)}
    {e : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) (z : affinePoints TH.toGrp (CommAlgCat.of F K)) :
    ∃ x, affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z = h * Splitting.embed dH x * h⁻¹ := by
  let y := (basePoints F K TH.toGrp).symm z
  refine ⟨rationalPoints.map (CommGroupScheme.groupHom e.inv) y, ?_⟩
  have h1 := Splitting.conjugating dH he (rationalPoints.map (CommGroupScheme.groupHom e.inv) y)
  have h2 : rationalPoints.map (CommGroupScheme.groupHom e.hom)
      (rationalPoints.map (CommGroupScheme.groupHom e.inv) y) = y := by
    change (y ≫ (CommGroupScheme.groupHom e.inv).hom.hom) ≫
      (CommGroupScheme.groupHom e.hom).hom.hom = y
    have hcancel := congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) e.inv_hom_id
    change (CommGroupScheme.groupHom e.inv).hom.hom ≫ (CommGroupScheme.groupHom e.hom).hom.hom =
      𝟙 _ at hcancel
    rw [Category.assoc, hcancel]
    exact Category.comp_id _
  rw [h2, MulEquiv.apply_symm_apply] at h1
  exact h1

/-- **Points normalizing a maximal torus move cocharacters divisible on the roots by divisible
coroot combinations.** Let `e` be conjugation by `h_c` from the pinned torus of `dH` onto
`T_{H,K}`, and let `n ∈ H(K)` normalize `i_H(T_H(K))`. If the cocharacter `ξ'` of `T_{H,K}` is
`Int(n) ∘ ξ` on `K`-points and `k` divides `⟨α, e⁻¹ ξ⟩` for every root `α` of the pinning, then
`e⁻¹ ξ' - e⁻¹ ξ = k d` with `d` in the coroot span. -/
theorem exists_sub_eq_smul_of_conj_points [IsAlgClosed K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (dH : GaloisPinningData F K H) {TH : CommGroupScheme (Spec (CommRingCat.of F))}
    {iH : TH.toGrp ⟶ H} {hc : affinePoints H (CommAlgCat.of F K)}
    {e : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH hc e) (n : affinePoints H (CommAlgCat.of F K))
    (hn : ∀ z : affinePoints TH.toGrp (CommAlgCat.of F K), ∃ z',
      n⁻¹ * affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z * n =
        affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z')
    (ξ ξ' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH))
    (hξ : ∀ c : Kˣ,
      affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) (Splitting.eval TH ξ' c) =
        n * affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) (Splitting.eval TH ξ c) * n⁻¹)
    (k : ℤ) (hk : ∀ j, k ∣ dH.toSplitPinning.rootDatum.toLinearMap
      (dH.toSplitPinning.rootDatum.root j) (ξ ≫ e.inv)) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ, ξ' ≫ e.inv - ξ ≫ e.inv = k • d := by
  have hconj : ∀ z : affinePoints TH.toGrp (CommAlgCat.of F K),
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ dH.toSplitPinning.torus.toGrp.X,
        (n * hc) * basePoints F K H (x ≫ dH.toSplitPinning.inclusion.hom.hom) * (n * hc)⁻¹ =
          affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z := by
    intro z
    obtain ⟨z', hz'⟩ := hn z
    obtain ⟨x, hx⟩ := exists_embed_of_isConjugatingIso dH he z'
    refine ⟨x, ?_⟩
    change (n * hc) * Splitting.embed dH x * (n * hc)⁻¹ = _
    calc
      _ = n * (hc * Splitting.embed dH x * hc⁻¹) * n⁻¹ := by group
      _ = n * affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z' * n⁻¹ := by rw [← hx]
      _ = _ := by rw [← hz']; group
  obtain ⟨e', he'⟩ := exists_conjugatingIso_of_rationalPoints iH dH (n * hc)
    (isMaximalTorus_baseChange_of_isConjugatingIso dH he) hconj
  have hN := isNormalizingPoint_of_isConjugatingIso dH he he'
  obtain ⟨d, hd, hde⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_sub_eq_smul_of_dvd
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isSplitTorus
    dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isRootDatum hN k (ξ ≫ e.inv) hk
  refine ⟨d, hd, ?_⟩
  have hξ' : ξ ≫ e.inv ≫ e'.hom = ξ' := by
    apply Splitting.eval_injective dH e
    intro c
    apply affinePointsTarget_injective_of_baseChange
      (isMaximalTorus_baseChange_of_isConjugatingIso dH he)
    have h3 := Splitting.conjugating_eval dH he' (ξ ≫ e.inv) c
    have h4 := Splitting.conjugating_eval dH he (ξ ≫ e.inv) c
    rw [Category.assoc, e.inv_hom_id, Category.comp_id] at h4
    rw [← Category.assoc, h3, hξ, h4]
    group
  rw [← hξ']
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using hde

/-- **The Galois twist of a comparison of conjugating isomorphisms.** Let `e_H`, `e'_H` be
conjugations by `h_H`, `h'_H` from the pinned torus of `dH` onto the maximal tori `T_{H,K}` and
`T'_{H,K}`, let `φ = e_H ∘ e'_H⁻¹ : T'_{H,K} → T_{H,K}`, and let `e_c` be a further conjugating
isomorphism onto `T_{H,K}`. For `σ ∈ Γ` and a cocharacter `b` of `T'_{H,K}`, if `k` divides
`⟨α, e_c⁻¹ φ(σ b)⟩` for every root `α` of the pinning, then
`e_c⁻¹ σ(φ b) - e_c⁻¹ φ(σ b) = k d` with `d` in the coroot span. On `K`-points `σ(φ) φ⁻¹` is
conjugation by `σ(g) g⁻¹`, `g = h_H h'_H⁻¹`, which normalizes `T_H(K)`. -/
theorem exists_galoisTwist_sub_eq_smul [IsAlgClosed K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (dH : GaloisPinningData F K H) {TH TH' : CommGroupScheme (Spec (CommRingCat.of F))}
    {iH : TH.toGrp ⟶ H} {iH' : TH'.toGrp ⟶ H}
    {hc hH hH' : affinePoints H (CommAlgCat.of F K)}
    {ec eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    {eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH'}
    (hec : IsConjugatingIso dH iH hc ec) (heH : IsConjugatingIso dH iH hH eH)
    (heH' : IsConjugatingIso dH iH' hH' eH') (σ : K ≃ₐ[F] K)
    (b : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH'))
    (k : ℤ) (hk : ∀ j, k ∣ dH.toSplitPinning.rootDatum.toLinearMap
      (dH.toSplitPinning.rootDatum.root j)
        ((cocharacterLattice.galoisRepresentation F K TH' σ b ≫ eH'.inv ≫ eH.hom) ≫ ec.inv)) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ,
      cocharacterLattice.galoisRepresentation F K TH σ (b ≫ eH'.inv ≫ eH.hom) ≫ ec.inv -
        (cocharacterLattice.galoisRepresentation F K TH' σ b ≫ eH'.inv ≫ eH.hom) ≫ ec.inv =
          k • d := by
  have hφ : ∀ (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH'))
      (c : Kˣ), affinePointsTarget TH.toGrp iH (CommAlgCat.of F K)
        (Splitting.eval TH (m ≫ eH'.inv ≫ eH.hom) c) =
        (hH * hH'⁻¹) * affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F K)
          (Splitting.eval TH' m c) * (hH * hH'⁻¹)⁻¹ := by
    intro m c
    have h1 := Splitting.conjugating_eval dH heH (m ≫ eH'.inv) c
    have h2 := Splitting.conjugating_eval dH heH' (m ≫ eH'.inv) c
    rw [Category.assoc, eH'.inv_hom_id, Category.comp_id] at h2
    rw [← Category.assoc, h1, h2]
    group
  have hg' : ∀ y : affinePoints TH'.toGrp (CommAlgCat.of F K), ∃ z,
      (hH * hH'⁻¹) * affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F K) y * (hH * hH'⁻¹)⁻¹ =
        affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z := by
    intro y
    obtain ⟨x, hx⟩ := exists_embed_of_isConjugatingIso dH heH' y
    refine ⟨basePoints F K TH.toGrp (rationalPoints.map (CommGroupScheme.groupHom eH.hom) x), ?_⟩
    rw [Splitting.conjugating dH heH, hx]
    group
  have hg'' : ∀ z : affinePoints TH.toGrp (CommAlgCat.of F K), ∃ y,
      (hH * hH'⁻¹)⁻¹ * affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z * (hH * hH'⁻¹) =
        affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F K) y := by
    intro z
    obtain ⟨x, hx⟩ := exists_embed_of_isConjugatingIso dH heH z
    refine ⟨basePoints F K TH'.toGrp (rationalPoints.map (CommGroupScheme.groupHom eH'.hom) x), ?_⟩
    rw [Splitting.conjugating dH heH', hx]
    group
  generalize hH * hH'⁻¹ = g at hφ hg' hg''
  refine exists_sub_eq_smul_of_conj_points dH hec ((σ • g) * g⁻¹) ?_ _ _ ?_ k hk
  · intro z
    obtain ⟨y, hy⟩ := hg'' (σ⁻¹ • z)
    obtain ⟨z', hz'⟩ := hg' (σ • y)
    refine ⟨z', ?_⟩
    have h3 : (σ • g)⁻¹ * affinePointsTarget TH.toGrp iH (CommAlgCat.of F K) z * (σ • g) =
        affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F K) (σ • y) := by
      rw [← Splitting.smul_target, ← hy, smul_mul', smul_mul', smul_inv', Splitting.smul_target,
        smul_inv_smul]
    rw [← hz', ← h3]
    group
  · intro c
    obtain ⟨a, rfl⟩ := (Units.mapEquiv σ.toMulEquiv).surjective c
    have hc' : (Units.mapEquiv σ.toMulEquiv) a = Units.map σ.toMonoidHom a := rfl
    rw [hc', ← Splitting.smul_eval, ← Splitting.smul_target, hφ, hφ, ← Splitting.smul_eval,
      smul_mul', smul_mul', smul_inv', Splitting.smul_target]
    group

end ConjugatingPoints

section Choice

open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- For admissible choices `c`, the transport of `s_T` along any conjugating isomorphism `e_H`
onto `T_{H,K}` and the admissible embedding maps to `s` under `jH`: transports along two
conjugating isomorphisms differ by coroots, on which `s_T` is trivial. -/
theorem dualTorus_transport_eq_of_isConjugatingIso
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH) :
    jH (c.sT.comp (cocharacterTransport dH eH c.embedding).toMultiplicative) = D.s := by
  obtain ⟨hH₀, eH₀, hconj, hdual⟩ := hc.dualTorus_eq
  obtain ⟨xH, -, -, -, -, -, hL⟩ := hdata.dualH
  have hs : jH (c.sT.comp (cocharacterTransport dH eH₀ c.embedding).toMultiplicative) = D.s :=
    (hdual c.sT).symm.trans hc.sT
  have hker := apply_corootSpan_eq_one D q hL.1 hs
  have heq : c.sT.comp (cocharacterTransport dH eH c.embedding).toMultiplicative =
      c.sT.comp (cocharacterTransport dH eH₀ c.embedding).toMultiplicative := by
    refine MonoidHom.ext fun ξ => ?_
    change c.sT (Multiplicative.ofAdd (cocharacterTransport dH eH c.embedding
        (Multiplicative.toAdd ξ))) =
      c.sT (Multiplicative.ofAdd (cocharacterTransport dH eH₀ c.embedding
        (Multiplicative.toAdd ξ)))
    generalize Multiplicative.toAdd ξ = y
    rw [← cocharacterTransport_trans dH eH₀ eH c.embedding]
    have hm := sub_mem_corootSpan_of_isConjugatingIso dH hconj heH y
    have h1 : c.sT (Multiplicative.ofAdd (cocharacterTransport dH eH₀ c.embedding
        (y ≫ (eH ≪≫ eH₀.symm).hom - y))) = 1 := hker _ hm
    rw [← sub_add_cancel (y ≫ (eH ≪≫ eH₀.symm).hom) y, map_add, ofAdd_add, map_mul, h1,
      one_mul]
  rw [heq]
  exact hs

/-- **`s_T` is trivial on the Galois twist of a comparison of conjugating isomorphisms.** For
admissible choices `c`, conjugating isomorphisms `e_H` onto `T_{H,K}` and `e'_H` onto `T'_{H,K}`,
`φ = e_H ∘ e'_H⁻¹`, `σ ∈ Γ` and a cocharacter `b` of `T'_{H,K}` such that `k ≠ 0` divides
`⟨α, e'_H⁻¹ σ b⟩` for every root `α` of the pinning of `H`: if `k x = σ(φ b) - φ(σ b)`, then
`s_T(f_* x) = 1` for the admissible embedding `f`. -/
theorem sT_galoisTwist_eq_one [IsAlgClosed K] [Smooth H.X.hom]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {TH' : CommGroupScheme (Spec (CommRingCat.of F))} {iH' : TH'.toGrp ⟶ H}
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH'}
    (heH : IsConjugatingIso dH c.inclusionH hH eH) (heH' : IsConjugatingIso dH iH' hH' eH')
    (σ : K ≃ₐ[F] K)
    (b : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH'))
    {k : ℤ} (hk0 : k ≠ 0)
    (hk : ∀ j, k ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j)
      (cocharacterLattice.galoisRepresentation F K TH' σ b ≫ eH'.inv))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH))
    (hx : k • x = cocharacterLattice.galoisRepresentation F K c.torusH σ (b ≫ eH'.inv ≫ eH.hom) -
      cocharacterLattice.galoisRepresentation F K TH' σ b ≫ eH'.inv ≫ eH.hom) :
    c.sT (Multiplicative.ofAdd
      (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)) = 1 := by
  obtain ⟨d, hd, hde⟩ := exists_galoisTwist_sub_eq_smul dH heH heH heH' σ b k (by
    intro j
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hk j)
  have hxd : x ≫ eH.inv = d := by
    have := dH.toSplitPinning.isSplitTorus.torsionFree_cocharacterLattice
    apply smul_right_injective _ hk0
    change k • (x ≫ eH.inv) = k • d
    rw [← hde, ← Preadditive.zsmul_comp, hx, Preadditive.sub_comp]
  have hs := dualTorus_transport_eq_of_isConjugatingIso hdata hc heH
  obtain ⟨xH, -, -, -, -, -, hL⟩ := hdata.dualH
  have h1 := apply_corootSpan_eq_one D q hL.1 hs d hd
  rw [← hxd] at h1
  change c.sT (Multiplicative.ofAdd ((x ≫ eH.inv) ≫ eH.hom ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)) = 1 at h1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h1

end Choice

end Langlands.Endoscopy.TransferFactor

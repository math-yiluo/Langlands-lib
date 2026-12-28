import Langlands.Endoscopy.Rigid.IntrinsicIndependenceStatement
import Langlands.Endoscopy.TransferFactor.WeilRootCorrespondenceProof
import Langlands.Endoscopy.TransferFactor.WeilTorusTransportProof

/-! # Comparing admissible isomorphisms for a strongly regular pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Generic Langlands.Endoscopy.TransferFactor
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Intrinsic

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

/-- The coroots and their dual linear forms used in the Weyl comparison. -/
def RootsAgree (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus) : Prop :=
    ∀ j : dH.toSplitPinning.rootIndex, ∃ i : dG.toSplitPinning.rootIndex,
      ℓ (dH.toSplitPinning.rootDatum.coroot j) = dG.toSplitPinning.rootDatum.coroot i ∧
      ∀ y : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root i) (ℓ y) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y

/-- The pinned realizations give the root correspondence by the invariant root form. -/
theorem rootsAgree {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    {D : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {dG : GaloisPinningData F K XG.G} {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH} {s₀ sH : WF → ComplexGL L.n}
    (hd : IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH) :
    RootsAgree dG dH ℓ := by
  intro j
  have hcompat := hd.refined.dualTori
  obtain ⟨Ĝ, -, hjG, -, hsplitG⟩ := hd.dualG
  obtain ⟨hH, Ĥ, -, hjH, -, -⟩ := hd.dualH
  subst hjG hjH
  obtain ⟨i, hi⟩ := Weil.RootCorrespondence.exists_coroot_eq _ _ ℓ hcompat.positive j
  refine ⟨i, hi, fun y => ?_⟩
  obtain ⟨n, σ, hn, hσ⟩ := Ĥ.pinning.isRootDatum.2.2 (Ĥ.datum.indexEquiv.symm j)
  obtain ⟨w, hw, hwy⟩ := Weil.RootCorrespondence.exists_weylGroup_of_normalizingPoint Ĝ Ĥ ℓ D.le
    hcompat.torus hsplitG.1.centralizer_le hn _
    (Weil.RootCorrespondence.weightEquiv_characterAut_of_reflection Ĥ hσ)
  have := Fintype.ofFinite Ĝ.pinning.rootIndex
  exact Weil.RootCorrespondence.pairing_eq_of_equiv _ _ _ Ĝ.datum ℓ hi hw hwy y

/-- The base change of an affine group scheme is affine. -/
private local instance torusTransportBaseChangeIsAffineHom {F K : Type u} [Field F] [Field K]
    [Algebra F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}

/-- Every maximal torus containing the matched element of `H` realizes its centralizer. -/
theorem centralizerH [Smooth H.X.hom] {G' : GroupScheme (Spec (CommRingCat.of F))}
    {invIso : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
    {γH : affinePoints H (CommAlgCat.of F F)} {δ : affinePoints G' (CommAlgCat.of F F)}
    (hm : IsStrongRigidMatch dG dH ℓ invIso γH δ)
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} {i : TH.toGrp ⟶ H} (hi : IsMaximalTorus i)
    {p : affinePoints TH.toGrp (CommAlgCat.of F F)}
    (hp : affinePointsTarget TH.toGrp i (CommAlgCat.of F F) p = γH) : CentralizerLeImage F K i γH := by
  obtain ⟨_, T, _, j, _, x, _, -, hj, -, -, hx, hr, -⟩ := hm
  have hc : CentralizerLeImage F K j γH := by
    intro g hg
    rw [hr, pointCentralizer, Subgroup.mem_centralizer_iff]
    rintro h (rfl : h = _)
    exact hg.symm
  obtain ⟨e, he, -⟩ := exists_torusHIso_of_centralizer j hj i hi γH x p hx hp hc
  intro g hg
  obtain ⟨y, rfl⟩ := hc g hg
  refine ⟨affinePointsTarget _ (CommGroupScheme.groupHom e.hom) (CommAlgCat.of F K) y, ?_⟩
  rw [← he]
  rfl

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
set_option maxHeartbeats 1400000 in
/-- Transport both centralizer tori. The Weyl argument forces the admissible square to commute. -/
theorem compare [Smooth G.X.hom] [Smooth H.X.hom]
    (hr : RootsAgree dG dH ℓ)
    {T T' U U' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {j : U.toGrp ⟶ H} {j' : U'.toGrp ⟶ H}
    (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i') (hj : IsMaximalTorus j) (hj' : IsMaximalTorus j')
    {f : U ⟶ T} {f' : U' ⟶ T'}
    (ha : IsAdmissibleEmbedding dG dH ℓ i j f) (ha' : IsAdmissibleEmbedding dG dH ℓ i' j' f')
    {γH : affinePoints H (CommAlgCat.of F F)} (hcH : CentralizerLeImage F K j γH)
    {p : affinePoints U.toGrp (CommAlgCat.of F F)} {p' : affinePoints U'.toGrp (CommAlgCat.of F F)}
    (hp : affinePointsTarget _ j (CommAlgCat.of F F) p = γH)
    (hp' : affinePointsTarget _ j' (CommAlgCat.of F F) p' = γH)
    {δ δ' : affinePoints G (CommAlgCat.of F F)}
    (hδ₁ : affinePointsTarget _ i (CommAlgCat.of F F)
      (affinePointsTarget _ (CommGroupScheme.groupHom f) (CommAlgCat.of F F) p) = δ)
    (hδ₂ : affinePointsTarget _ i' (CommAlgCat.of F F)
      (affinePointsTarget _ (CommGroupScheme.groupHom f') (CommAlgCat.of F F) p') = δ')
    (hc : CentralizerLeImage F K i δ) (hc' : CentralizerLeImage F K i' δ')
    (x : affinePoints G (CommAlgCat.of F K))
    (hx : x * GaloisPoint.extend F K G δ * x⁻¹ = GaloisPoint.extend F K G δ') :
    ∃ (φ : T ≅ T') (ψ : U ≅ U'), f ≫ φ.hom = ψ.hom ≫ f' ∧
      CommGroupScheme.groupHom ψ.hom ≫ j' = j ∧
      ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
        affinePointsTarget _ i' (CommAlgCat.of F K)
          (affinePointsTarget _ (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
            x * affinePointsTarget _ i (CommAlgCat.of F K) t * x⁻¹ := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨g, e, gH, eH, he, heH, hadm⟩ := ha
  obtain ⟨g', e', gH', eH', he', heH', hadm'⟩ := ha'
  let a := affinePointsTarget _ (CommGroupScheme.groupHom f) (CommAlgCat.of F F) p
  let a' := affinePointsTarget _ (CommGroupScheme.groupHom f') (CommAlgCat.of F F) p'
  have hy : affinePointsTarget _ i (CommAlgCat.of F K) (GaloisPoint.extend F K _ a) =
      GaloisPoint.extend F K G δ := by rw [affinePointsTarget_galoisExtend]; exact congrArg _ hδ₁
  have hy' : affinePointsTarget _ i' (CommAlgCat.of F K) (GaloisPoint.extend F K _ a') =
      GaloisPoint.extend F K G δ' := by rw [affinePointsTarget_galoisExtend]; exact congrArg _ hδ₂
  have hcT : ∀ z, z * affinePointsTarget _ i (CommAlgCat.of F K) (GaloisPoint.extend F K _ a) =
      affinePointsTarget _ i (CommAlgCat.of F K) (GaloisPoint.extend F K _ a) * z →
      z ∈ (affinePointsTarget _ i (CommAlgCat.of F K)).range := by rw [hy]; exact hc
  obtain ⟨φ, hφ₀⟩ := exists_torusIso_of_centralizer i hi i' hi' δ 1 x a a'
    (by rw [hy, inv_one, one_mul, mul_one]) (hx.trans hy'.symm) hcT (by rw [hy']; exact hc')
  have hφ := hφ₀
  simp only [inv_one, mul_one] at hφ
  obtain ⟨ψ, hψ, hψpt⟩ := exists_torusHIso_of_centralizer j hj j' hj' γH p p' hp hp' hcH
  refine ⟨φ, ψ, ?_, hψ, hφ⟩
  -- `φ ∘ f = f' ∘ ψ`: the Weyl argument over `K`
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1
      hi
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left := hiGK.2.1
  have : IsClosedImmersion i'.hom.hom.left := hi'.2.1
  have : Mono i'.hom.hom := Over.mono_of_mono_left _
  -- the map `L : T̄_H → T̄` of split tori
  let Lm : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ e.inv
  let Lm' : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f' ≫ e'.inv
  have hLy : ∀ y₀, ℓ y₀ = y₀ ≫ Lm := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫
      e.inv
    rw [← Category.assoc eH.hom, ← Category.assoc y₀, hadm y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLy' : ∀ y₀, ℓ y₀ = y₀ ≫ Lm' := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH'.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map f' ≫ e'.inv
    rw [← Category.assoc eH'.hom, ← Category.assoc y₀, hadm' y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLL : Lm = Lm' := IsSplitTorus.hom_ext_of_cocharacters_over_field
    dH.toSplitPinning.isSplitTorus (fun y₀ => (hLy y₀).symm.trans (hLy' y₀))
  have hcorr : ∀ j, ∃ a, dH.toSplitPinning.rootDatum.coroot j ≫ Lm =
        dG.toSplitPinning.rootDatum.coroot a ∧
      ∀ y₀ : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) (y₀ ≫ Lm) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y₀ := by
    intro j
    obtain ⟨a, h1, h2⟩ := hr j
    exact ⟨a, by rw [← hLy, h1], fun y₀ => by rw [← hLy, h2]⟩
  have hf : eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
      Lm ≫ e.hom := by
    simp only [Lm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf' : eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f' =
      Lm ≫ e'.hom := by
    rw [hLL]
    simp only [Lm', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- `φ` and `ψ` over `K`
  have hφK := (baseChange_innerIso_eq_of_points (K := K) hi.1 i i'
    φ.hom x hφ).symm
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map j' =
      (GroupScheme.baseChange (algebraBaseMap F K)).map j := by
    rw [← hψ, Functor.map_comp]
    rfl
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K U.toGrp).symm (GaloisPoint.extend F K _ p) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).hom.hom =
      (basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ a) := by
    apply (basePoints F K T.toGrp).injective
    change basePoints F K T.toGrp
      ((basePoints F K U.toGrp).symm (GaloisPoint.extend F K _ p) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom f)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
  -- `φ(γ_T) = γ_{T'}` on `K`-points
  have hφγ : affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ a) = GaloisPoint.extend F K _ a' := by
    apply (cancel_mono i'.hom.hom).mp
    have h1 := hφ (GaloisPoint.extend F K _ a)
    exact h1.trans (by rw [hy, hx]; exact hy'.symm)
  -- `f'(ψ(δ_H)) = γ_{T'}` on `K`-points
  have hψγ : affinePointsTarget U.toGrp
      (CommGroupScheme.groupHom (ψ.hom ≫ f')) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ p) = GaloisPoint.extend F K _ a' := by
    rw [affinePointsTarget_galoisExtend]
    congr 1
    change affinePointsTarget U'.toGrp (CommGroupScheme.groupHom f')
      (CommAlgCat.of F F)
      (affinePointsTarget U.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        p) = _
    rw [hψpt]
  have hfix : (basePoints F K U.toGrp).symm (GaloisPoint.extend F K _ p) ≫
      (CommGroupScheme.groupHom
        (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map f')).hom.hom =
      (basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ a) ≫
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ).hom).hom.hom := by
    apply (basePoints F K T'.toGrp).injective
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
      basePoints_comp_baseChange_groupHom, basePoints_comp_baseChange_groupHom,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hφγ, hψγ]
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcent : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ a) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
        ((basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ a) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints i (GaloisPoint.extend F K _ a)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints i (basePoints F K G x)).mp (hcT _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hweyl := comp_eq_comp_of_weyl dG.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i')
    dH.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map j)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map j')
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isMaximalTorus
    dH.toSplitPinning.isSplitTorus dG.toSplitPinning.isSplitTorus
    dH.toSplitPinning.rootDatum dH.toSplitPinning.isRootDatum
    dG.toSplitPinning.rootDatum dG.toSplitPinning.isRootDatum Lm hcorr e e' eH eH'
    ((basePoints F K G).symm g) ((basePoints F K G).symm g')
    ((basePoints F K H).symm gH) ((basePoints F K H).symm gH')
    (IsConjugatingIso.groupHom_comp_baseChange_eq he)
    (IsConjugatingIso.groupHom_comp_baseChange_eq he')
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH)
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH')
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f') hf hf'
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
    ((basePoints F K G).symm x) hφK
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) hψK
    ((basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ a)) hcent
    ((basePoints F K U.toGrp).symm (GaloisPoint.extend F K _ p)) hδ hfix
  -- descend the equality along the faithful base change
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply Additive.toMul.injective
  apply (GroupScheme.baseChange (algebraBaseMap F K)).map_injective
  change CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (f ≫ φ.hom)) =
    CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (ψ.hom ≫ f'))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ hweyl

end Langlands.Endoscopy.Rigid.Intrinsic

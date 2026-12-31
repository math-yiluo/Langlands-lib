import Langlands.Endoscopy.TransferFactor.WeilInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.ArchInnerFormStatements
import Langlands.Endoscopy.TransferFactor.ArchInnerTransport

/-! # Independence of the archimedean inner-form factor -/

noncomputable section

attribute [local instance] Langlands.Endoscopy.TransferFactor.baseChangeAffine

section

set_option linter.unusedSectionVars false

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)

/-- For admissible choices `c` and any root datum `P` of the maximal torus `T_H` of `H` over `K`,
the embedding `f : T_H → T` carries every coroot `β^∨` of `P` to a coroot `α^∨` of the root
datum of `(G, T)` of `c`, and the root `α` pulls back along `f` to `β`. -/
theorem exists_coroot_eq_of_isQuasiSplitChoice {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {J : Type u} [Finite J]
    (P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)))
    (hP : IsRootDatumOf ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) P)
    (j : J) :
    ∃ a, P.coroot j ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        c.rootDatum.coroot a ∧
      ∀ y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
        c.rootDatum.toLinearMap (c.rootDatum.root a)
            (y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) =
          P.toLinearMap (P.root j) y := by
  have hHr := hd.reductiveH
  obtain ⟨hH, eH, he, -, f, hf⟩ := Weil.transported_coroots hd hc
  have hiH : IsMaximalTorus c.inclusionH :=
    conjugatingIsoMaximalTorus.{u} F K H hHr dH c.torusH c.inclusionH hH eH he
  obtain ⟨fH, hfH⟩ :=
    conjugatingIsoRoots.{u} F K H hHr dH c.torusH c.inclusionH hiH hH eH he J P hP
  let φ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus) →+
      characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH) :=
    characterLattice.precompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
  let ψ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus) :=
    Preadditive.rightComp _ ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
  have hadj : ∀ x ν, c.rootDatumH.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν := by
    intro x ν
    rw [hc.rootSubpairing.pairing, hc.rootDatum.1, hP.1]
    exact latticePairing_comp_hom _ x ν
  have hφ : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).mpr (Weil.eq_zero_of_embedding_comp_eq_zero hc)
  have hQroots : ∀ k, (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
      c.rootDatumH.root k ∈
        roots ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) := by
    intro k
    have hk : c.rootDatumH.root k ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
      rw [← Finset.mem_coe, ← hc.rootsH]
      exact ⟨k, rfl⟩
    classical
    unfold rootFinsetFrom at hk
    exact (Finset.mem_filter.mp hk).2
  have hmaps : ∀ k, φ (c.rootDatumH.root k) ∈ Set.range P.root := fun k => by
    rw [hP.2.1]
    exact hQroots k
  have hsurj := exists_eq_of_mem_range_of_card c.rootDatumH.root P.root φ hφ hmaps f fH
  have hcor : c.rootDatumH.coroot (f (fH.symm j)) = ψ (P.coroot j) := by
    have h1 := (hfH (fH.symm j)).2
    rw [Equiv.apply_symm_apply] at h1
    rw [hf, ← h1]
    change _ = (_ ≫ eH.hom) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding
    rw [Category.assoc]
    rfl
  have hmatch : P.root j = φ (c.rootDatumH.root (f (fH.symm j))) :=
    root_eq_of_coroot P c.rootDatumH φ ψ hadj hmaps hsurj hcor
  obtain ⟨a, ha, hca⟩ := hc.rootSubpairing.root (f (fH.symm j))
  refine ⟨a, ?_, fun y => ?_⟩
  · rw [← hca, hcor]
    rfl
  · rw [hmatch, ha, hc.rootDatum.1, hP.1]
    exact latticePairing_comp_hom _ _ y

/-- Let `c` be admissible choices for `(γ_H, γ_G)` with `γ_G` strongly regular, and let
`f : T'_H → S` be any admissible embedding of a maximal torus `i'_H : T'_H → H` into a maximal
torus `i_S : S → G`, with a point `δ'_H ∈ T'_H(F)` mapping to `γ_H` and to `δ_S = f(δ'_H)`, such
that the centralizer of `δ_S` in `G(K)` lies in `S(K)`. If `y ∈ G(K)` conjugates `δ_S` to the
image `γ_T = f_c(δ_H)` of `c`, there are isomorphisms `φ : T ≅ S` and `ψ : T_H ≅ T'_H` over `F`
with `φ ∘ f_c = f ∘ ψ`, `i'_H ∘ ψ = i_H`, `ψ(δ_H) = δ'_H`, and `φ = Int(y⁻¹)` on `K`-points
(the admissible embedding of a strongly regular point is unique up to these isomorphisms; this
comparison is used in Kaletha, *Rigid inner forms of real and p-adic groups*, 2016, proof of
Proposition 5.6). -/
theorem exists_torusIso_comp_eq_of_isAdmissibleEmbedding
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {S TH : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsMaximalTorus iS) {iH : TH.toGrp ⟶ H} (hiH : IsMaximalTorus iH) {f : TH ⟶ S}
    (hf : IsAdmissibleEmbedding dG dH ℓ iS iH f)
    {δH : affinePoints TH.toGrp (CommAlgCat.of F F)}
    (hδH : affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = γH)
    {δS : affinePoints S.toGrp (CommAlgCat.of F F)}
    (hδS : affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH = δS)
    (hcS : CentralizerLeImage F K iS (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS))
    {y : affinePoints G (CommAlgCat.of F K)}
    (hy : y * GaloisPoint.extend F K G (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS) *
        y⁻¹ =
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
        (GaloisPoint.extend F K c.torus.toGrp c.image)) :
    ∃ (φ : c.torus ≅ S) (ψ : c.torusH ≅ TH),
      c.embedding ≫ φ.hom = ψ.hom ≫ f ∧
      CommGroupScheme.groupHom ψ.hom ≫ iH = c.inclusionH ∧
      affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        c.point = δH ∧
      ∀ t : affinePoints c.torus.toGrp (CommAlgCat.of F K),
        affinePointsTarget S.toGrp iS (CommAlgCat.of F K)
            (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom)
              (CommAlgCat.of F K) t) =
          y⁻¹ * affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) t * y := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨gc, ec, gHc, eHc, hec, heHc, hadmc⟩ := hc.admissible
  obtain ⟨gf, ef, gHf, eHf, hef, heHf, hadmf⟩ := hf
  have hiHc : IsMaximalTorus c.inclusionH :=
    conjugatingIsoMaximalTorus.{u} F K H hHr dH c.torusH c.inclusionH gHc eHc heHc
  -- the centralizers of `γ_T` in `G(K)` and of `γ_H` in `H(K)`
  have hcT := Weil.choiceCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG c hreg hc
  have hcH := Weil.endoscopicCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  -- the isomorphism `φ : T ≅ S`
  have hy' : (1 : affinePoints G (CommAlgCat.of F K)) *
      GaloisPoint.extend F K G (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS) * 1⁻¹ =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp δS) := by
    rw [one_mul, inv_one, mul_one, affinePointsTarget_galoisExtend]
  have hcS' : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget S.toGrp iS (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp δS) =
        affinePointsTarget S.toGrp iS (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp δS) *
          g →
      g ∈ (affinePointsTarget S.toGrp iS (CommAlgCat.of F K)).range := by
    intro g hg
    rw [affinePointsTarget_galoisExtend] at hg
    exact hcS g hg
  obtain ⟨φ, hφ⟩ := exists_torusIso_of_centralizer (K := K) c.inclusion c.isMaximal iS hiS
    (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS) y 1 c.image δS hy hy' hcT hcS'
  have hφ' : ∀ t : affinePoints c.torus.toGrp (CommAlgCat.of F K),
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K)
          (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom)
            (CommAlgCat.of F K) t) =
        y⁻¹ * affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) t * y := by
    intro t
    rw [hφ t, one_mul, inv_inv]
  -- the isomorphism `ψ : T_H ≅ T'_H`
  obtain ⟨ψ, hψ, hψpt⟩ := exists_torusHIso_of_centralizer (K := K) c.inclusionH hiHc iH hiH γH
    c.point δH hc.point hδH hcH
  refine ⟨φ, ψ, ?_, hψ, hψpt, hφ'⟩
  -- `φ ∘ f_c = f ∘ ψ`: the Weyl argument over `K`, on the tori of `c`
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have : IsClosedImmersion iS.hom.hom.left := hiS.2.1
  have : Mono iS.hom.hom := Over.mono_of_mono_left _
  have hiHK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) :=
    (maximalTorusBaseChange F K H c.torusH c.inclusionH hiHc.1 hiHc.2.1).1 hiHc
  have hHK := hHr.baseChange_fieldPoint (algebraBaseMap F K)
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiHc.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hHK _ hTHK _ hiHK
  have hcorr := exists_coroot_eq_of_isQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd hc P hP
  -- the maps of the pinned tori
  let Lc : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eHc.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv
  let Lf : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ ef.inv
  have hLc : ∀ y₀, ℓ y₀ = y₀ ≫ Lc := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eHc.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv
    rw [← Category.assoc eHc.hom, ← Category.assoc y₀, hadmc y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLf : ∀ y₀, ℓ y₀ = y₀ ≫ Lf := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ ef.inv
    rw [← Category.assoc eHf.hom, ← Category.assoc y₀, hadmf y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLL : Lc = Lf := IsSplitTorus.hom_ext_of_cocharacters_over_field
    dH.toSplitPinning.isSplitTorus (fun y₀ => (hLc y₀).symm.trans (hLf y₀))
  -- the conjugating isomorphisms `T_K ≅ S_K` and `T_{H,K} ≅ T'_{H,K}`
  let e' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S := ec.symm ≪≫ ef
  let eH' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH := eHc.symm ≪≫ eHf
  have hec' := IsConjugatingIso.groupHom_comp_baseChange_eq hec
  have hef' := IsConjugatingIso.groupHom_comp_baseChange_eq hef
  have heHc' := IsConjugatingIso.groupHom_comp_baseChange_eq heHc
  have heHf' := IsConjugatingIso.groupHom_comp_baseChange_eq heHf
  have he' : CommGroupScheme.groupHom e'.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map iS =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm gf * ((basePoints F K G).symm gc)⁻¹)).hom := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq ec
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
      dG.toSplitPinning.inclusion _ hec'
    rw [innerIso_mul_hom]
    change CommGroupScheme.groupHom ec.inv ≫ CommGroupScheme.groupHom ef.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iS = _
    rw [hef', ← Category.assoc, h1, Category.assoc]
  have heH' : CommGroupScheme.groupHom eH'.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso
          ((basePoints F K H).symm gHf * ((basePoints F K H).symm gHc)⁻¹)).hom := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eHc
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
      dH.toSplitPinning.inclusion _ heHc'
    rw [innerIso_mul_hom]
    change CommGroupScheme.groupHom eHc.inv ≫ CommGroupScheme.groupHom eHf.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH = _
    rw [heHf', ← Category.assoc, h1, Category.assoc]
  have he : CommGroupScheme.groupHom (Iso.refl
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso 1).hom := by
    rw [innerIso_one_hom, Category.comp_id]
    exact Category.id_comp _
  have heH : CommGroupScheme.groupHom (Iso.refl
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso 1).hom := by
    rw [innerIso_one_hom, Category.comp_id]
    exact Category.id_comp _
  have hfc : (Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)).hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
        (Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)).hom := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hff : eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ e'.hom := by
    have h2 : eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
        Lf ≫ ef.hom := by
      simp only [Lf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (eHc.inv ≫ eHf.hom) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv ≫ ef.hom
    rw [Category.assoc, h2, ← hLL]
    simp only [Lc, Category.assoc, Iso.inv_hom_id_assoc]
  -- `φ` and `ψ` over `K`
  have hφK := (baseChange_innerIso_eq_of_points (K := K) c.isMaximal.1 c.inclusion iS
    φ.hom (1 * y⁻¹) hφ).symm
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map iH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← hψ, Functor.map_comp]
    rfl
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) := by
    apply (basePoints F K c.torus.toGrp).injective
    change basePoints F K c.torus.toGrp
      ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom c.embedding)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
    rfl
  -- `φ(γ_T) = δ_S` on `K`-points
  have hφγ : affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom)
      (CommAlgCat.of F K) (GaloisPoint.extend F K _ c.image) = GaloisPoint.extend F K _ δS := by
    apply (cancel_mono iS.hom.hom).mp
    have h1 := hφ' (GaloisPoint.extend F K _ c.image)
    change affinePointsTarget S.toGrp iS (CommAlgCat.of F K) _ =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) _
    rw [h1, ← hy, affinePointsTarget_galoisExtend]
    group
  -- `f(ψ(δ_H)) = δ_S` on `K`-points
  have hψγ : affinePointsTarget c.torusH.toGrp
      (CommGroupScheme.groupHom (ψ.hom ≫ f)) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.point) = GaloisPoint.extend F K _ δS := by
    rw [affinePointsTarget_galoisExtend]
    congr 1
    change affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F)
      (affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        c.point) = _
    rw [hψpt, hδS]
  have hfix : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ).hom).hom.hom := by
    apply (basePoints F K S.toGrp).injective
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
      basePoints_comp_baseChange_groupHom, basePoints_comp_baseChange_groupHom,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hφγ, hψγ]
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcent : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (hcT _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hweyl := comp_eq_comp_of_weyl
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map iS)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map iH)
    ?hHK ?hiHK ?hTHK ?hTK P ?hP c.rootDatum ?hR
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) ?hcorr
    (Iso.refl _) e' (Iso.refl _) eH' 1
    ((basePoints F K G).symm gf * ((basePoints F K G).symm gc)⁻¹) 1
    ((basePoints F K H).symm gHf * ((basePoints F K H).symm gHc)⁻¹)
    ?he ?he' ?heH ?heH'
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) ?hfc ?hff
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
    ((basePoints F K G).symm (1 * y⁻¹)) ?hφK
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) ?hψK
    ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image)) ?hcent
    ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point)) ?hδ ?hfix
  case hHK => exact hHK
  case hiHK => exact hiHK
  case hTHK => exact hTHK
  case hTK => exact hTK
  case hP => exact hP
  case hR => exact hc.rootDatum
  case hcorr => exact hcorr
  case he => exact he
  case he' => exact he'
  case heH => exact heH
  case heH' => exact heH'
  case hfc => exact hfc
  case hff => exact hff
  case hφK => exact hφK
  case hψK => exact hψK
  case hcent => exact hcent
  case hδ => exact hδ
  case hfix => exact hfix
  -- descend the equality along the faithful base change
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply Additive.toMul.injective
  apply (GroupScheme.baseChange (algebraBaseMap F K)).map_injective
  change CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (c.embedding ≫ φ.hom)) =
    CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (ψ.hom ≫ f))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ hweyl

/-- Under the hypotheses of `exists_torusIso_comp_eq_of_isAdmissibleEmbedding`, there are an
isomorphism `φ : T ≅ S` equal to `Int(y⁻¹)` on `K`-points and a conjugating isomorphism `e'_H` of
the pinned torus of `H` onto `T'_{H,K}` such that the character `s_T ∘ (φ⁻¹)_*` of `X_*(S)`
satisfies `j_H(s_T ∘ (φ⁻¹)_* ∘ (f ∘ e'_H)_*) = s`: the embedding `f` carries the same image of
`s` as the embedding of the admissible choices (the image `s_T` of `s` attached to an admissible
embedding, Langlands–Shelstad 1987, §1.3 and §3.2). -/
theorem exists_dualTorus_transport_of_isAdmissibleEmbedding
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {S TH : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsMaximalTorus iS) {iH : TH.toGrp ⟶ H} (hiH : IsMaximalTorus iH) {f : TH ⟶ S}
    (hf : IsAdmissibleEmbedding dG dH ℓ iS iH f)
    {δH : affinePoints TH.toGrp (CommAlgCat.of F F)}
    (hδH : affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = γH)
    {δS : affinePoints S.toGrp (CommAlgCat.of F F)}
    (hδS : affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH = δS)
    (hcS : CentralizerLeImage F K iS (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS))
    {y : affinePoints G (CommAlgCat.of F K)}
    (hy : y * GaloisPoint.extend F K G (affinePointsTarget S.toGrp iS (CommAlgCat.of F F) δS) *
        y⁻¹ =
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
        (GaloisPoint.extend F K c.torus.toGrp c.image)) :
    ∃ (φ : c.torus ≅ S) (ψ : c.torusH ≅ TH) (hH : affinePoints H (CommAlgCat.of F K))
      (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH),
      c.embedding ≫ φ.hom = ψ.hom ≫ f ∧ CommGroupScheme.groupHom ψ.hom ≫ iH = c.inclusionH ∧
      IsConjugatingIso dH iH hH eH ∧
      jH ((c.sT.comp (Preadditive.rightComp _
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv) :
            cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S) →+
              cocharacterLattice
                ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)).toMultiplicative).comp
        (cocharacterTransport dH eH f).toMultiplicative) = D.s ∧
      ∀ t : affinePoints c.torus.toGrp (CommAlgCat.of F K),
        affinePointsTarget S.toGrp iS (CommAlgCat.of F K)
            (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom)
              (CommAlgCat.of F K) t) =
          y⁻¹ * affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) t * y := by
  obtain ⟨φ, ψ, hfφ, hψ, -, hφpts⟩ := exists_torusIso_comp_eq_of_isAdmissibleEmbedding D q a₀ dsc
    dG dH ℓ pair art jH s₀ sH hd hreg hc hiS hiH hf hδH hδS hcS hy
  obtain ⟨hH₀, eH₀, hconj₀, hdual⟩ := hc.dualTorus_eq
  have hs₀ : jH (c.sT.comp (cocharacterTransport dH eH₀ c.embedding).toMultiplicative) = D.s :=
    (hdual c.sT).symm.trans hc.sT
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map iH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← hψ, Functor.map_comp]
    rfl
  refine ⟨φ, ψ, hH₀, eH₀ ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ, hfφ, hψ,
    ?_, ?_, hφpts⟩
  · intro t
    have h := hconj₀ t
    rw [← hψK] at h
    exact h
  · rw [← hs₀]
    congr 1
    refine MonoidHom.ext fun ξ => ?_
    have hemb : (CommGroupScheme.baseChange (algebraBaseMap F K)).map ψ.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv =
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← hfφ, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    change c.sT (Multiplicative.ofAdd ((Multiplicative.toAdd ξ ≫
        (eH₀.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map ψ.hom) ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv)) =
      c.sT (Multiplicative.ofAdd (Multiplicative.toAdd ξ ≫ eH₀.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding))
    rw [← hemb]
    simp only [Category.assoc]

end Choice
end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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

/-- **Pinned roots of `H` from roots of `G`.** For admissible choices `c` and a conjugating
isomorphism `e_H` of the pinned torus of `H` onto `T_{H,K}`, if `k` divides the pairings of the
cocharacter `f_* m` of `T_K` with all roots of `T_K` in `G_K`, then `k` divides the pairings of
`e_H⁻¹ m` with all pinned roots of `H`. -/
theorem dvd_pinnedRoot_of_dvd_roots
    (hdata : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH))
    {k : ℤ}
    (hroots : ∀ χ ∈ roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion),
      k ∣ latticePairing _ χ
        (m ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding))
    (j : dH.rootIndex) :
    k ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j)
      (m ≫ eH.inv) := by
  have hsq := ConjugatingIsoRoots.square dH c.inclusionH hH eH heH
  have hP := IsRootDatumOf.torusTransport eH
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso
      ((basePoints F K H).symm hH)) hsq dH.toSplitPinning.isRootDatum
  obtain ⟨a, -, ha⟩ := exists_coroot_eq_of_isQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀
    sH hdata hc _ hP j
  have h1 : dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j)
      (m ≫ eH.inv) =
      (torusTransportRootDatum eH dH.toSplitPinning.rootDatum).toLinearMap
        ((torusTransportRootDatum eH dH.toSplitPinning.rootDatum).root j) m := by
    rw [torusTransportRootDatum_root]
    have hm : m = cocharacterLattice.congr eH (m ≫ eH.inv) := by
      change m = (m ≫ eH.inv) ≫ eH.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    conv_rhs => rw [hm]
    rw [torusTransportRootDatum_pairing]
  rw [h1, ← ha, hc.rootDatum.1]
  exact hroots _ (hc.rootDatum.2.1 ▸ Set.mem_range_self a)
end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TransferFactor.Arch

open Langlands.GroupScheme
universe u

section Choice

open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    (hdata : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
end Choice

end Langlands.Endoscopy.TransferFactor.Arch

end

section

namespace Langlands.Endoscopy.TransferFactor.Arch

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Endoscopy.Rigid
  GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [IsSepClosure F K]
variable {G : GroupScheme (Spec (CommRingCat.of F))}

section ConjugatingIso
private theorem conj_mul_of_commute {A : Type*} [Group A] {p q y : A} (hc : Commute q y) :
    p * q * y * (p * q)⁻¹ = p * y * p⁻¹ := by
  rw [mul_inv_rev, mul_assoc p q y, hc.eq]
  group

/-- **The isomorphism `φ_sc` of an `s_U` datum is a conjugation in `G_sc(K)`.** If `e`, `e'` are
the conjugations by `h`, `h'` of the torus of a pinning onto `T_K`, `T'_K`, and `φ` is a map of
cocharacters of `T_sc`, `T'_sc` lifting `e' ∘ e⁻¹`, then there is one `x ∈ G_sc(K)` with
`φ(ν)(w) = x ν(w) x⁻¹` for all `ν` and `w ∈ K^×`: write `h' h⁻¹ = π(x) t` with `t ∈ T(K)`. -/
theorem exists_scTorusPoints_cocharacterEval_conj [CharZero F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) (d : GaloisPinningData F K G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i' h' e')
    (φ : (choiceWithTorus a₀ i hi).scLattice K →+ (choiceWithTorus a₀ i' hi').scLattice K)
    (hφ : ∀ ν, (choiceWithTorus a₀ i' hi').corootMap K (φ ν) =
      (choiceWithTorus a₀ i hi).corootMap K ν ≫ e.inv ≫ e'.hom) :
    ∃ x : affinePoints a₀.cover (CommAlgCat.of F K), ∀ ν (w : Kˣ),
      scTorusPoints F K (choiceWithTorus a₀ i' hi') (cocharacterEval (φ ν) w) =
        x * scTorusPoints F K (choiceWithTorus a₀ i hi) (cocharacterEval ν w) * x⁻¹ := by
  obtain ⟨x, t, hxt⟩ := exists_coverPoints_mul_torusPoints (choiceWithTorus a₀ i hi) (h' * h⁻¹)
  refine ⟨x, fun ν => scTorusPoints_cocharacterEval_conj a₀ i hi i' hi' x ν (φ ν) (fun w => ?_)⟩
  have hxt' : h' * h⁻¹ =
      coverPoints F K a₀ x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t := hxt
  have key := affinePointsTarget_cocharacterEval_conj d he he'
    ((choiceWithTorus a₀ i hi).corootMap K ν) w
  rw [← hφ, hxt'] at key
  exact key.trans (conj_mul_of_commute ((Commute.all _ _).map _))

end ConjugatingIso
end Langlands.Endoscopy.TransferFactor.Arch

end

section

namespace Langlands.Endoscopy.TransferFactor.Arch
open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
section Central

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The image in `G(K)` of a central element `z = x ∈ T_sc(K)` of `G_sc(K)` is central: every
`g ∈ G(K)` is `π(h) t` with `t ∈ T(K)`, `π(z) = i(x)` lies in the commutative group `T(K)`, and
`z` commutes with `h`. -/
theorem coverPoints_scTorusPoints_mem_center [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (a₀ : AlgebraicFundamentalGroup.Choice F G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (y : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (hy : scTorusPoints F K (choiceWithTorus a₀ i hi) y ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) :
    coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨h, τ, rfl⟩ := exists_coverPoints_mul_torusPoints (K := K) (choiceWithTorus a₀ i hi) g
  have e₁ := Subgroup.mem_center_iff.mp hy h
  have e₀ := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ i hi) y
  have e₂ : torusPoints F K (choiceWithTorus a₀ i hi) τ *
        coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) =
      coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by
    change _ * coverPoints F K (choiceWithTorus a₀ i hi) _ =
      coverPoints F K (choiceWithTorus a₀ i hi) _ * _
    rw [← e₀, ← map_mul, ← map_mul]
    congr 1
    let : CommGroup (affinePoints T.toGrp (CommAlgCat.of F K)) := Hom.commGroup
    exact mul_comm _ _
  change coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ * _ =
    _ * (coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ)
  calc coverPoints F K a₀ h * torusPoints F K (choiceWithTorus a₀ i hi) τ *
        coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) =
      coverPoints F K a₀ h * (coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ) := by rw [mul_assoc, e₂]
    _ = coverPoints F K a₀ (h * scTorusPoints F K (choiceWithTorus a₀ i hi) y) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by rw [map_mul, mul_assoc]
    _ = coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i hi) y * h) *
        torusPoints F K (choiceWithTorus a₀ i hi) τ := by rw [e₁]
    _ = _ := by rw [map_mul, mul_assoc]

end Central
end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (pts sc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

open Langlands.Endoscopy.Rigid
open Multiplicative

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L G H} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The isomorphism on the simply connected preimages lies above an
isomorphism of admissible tori identifying their endoscopic tori inside `H`. -/
theorem compare_admissible
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (ht : CentralizerLeTorus F K (sc a₀ c) c.image)
    (hs : CentralizerLeTorus F K (sc a₀ b) b.image)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
      GaloisPoint.extend F K G b.imageInG)
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (hf : ∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹) :
    ∃ (e : c.torus ≅ b.torus) (t : c.torusH ≅ b.torusH),
      c.embedding ≫ e.hom = t.hom ≫ b.embedding ∧
      CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH ∧
      (B).map (f.hom ≫ (sc a₀ b).scToTorus) = (B).map ((sc a₀ c).scToTorus ≫ e.hom) := by
  have hs' : CentralizerLeImage F K b.inclusion b.imageInG := by
    intro z hz
    rw [extend_imageInG a₀ b] at hz
    exact hs z hz
  have hy : (coverPoints F K a₀ k)⁻¹ * GaloisPoint.extend F K G b.imageInG *
      ((coverPoints F K a₀ k)⁻¹)⁻¹ = torusPoints F K (sc a₀ c)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [← hk, extend_imageInG a₀ c]
    group
  obtain ⟨_, _, hH, eH, _, heH, _⟩ := hb.admissible
  have hiH := conjugatingIsoMaximalTorus.{u} F K H hd.reductiveH dH b.torusH b.inclusionH hH eH heH
  obtain ⟨e, t, he, ht', -, hepts⟩ := exists_torusIso_comp_eq_of_isAdmissibleEmbedding
    D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd (isStronglyRegularPoint_imageInG a₀ c ht)
    hc b.isMaximal hiH hb.admissible hb.point (δS := b.image) rfl hs'
    (y := (coverPoints F K a₀ k)⁻¹) hy
  refine ⟨e, t, he, ht', baseChange_scToTorus_transport a₀ c.isMaximal b.isMaximal e f k ?_ hf⟩
  simpa only [inv_inv] using hepts

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- A change of the identification with the pinned torus of `H` changes a
cocharacter by a multiple of a coroot combination, with the same divisor
as the one common to all its root pairings. -/
theorem compare_pinned
    {h h' : affinePoints H (CommAlgCat.of F K)}
    {e : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e' : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    (he : IsConjugatingIso dH c.inclusionH h e) (he' : IsConjugatingIso dH b.inclusionH h' e')
    (t : c.torusH ≅ b.torusH) (ht : CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH)
    (n : ℤ) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : ∀ j, n ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ,
      y ≫ e.hom ≫ (B).map t.hom = (y + n • d) ≫ e'.hom := by
  have htK : CommGroupScheme.groupHom ((B).mapIso t).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusionH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← ht, Functor.map_comp]
    rfl
  have hcomp : IsConjugatingIso dH b.inclusionH h (e ≪≫ (B).mapIso t) := by
    intro x
    have h1 := he x
    rw [← htK] at h1
    exact h1
  have hN := isNormalizingPoint_of_isConjugatingIso dH he' hcomp
  obtain ⟨d, hd, hde⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_sub_eq_smul_of_dvd
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isSplitTorus
    dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isRootDatum hN n y hy
  refine ⟨d, hd, ?_⟩
  rw [← hde, add_sub_cancel]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] in
/-- The endoscopic map of cocharacters is surjective by centralizing the
image of the dual torus. -/
theorem surjective_pinned
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH) :
    Function.Surjective ℓ := by
  obtain ⟨jG, x₀, Ĝ, -, -, -, hGs, hcompat⟩ := hd.dualG
  obtain ⟨xH, hconn, Ĥ, -, -, -, hHs⟩ := hd.dualH
  refine (RootDatumChoice.bijective_of_dualTorus ℓ jG jH hGs.1.injective hHs.1.injective
    hcompat.torus (fun s => ?_)).2
  obtain ⟨t, ht⟩ := hGs.1.centralizer_le _ (D.le (hHs.1.torus_mem s)) (fun t => by
    rw [← hcompat.torus, ← map_mul, ← map_mul]
    exact congrArg jH (mul_comm s _))
  exact ⟨t, ht⟩

section Coordinates
/-- On the simply connected preimage, centrality at roots of unity
implies the required divisibility on the pinned endoscopic torus. -/
theorem dvd_of_central
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom) (n : ℕ+)
    (hz : ∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) :
    ∀ j, (n : ℤ) ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units_pnat (K := K) n
  have hcent := coverPoints_scTorusPoints_mem_center a₀ c.inclusion c.isMaximal
    _ (hz ζ hζ.pow_eq_one)
  have hcent' : affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
      (cocharacterEval ((sc a₀ c).corootMap K ν) ζ) ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
    change torusPoints F K (sc a₀ c) (cocharacterEval (latticeMap (sc a₀ c).scToTorus ν) ζ) ∈ _
    rw [← affinePointsTarget_cocharacterEval, torusPoints_scToTorus]
    exact hcent
  intro j
  have hdvd := dvd_pinnedRoot_of_dvd_roots hd hc heH (y ≫ eH.hom) (k := (n : ℤ)) (by
    intro χ hχ
    rw [Category.assoc, hℓ, ← hy]
    apply (hζ.zpow_eq_one_iff_dvd _).mp
    rw [← rationalCharacterEval_cocharacterEval]
    exact rationalCharacterEval_root_eq_one_of_mem_center dG.toSplitPinning.isConnectedReductive
      c.inclusion _ hcent' hχ) j
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hdvd

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- Transport of one cocharacter in pinned coordinates. The discrepancy
is a multiple of an endoscopic coroot combination. -/
theorem transport_coordinate
    {hH hHb : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eHb : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heHb : IsConjugatingIso dH b.inclusionH hHb eHb)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓb : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eHb.hom ≫ (B).map b.embedding = ℓ y ≫ eb.hom)
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (φ : c.torus ≅ b.torus) (t : c.torusH ≅ b.torusH)
    (hφ : c.embedding ≫ φ.hom = t.hom ≫ b.embedding)
    (ht : CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH)
    (hf : (B).map (f.hom ≫ (sc a₀ b).scToTorus) = (B).map ((sc a₀ c).scToTorus ≫ φ.hom))
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom) (n : ℤ)
    (hdvd : ∀ j, n ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ,
      (sc a₀ b).corootMap K (latticeMap f.hom ν) = ℓ (y + n • d) ≫ eb.hom := by
  obtain ⟨d, hd, heq⟩ := compare_pinned heH heHb t ht n y hdvd
  refine ⟨d, hd, ?_⟩
  have hν : ν ≫ (B).map (sc a₀ c).scToTorus = ℓ y ≫ e.hom := hy
  change (ν ≫ (B).map f.hom) ≫ (B).map (sc a₀ b).scToTorus = _
  rw [Category.assoc, ← Functor.map_comp, hf, Functor.map_comp, ← Category.assoc, hν,
    ← hℓ, Category.assoc, Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp,
    ← Category.assoc (eH.hom), ← Category.assoc, heq, Category.assoc, hℓb]

end Coordinates

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- A saturated relation between the two factors identifies the values at
roots of unity as the same central point. Hence after conjugation the two
lifts to the final preimage torus agree modulo `n`. -/
theorem divisible_lift
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (k k' : affinePoints a₀.cover (CommAlgCat.of F K))
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (g : (sc a₀ c').scTorus ≅ (sc a₀ b').scTorus)
    (hf : ∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹)
    (hg : ∀ t, scTorusPoints F K (sc a₀ b') (pts K g.hom t) =
      k' * scTorusPoints F K (sc a₀ c') t * k'⁻¹)
    (φb : (sc a₀ b).scLattice K →+ (sc a₀ b').scLattice K)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ b') (cocharacterEval (φb ν) z) =
      x * scTorusPoints F K (sc a₀ b) (cocharacterEval ν z) * x⁻¹)
    (lam : Ylat F K U) (ν : (sc a₀ c).scLattice K) (ν' : (sc a₀ c').scLattice K) (n : ℕ+)
    (hm : (n : ℤ) • lam = latticeMap r ν' - latticeMap l ν) :
    (∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) ∧
    ∃ δ : (sc a₀ b').scLattice K,
      latticeMap g.hom ν' - φb (latticeMap f.hom ν) = (n : ℤ) • δ := by
  have key : ∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 →
      ∃ z : Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K)),
        scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) = z.val ∧
        scTorusPoints F K (sc a₀ c') (cocharacterEval ν' ζ) = z.val := by
    intro ζ hζ
    have h1 : pts K l (cocharacterEval (-ν) ζ) * pts K r (cocharacterEval ν' ζ) = 1 := by
      unfold pts
      rw [affinePointsTarget_cocharacterEval, affinePointsTarget_cocharacterEval,
        ← cocharacterEval_add, map_neg, add_comm, ← sub_eq_add_neg, ← hm,
        natCast_zsmul, cocharacterEval_eq_one_of_pow _ hζ]
    obtain ⟨z, hz, hz'⟩ := (hq.kernel _ _).1 h1
    change scTorusPoints F K (sc a₀ c) (cocharacterEval (-ν) ζ) = z.val⁻¹ at hz
    rw [cocharacterEval_neg, map_inv, inv_inj] at hz
    exact ⟨z, hz, hz'⟩
  refine ⟨fun ζ hζ => ?_, exists_eq_zsmul_of_cocharacterEval_eq_one
    (sc a₀ b').scPreimage_isTorus n _ (fun ζ hζ => ?_)⟩
  · obtain ⟨z, hz, -⟩ := key ζ hζ
    rw [hz]
    exact z.property
  · obtain ⟨z, hz, hz'⟩ := key ζ hζ
    apply scTorusPoints_injective F K (sc a₀ b')
    rw [sub_eq_add_neg, cocharacterEval_add, cocharacterEval_neg, map_mul, map_inv, hx,
      ← affinePointsTarget_cocharacterEval, ← affinePointsTarget_cocharacterEval, map_one]
    unfold pts at hf hg
    rw [hf, hg, hz, hz', Subgroup.mem_center_iff.mp z.property k, mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp z.property k', mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp z.property x, mul_inv_cancel_right, mul_inv_cancel]

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] in
/-- A saturation condition can be checked on positive multiples. -/
theorem saturation_positive (κ : Multiplicative (Ylat F K U) →* ℂˣ) (a : Ylat F K U)
    (h : ∀ (lam : Ylat F K U) (n : ℕ+), (n : ℤ) • lam = a → κ (ofAdd lam) = 1)
    (lam : Ylat F K U) (n : ℤ) (hn : n ≠ 0) (he : n • lam = a) : κ (ofAdd lam) = 1 := by
  let k : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hk : (k : ℤ) = -n := by change (n.natAbs : ℤ) = -n; omega
    have h1 := h (-lam) k (by rw [hk, neg_smul, smul_neg, neg_neg, he])
    simpa only [ofAdd_neg, map_inv, inv_eq_one] using h1
  · have hk : (k : ℤ) = n := by change (n.natAbs : ℤ) = n; omega
    exact h lam k (hk.symm ▸ he)

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] in
/-- Subtract the right-hand image of the divided discrepancy to obtain
the saturation relation for the second quotient. -/
theorem saturation_image {T T' S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    {l : T ⟶ U} {r : T' ⟶ U} {p : S ⟶ V} {p' : S' ⟶ V}
    {f : T ⟶ S} {g : T' ⟶ S'} {m : U ⟶ V}
    (hl : l ≫ m = f ≫ p) (hr : r ≫ m = g ≫ p')
    (lam : Ylat F K U) (ν : Ylat F K T) (ν' : Ylat F K T') (n : ℤ)
    (hm : n • lam = latticeMap r ν' - latticeMap l ν)
    (δ ξ : Ylat F K S') (hδ : latticeMap g ν' - ξ = n • δ) :
    n • (latticeMap m lam - latticeMap p' δ) = latticeMap p' ξ - latticeMap p (latticeMap f ν) := by
  have hl' : latticeMap m (latticeMap l ν) = latticeMap p (latticeMap f ν) := by
    simp only [latticeMap_apply, Category.assoc, ← Functor.map_comp, hl]
  have hr' : latticeMap m (latticeMap r ν') = latticeMap p' (latticeMap g ν') := by
    simp only [latticeMap_apply, Category.assoc, ← Functor.map_comp, hr]
  rw [smul_sub, ← map_zsmul, ← map_zsmul, hm, ← hδ, map_sub, map_sub, hl', hr']
  abel

/-- The character of an admissible torus is trivial on the image of the
endoscopic coroot span in any compatible pinned coordinates. -/
theorem pinned_trivial
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (d : cocharacterLattice dH.toSplitPinning.torus)
    (hd' : d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ) : c.sT (ofAdd (ℓ d ≫ e.hom)) = 1 := by
  obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
  rw [← hℓ]
  exact apply_corootSpan_eq_one D q hL.1
    (dualTorus_transport_eq_of_isConjugatingIso hd hc heH) d hd'

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- Subtracting the two changes of pinned coordinates and dividing by
`n` computes the correction term in the ordinary torus. -/
theorem divided_coordinate
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
    {eb' : dG.toSplitPinning.torus ≅ (B).obj b'.torus}
    (φb : (sc a₀ b).scLattice K →+ (sc a₀ b').scLattice K)
    (hφb : ∀ ν, (sc a₀ b').corootMap K (φb ν) = (sc a₀ b).corootMap K ν ≫ eb.inv ≫ eb'.hom)
    (ν : (sc a₀ b).scLattice K) (ν' δ : (sc a₀ b').scLattice K) (n : ℤ) (hn : n ≠ 0)
    (hδ : ν' - φb ν = n • δ) (y d d' : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ b).corootMap K ν = ℓ (y + n • d) ≫ eb.hom)
    (hy' : (sc a₀ b').corootMap K ν' = ℓ (y + n • d') ≫ eb'.hom) :
    (sc a₀ b').corootMap K δ = ℓ (d' - d) ≫ eb'.hom := by
  apply ylat_smul_injective (K := K) b'.isMaximal.1 hn
  change n • (sc a₀ b').corootMap K δ = n • (ℓ (d' - d) ≫ eb'.hom)
  rw [← map_zsmul, ← hδ, map_sub, hy', hφb, hy, Category.assoc, Iso.hom_inv_id_assoc,
    ← Preadditive.sub_comp, ← map_sub, add_sub_add_left_eq_sub, ← smul_sub, map_zsmul,
    Preadditive.zsmul_comp]

omit [IsAffineHom G'.X.hom] in
/-- The pullback of `s_V` under the homomorphism induced by conjugation
on both factors is `s_U`. -/
theorem dual_pullback
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    {p : (sc a₀ b).scTorus ⟶ V} {p' : (sc a₀ b').scTorus ⟶ V}
    (hc : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    {γG₁ γG₂ : affinePoints G' (CommAlgCat.of F F)}
    (hb : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u' γH γH' γG₁ γG₂ b b' p p')
    : ∀ (k k' : affinePoints a₀.cover (CommAlgCat.of F K))
      (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
      (g : (sc a₀ c').scTorus ≅ (sc a₀ b').scTorus)
      (m : U ⟶ V) (κU : fixedDual (torusAction F K U)) (κV : fixedDual (torusAction F K V)),
      CentralizerLeTorus F K (sc a₀ c) c.image → CentralizerLeTorus F K (sc a₀ b) b.image →
      CentralizerLeTorus F K (sc a₀ c') c'.image → CentralizerLeTorus F K (sc a₀ b') b'.image →
      coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
        GaloisPoint.extend F K G b.imageInG →
      coverPoints F K a₀ k' * GaloisPoint.extend F K G c'.imageInG * (coverPoints F K a₀ k')⁻¹ =
        GaloisPoint.extend F K G b'.imageInG →
      (∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
        k * scTorusPoints F K (sc a₀ c) t * k⁻¹) →
      (∀ t, scTorusPoints F K (sc a₀ b') (pts K g.hom t) =
        k' * scTorusPoints F K (sc a₀ c') t * k'⁻¹) →
      l ≫ m = f.hom ≫ p → r ≫ m = g.hom ≫ p' →
      IsSUElement a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r c.sT c'.sT κU.val →
      IsSUElement a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
        b.inclusionH b'.inclusionH b.embedding b'.embedding p p' b.sT b'.sT κV.val →
      IsDualPullback F K m κU κV := by
  intro k k' f g m κU κV ht hs ht' hs' hk hk' hf hg hl hr hU hV
  obtain ⟨h, h', e, e', hH, hH', eH, eH', φ, he, he', heH, heH', hℓ, hℓ', hφ, -, hright, hsat⟩ := hU
  obtain ⟨hb₀, hb₀', eb, eb', hHb, hHb', eHb, eHb', φb, heb, heb', heHb, heHb', hℓb, hℓb',
    hφb, -, hrightb, hsatb⟩ := hV
  obtain ⟨a, t, ha, htc, hfc⟩ := compare_admissible hd hc.choice hb.choice ht hs k hk f hf
  obtain ⟨a', t', ha', htc', hgc⟩ := compare_admissible hd hc.choice' hb.choice' ht' hs' k' hk' g hg
  obtain ⟨x, hx⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal he he' φ hφ
  obtain ⟨xb, hxb⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b.inclusion b.isMaximal
    b'.inclusion b'.isMaximal heb heb' φb hφb
  let κ := κV.val.comp (latticeMap (K := K) m).toAddMonoidHom.toMultiplicative
  have hsurr := surjective_pinned hd
  have heq : κU.val = κ := by
    refine eq_of_isInvariantQuotient_of_saturation a₀ c.inclusion c.isMaximal c'.inclusion
      c'.isMaximal l r hc.quotient φ x hx κU.val κ ?_ hsat ?_
    · intro ν'
      rw [hright]
      change _ = κV.val (ofAdd ((ν' ≫ (B).map r) ≫ (B).map m))
      rw [Category.assoc, ← Functor.map_comp, hr, Functor.map_comp, ← Category.assoc, hrightb]
      obtain ⟨y, hy⟩ := hsurr ((sc a₀ c').corootMap K ν' ≫ e'.inv)
      have hy' : (sc a₀ c').corootMap K ν' = ℓ y ≫ e'.hom := by
        rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      obtain ⟨d, hd', hdy⟩ := transport_coordinate heH' heHb' hℓ' hℓb' g a' t' ha' htc' hgc
        ν' y hy' 1 (fun _ => one_dvd _)
      change _ = b'.sT (ofAdd ((sc a₀ b').corootMap K (latticeMap g.hom ν')))
      rw [hdy, hy', one_smul, map_add, Preadditive.add_comp, ofAdd_add, map_mul,
        pinned_trivial hd hb.choice' heHb' hℓb' d hd', mul_one]
      obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
      have hcomp := hL.1.injective ((dualTorus_transport_eq_of_isConjugatingIso hd hc.choice' heH').trans
        (dualTorus_transport_eq_of_isConjugatingIso hd hb.choice' heHb').symm)
      rw [← hℓ', ← hℓb']
      exact DFunLike.congr_fun hcomp (ofAdd y)
    · intro lam ν n hn hrel
      refine saturation_positive κ (latticeMap r (φ ν) - latticeMap l ν)
        (fun z N hz => ?_) lam n hn hrel
      have hN : (N : ℤ) ≠ 0 := by exact_mod_cast N.ne_zero
      obtain ⟨hzν, δ, hδ⟩ := divisible_lift (c := c) (c' := c') (b := b) (b' := b')
        hc.quotient k k' f g hf hg φb xb hxb z ν (φ ν) N hz
      obtain ⟨y, hy⟩ := hsurr ((sc a₀ c).corootMap K ν ≫ e.inv)
      have hy₁ : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom := by
        rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hy₂ : (sc a₀ c').corootMap K (φ ν) = ℓ y ≫ e'.hom := by
        rw [hφ, hy, Category.assoc]
      have hdvd := dvd_of_central hd hc.choice heH hℓ ν y hy₁ N hzν
      obtain ⟨d, hd₁, hdy⟩ := transport_coordinate heH heHb hℓ hℓb f a t ha htc hfc
        ν y hy₁ (N : ℤ) hdvd
      obtain ⟨d', hd₂, hdy'⟩ := transport_coordinate heH' heHb' hℓ' hℓb' g a' t' ha' htc' hgc
        (φ ν) y hy₂ (N : ℤ) hdvd
      have hcδ := divided_coordinate (a₀ := a₀) (b := b) (b' := b') (ℓ := ℓ)
        φb hφb _ _ δ _ hN hδ y d d' hdy hdy'
      have hval : κV.val (ofAdd (latticeMap p' δ)) = 1 := by
        exact (hrightb δ).trans (by
          rw [hcδ]
          exact pinned_trivial hd hb.choice' heHb' hℓb' _ (sub_mem hd₂ hd₁))
      have hz' := saturation_image hl hr z ν (φ ν) _ hz δ _ hδ
      have hsat' := hsatb _ (latticeMap f.hom ν) _ hN hz'
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, hval, inv_one, mul_one] at hsat'
      exact hsat'
  exact fun y => DFunLike.congr_fun heq (ofAdd y)

/-- Independence of the inner-form relative value in characteristic zero. -/
theorem independence (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    {r r' : ℂ}
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH γG γH' γG' r)
    (hr' : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u'
      γH γG γH' γG' r') : r = r' := by
  obtain ⟨c, c', U, l, r₀, hc, rfl⟩ := hr
  obtain ⟨b, b', V, p, p', hb, rfl⟩ := hr'
  exact independence_of_pullback v hd hreg hreg' hc hb (dual_pullback hd hc hb)

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

end

section

set_option linter.unusedSectionVars false

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad, Theorem 3.7.A for the relative factor of an inner form. -/
theorem innerFormRelativeFactorIndependence :
    InnerFormRelativeFactorIndependenceStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v ψ u u' hd _ γH γH' γG γG' r r' hreg hreg' hr hr'
  exact Inner.independence v hd hreg hreg' hr hr'

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

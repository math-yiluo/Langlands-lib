import Langlands.Endoscopy.TransferFactor.TorusTransportFields
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Transport of an admissible embedding to the tori of admissible choices -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Inner

variable {S : Scheme.{u}}

/-- Conjugation by the unit point is the identity. -/
theorem innerIso_one_hom (G : GroupScheme S) : (G.innerIso 1).hom = 𝟙 _ := by
  have h := innerIso_mul_hom (G := G) 1 1
  rw [mul_one] at h
  calc (G.innerIso 1).hom = (G.innerIso 1).inv ≫ (G.innerIso 1).hom ≫ (G.innerIso 1).hom := by
        rw [Iso.inv_hom_id_assoc]
    _ = (G.innerIso 1).inv ≫ (G.innerIso 1).hom := by rw [← h]
    _ = 𝟙 _ := Iso.inv_hom_id _

end Inner

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

/-- The base change of an affine group scheme is affine. -/
local instance admissibleTransportBaseChangeIsAffineHom
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- For admissible choices `c` and any root datum `P` of the maximal torus `T_H` of `H` over `K`,
the embedding `f : T_H → T` carries every coroot `β^∨` of `P` to a coroot `α^∨` of the root
datum of `(G, T)` of `c`, and the root `α` pulls back along `f` to `β`. -/
theorem exists_coroot_eq_of_isQuasiSplitChoice {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
    (injective_iff_map_eq_zero φ).mpr (eq_zero_of_embedding_comp_eq_zero hc)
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
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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

end Langlands.Endoscopy.TransferFactor

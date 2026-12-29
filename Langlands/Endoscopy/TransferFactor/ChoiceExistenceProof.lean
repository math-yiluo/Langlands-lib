import Langlands.Endoscopy.TransferFactor.ChoiceCharacters
import Langlands.Endoscopy.TransferFactor.ChoiceValues
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicRootCorrespondence

/-! # Existence of the Langlands–Shelstad choices at the prescribed initial image -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

open Parameter Cover LocalDuality Auxiliary LieTrace.OrdinaryContext

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  (dH : GaloisPinningData F K H) {TH T : CommGroupScheme (Spec (CommRingCat.of F))}
  {iH : TH.toGrp ⟶ H} {hH : affinePoints H (CommAlgCat.of F K)}
  {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BTC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Regard the endoscopic torus as `T` via the given rational isomorphism. -/
private theorem conjugating (heH : IsConjugatingIso dH iH hH eH) (f : TH ⟶ T) [IsIso f] :
    IsConjugatingIso dH (CommGroupScheme.groupHom (inv f) ≫ iH) hH
      (eH ≪≫ (BTC).mapIso (asIso f)) := by
  have he : CommGroupScheme.groupHom (eH ≪≫ (BTC).mapIso (asIso f)).hom ≫
      (BC).map (CommGroupScheme.groupHom (inv f) ≫ iH) =
      CommGroupScheme.groupHom eH.hom ≫ (BC).map iH := by
    rw [Functor.map_comp, ← Category.assoc]
    change CommGroupScheme.groupHom ((eH.hom ≫ (BTC).map f) ≫ (BTC).map (inv f)) ≫ _ = _
    rw [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, (BTC).map_id, Category.comp_id]
  intro u
  rw [he]
  exact heH u

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (dG : GaloisPinningData F K G) {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
  {E : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

/-- Equality of roots after transport follows by testing against all cocharacters of the
pinned endoscopic torus. -/
private theorem matching
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (hadm : ∀ y : cocharacterLattice dH.toSplitPinning.torus, y ≫ E.hom = ℓ y ≫ e.hom)
    (i : dG.rootIndex) (k : dH.rootIndex)
    (hp : ∀ y, dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root i) (ℓ y) =
      dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root k) y) :
    transportedRoot dH E k = transportedRoot dG e i := by
  apply (cancel_epi E.hom).mp
  apply (LinearMap.IsPerfPair.bijective_left dH.toSplitPinning.rootDatum.toLinearMap).injective
  apply LinearMap.ext
  intro y
  refine Eq.trans ?_ (Splitting.pairing_comp dH y E.hom (transportedRoot dG e i)).symm
  rw [hadm, ← Splitting.pairing_comp dG]
  simp only [transportedRoot, Iso.hom_inv_id_assoc]
  exact (hp y).symm

end Transport

/-- Langlands–Shelstad §§2–3. All the data are chosen on the given torus at the initial
image of the given point, using only the torus correspondence. -/
theorem quasiSplitChoiceExists : QuasiSplitChoiceExistsStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hd hrange T i hi TH iH f δH hart hiH hf hadmissible _hreg
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  let : IsIso f := hf
  obtain ⟨g,e,gH,eH,he,heH,hadm⟩ := hadmissible
  let i' : T.toGrp ⟶ H := CommGroupScheme.groupHom (inv f) ≫ iH
  let fK := (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso (asIso f)
  let E := eH ≪≫ fK
  have hi' : IsMaximalTorus i' := hiH.iso_comp (ConjugatingIsoRoots.groupIso (asIso f).symm)
  have he' : IsConjugatingIso dH i' gH E := conjugating dH heH f
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hi.1
  have hGroot := mem_roots_iff_transported hd.reductive hi he
  obtain ⟨π, hπ⟩ := Auxiliary.index dG (e := e) hGroot
  have hmatch (k : dH.rootIndex) : ∃ a : dG.rootIndex,
      transportedRoot dH E k = transportedRoot dG e a ∧
      dH.toSplitPinning.rootDatum.coroot k ≫ E.hom = dG.toSplitPinning.rootDatum.coroot a ≫ e.hom := by
    obtain ⟨a,ha,hp⟩ := endoscopicRootCorrespondence F K W L aL D q G H a₀ dsc dG dH ℓ pair
      art jH s₀ sH hd k
    exact ⟨a, matching dH dG (e := e) (E := E) ℓ hadm a k hp,
      (hadm _).trans (congrArg (· ≫ e.hom) ha)⟩
  have hHroot (α : splitCharacters F K T) : α ∈ rootFinsetFrom K i iH f ↔
      ∃ k, transportedRoot dH E k = α := by
    have hRH := IsRootDatumOf.torusTransport eH _ (ConjugatingIsoRoots.square dH iH gH eH heH)
      dH.toSplitPinning.isRootDatum
    have hb (k : dH.rootIndex) : fK.hom ≫ transportedRoot dH E k = transportedRoot dH eH k := by
      change fK.hom ≫ (fK.inv ≫ eH.inv) ≫ _ = eH.inv ≫ _
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    rw [rootFinsetFrom, Finset.mem_filter]
    change _ ∧ fK.hom ≫ α ∈ rootSet K iH ↔ _
    rw [← show Set.range (torusTransportRootDatum eH dH.toSplitPinning.rootDatum).root =
      rootSet K iH from hRH.2.1]
    constructor
    · rintro ⟨_, k, hk⟩
      exact ⟨k, (cancel_epi fK.hom).mp ((hb k).trans hk)⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨a,ha,-⟩ := hmatch k
      exact ⟨(hGroot _).mpr ⟨a, ha.symm⟩, k, (hb k).symm⟩
  obtain ⟨πH, hπH⟩ := Auxiliary.index dH (e := E) hHroot
  obtain ⟨jG,x₀,Ĝ,_,hjG,hxG,hgs,hcomp⟩ := hd.dualG
  obtain ⟨xH,hconn,Ĥ,_,hjH,hxH,hhs⟩ := hd.dualH
  have hlG := simpleLifts_of_pinnedDualGroup PinnedDualGroup.simpleTitsExists
    PinnedDualGroup.simpleTitsUnique PinnedDualGroup.braid Ĝ hjG.symm
    (x := x₀) (fun k _ => congrFun hxG.symm k)
  have hlH := simpleLifts_of_pinnedDualGroup (L := ⟨L.n,D.group,hconn⟩)
    PinnedDualGroup.simpleTitsExists PinnedDualGroup.simpleTitsUnique PinnedDualGroup.braid Ĥ
    hjH.symm (x := xH) (fun k _ => congrFun hxH.symm k)
  obtain ⟨P,b,x,hP,hR,hr,hS,hc⟩ := side dG hd.reductive hi he π hd.continuous hgs hlG
  obtain ⟨Q,bH,z,hQ,hRH,hrH,hSH,hcH⟩ := side dH hd.reductiveH hi' he' πH hd.continuous hhs hlH
  have hsub : IsRootSubpairing P Q := by
    refine ⟨hQ.1.trans hP.1.symm, fun k => ?_⟩
    obtain ⟨l,rfl⟩ := πH.surjective k
    obtain ⟨a,ha,hc'⟩ := hmatch l
    exact ⟨π a, (hrH l).1.trans (ha.trans (hr a).1.symm),
      (hrH l).2.trans (hc'.trans (hr a).2.symm)⟩
  have hroots : Set.range Q.root = ↑(rootFinsetFrom K i iH f) := by
    ext α
    rw [Finset.mem_coe, hHroot]
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨k,rfl⟩ := πH.surjective j
      exact ⟨k, (hrH k).1.symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨πH k, (hrH k).1⟩
  let j := dualEmbeddingTransport (cocharacterLattice.congr E) jH
  have hj : dualEmbeddingTransport (cocharacterLattice.congr e) jG = j := by
    apply MonoidHom.ext
    intro t
    refine (hcomp.torus ((dualCongr (cocharacterLattice.congr e)).symm t)).symm.trans ?_
    apply congrArg jH
    refine MonoidHom.ext fun y => congrArg t (congrArg Multiplicative.ofAdd (hadm y.toAdd).symm)
  rw [hj] at hS hc
  obtain ⟨s,hs⟩ := hrange
  let sT := dualCongr (cocharacterLattice.congr E) s
  have ht : j sT = D.s :=
    (dualEmbeddingTransport_dualCongr (cocharacterLattice.congr E) jH s).trans hs
  obtain ⟨A,χ,ψ,hA,hχ,hartχ,hψ⟩ := characters hart
  rw [← RootChiParameter.pairingRootFinset_eq hd.reductive hT hP] at hψ
  obtain ⟨cG,hcG,hmG⟩ := hc ψ hψ
  obtain ⟨cH,hcH,hmH⟩ := hcH ψ (restrict_psi hsub hψ)
  let point := affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH
  have hIII := third_value D (hd.correspondence.pairing T hi.1) (Abelianization.of point) hR hRH hsub
    hS hSH hcG hmG hcH hmH
  obtain ⟨hI,hIII'⟩ := values (choiceWithTorus a₀ i hi) dsc D hd.reductive hd.rational.2.2
    hd.denseRange hP ht hS hcH hmH hA point
  exact ⟨A, χ, ψ, sT, P, b, Q, bH, j, x, z, ⟨hd.rational.1, hd.rational.2.1⟩,
    ⟨g,e,gH,eH,he,heH,hadm⟩, rfl, hA, hχ, hartχ, hP, hsub, hroots,
    ⟨gH,eH,heH,fun _ => rfl⟩, ht, hI, hIII', hIII⟩

end Langlands.Endoscopy.TransferFactor.Weil

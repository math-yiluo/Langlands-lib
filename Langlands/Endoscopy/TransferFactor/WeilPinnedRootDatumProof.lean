import Langlands.Endoscopy.TransferFactor.WeilPinnedReduction
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicRootCorrespondence
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting

/-! # Proof of the identification of the root data of admissible choices with the pinned ones

The proof of `Weil.DeltaIIITwoChoiceRootDatumStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilPinnedReduction`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace RootDatumChoice

/-- A linear equivalence `f` of weight lattices and a bijection `σ` of indices with
`f(α_i) = β_{σ i}` and `⟨f m, β_{σ i}^∨⟩ = ⟨m, α_i^∨⟩` give an equivalence of root pairings with
weight map `f`; its coweight map is the transpose of `f`. -/
theorem exists_equiv_of_weightEquiv {I I' M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] (P : RootPairing I ℤ M N) (Q : RootPairing I' ℤ M' N')
    (f : M ≃ₗ[ℤ] M') (σ : I ≃ I') (hroot : ∀ i, f (P.root i) = Q.root (σ i))
    (hcoroot : ∀ i m, Q.toLinearMap (f m) (Q.coroot (σ i)) = P.toLinearMap m (P.coroot i)) :
    ∃ e : P.Equiv Q, ∀ m, e.weightMap m = f m := by
  refine ⟨{
    weightMap := f
    coweightMap := Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)
    indexEquiv := σ
    weight_coweight_transpose := by ext; simp
    root_weightMap := by
      ext i
      exact hroot i
    coroot_coweightMap := by
      ext i'
      obtain ⟨i, rfl⟩ := σ.surjective i'
      rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
      ext m
      simpa using hcoroot i m
    bijective_weightMap := f.bijective
    bijective_coweightMap := LinearEquiv.bijective _ }, fun m => rfl⟩

/-- If `j_G(t) = j_H(t ∘ ℓ)` for injective homomorphisms `j_G`, `j_H` of the character groups
`Hom(Y, ℂ^×)` and `Hom(Y_H, ℂ^×)` to `GL_n(ℂ)`, and every `j_H(s)` lies in the image of `j_G`,
then `ℓ : Y_H → Y` is bijective. -/
theorem bijective_of_dualTorus {Y YH : Type*} [AddCommGroup Y] [AddCommGroup YH] {n : ℕ}
    (ℓ : YH →+ Y) (jG : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (jH : (Multiplicative YH →* ℂˣ) →* ComplexGL n) (hG : Function.Injective jG)
    (hH : Function.Injective jH) (ht : ∀ t, jH (t.comp ℓ.toMultiplicative) = jG t)
    (hr : ∀ s, ∃ t, jG t = jH s) : Function.Bijective ℓ := by
  constructor
  · intro y y' hy
    apply Cover.eq_of_forall_dualPoint_eq
    intro s
    obtain ⟨t, hst⟩ := hr s
    rw [← ht] at hst
    rw [← hH hst]
    change t (Multiplicative.ofAdd (ℓ y)) = t (Multiplicative.ofAdd (ℓ y'))
    rw [hy]
  · intro y
    have h0 : (QuotientAddGroup.mk' ℓ.range y : Y ⧸ ℓ.range) = QuotientAddGroup.mk' ℓ.range 0 := by
      apply Cover.eq_of_forall_dualPoint_eq
      intro u
      let t : Multiplicative Y →* ℂˣ := u.comp (QuotientAddGroup.mk' ℓ.range).toMultiplicative
      have hcomp : t.comp ℓ.toMultiplicative = 1 := by
        refine MonoidHom.ext fun z => ?_
        change u (Multiplicative.ofAdd (QuotientAddGroup.mk' ℓ.range (ℓ (Multiplicative.toAdd z)))) = 1
        have h0 : QuotientAddGroup.mk' ℓ.range (ℓ (Multiplicative.toAdd z)) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨_, rfl⟩)
        rw [h0, ofAdd_zero, map_one]
      have ht1 : t = 1 := by
        apply hG
        rw [← ht, hcomp, map_one, map_one]
      have := DFunLike.congr_fun ht1 (Multiplicative.ofAdd y)
      have h0 := DFunLike.congr_fun ht1 (Multiplicative.ofAdd 0)
      exact this.trans h0.symm
    rw [map_zero] at h0
    obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff y).1 h0
    exact ⟨x, hx⟩

end RootDatumChoice

open RootDatumChoice

/-- Langlands–Shelstad §1.3, data of `Weil.IsQuasiSplitTransferData`: the admissible embedding
of the choices identifies the root data of the pinnings with those of the choices. -/
theorem deltaIIITwoChoiceRootDatum : DeltaIIITwoChoiceRootDatumStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hData
    γH γG c hreg hc
  obtain ⟨pH, eH, hconjH, hτ⟩ := hc.dualTorus_eq
  obtain ⟨pG, e, pH', eH', hconjG, hconjH', hadm⟩ := hc.admissible
  have hsqG := ConjugatingIsoRoots.square dG c.inclusion pG e hconjG
  have hsqH := ConjugatingIsoRoots.square dH c.inclusionH pH eH hconjH
  have hsqH' := ConjugatingIsoRoots.square dH c.inclusionH pH' eH' hconjH'
  set bf := (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding with hbf
  -- the automorphism `e_H'⁻¹ ∘ e_H` of the pinned torus of `H` is in its Weyl group
  have hσ : IsNormalizingPoint dH.toSplitPinning.inclusion
      (((basePoints F K H).symm pH')⁻¹ * (basePoints F K H).symm pH) (eH ≪≫ eH'.symm) := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eH' _ dH.toSplitPinning.inclusion _ hsqH'.symm
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc, hsqH]
    change _ = CommGroupScheme.groupHom eH.hom ≫ CommGroupScheme.groupHom eH'.inv ≫
      dH.toSplitPinning.inclusion
    rw [h1, Category.assoc]
  -- the homomorphism `T̄_H → T̄` of pinned tori inducing `ℓ`
  let Lm : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus := eH'.hom ≫ bf ≫ e.inv
  have hL : ∀ y, y ≫ Lm = ℓ y := by
    intro y
    calc y ≫ Lm = (y ≫ eH'.hom ≫ bf) ≫ e.inv := by simp only [Lm, Category.assoc]
      _ = ℓ y := by rw [hadm y, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcorr : ∀ j, ∃ a, dH.toSplitPinning.rootDatum.coroot j ≫ Lm =
      dG.toSplitPinning.rootDatum.coroot a ∧ ∀ y,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) (y ≫ Lm) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y := by
    intro j
    obtain ⟨a, ha, hpa⟩ := endoscopicRootCorrespondence F K W L aL D q G H a₀ dsc dG dH ℓ pair
      art jH s₀ sH hData j
    exact ⟨a, by rw [hL, ha], fun y => by rw [hL, hpa]⟩
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_comp_eq_of_coroots dH.isConnectedReductive
    dH.toSplitPinning.inclusion dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isSplitTorus
    dG.toSplitPinning.isSplitTorus dG.toSplitPinning.inclusion dH.toSplitPinning.rootDatum
    dH.toSplitPinning.isRootDatum dG.toSplitPinning.rootDatum dG.toSplitPinning.isRootDatum Lm
    hcorr hσ
  -- the conjugating isomorphism `E = e ∘ θ` with `f ∘ e_H = E ∘ L`
  let E := θ ≪≫ e
  have hmor : eH.hom ≫ bf = Lm ≫ E.hom := by
    have h2 : eH'.hom ≫ bf = Lm ≫ e.hom := by
      simp only [Lm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc eH.hom ≫ bf = (eH ≪≫ eH'.symm).hom ≫ eH'.hom ≫ bf := by simp
      _ = Lm ≫ θ.hom ≫ e.hom := by rw [h2, ← Category.assoc, hθ, Category.assoc]
  have hτE : ∀ y, cocharacterTransport dH eH c.embedding y = ℓ y ≫ E.hom := by
    intro y
    change y ≫ eH.hom ≫ bf = _
    rw [hmor, ← Category.assoc, hL]
  have hn' : dG.toSplitPinning.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso n).hom =
      CommGroupScheme.groupHom θ.hom ≫ dG.toSplitPinning.inclusion := hn
  have hsqE : dG.toSplitPinning.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm pG * n)).hom =
      CommGroupScheme.groupHom E.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion := by
    rw [innerIso_mul_hom, ← Category.assoc, hn', Category.assoc, hsqG]
    rfl
  have hR := IsRootDatumOf.torusTransport E _ hsqE dG.toSplitPinning.isRootDatum
  have hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp :=
    IsSplitTorus.of_iso (ConjugatingIsoRoots.groupIso e.symm) dG.toSplitPinning.isSplitTorus
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) := by
    have h1 := (dG.toSplitPinning.isMaximalTorus.comp_iso
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm pG))).iso_comp (ConjugatingIsoRoots.groupIso e.symm)
    rw [hsqG] at h1
    change IsMaximalTorus (CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) at h1
    rw [Iso.inv_hom_id] at h1
    exact (Category.id_comp ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)) ▸ h1
  obtain ⟨g, hg1, hg2⟩ := rootDatumUniqueness K _ dG.isConnectedReductive
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus) hsplit _ hmax
    dG.rootIndex _ (torusTransportRootDatum E dG.toSplitPinning.rootDatum) c.rootDatum hR
    hc.rootDatum
  have hgr : ∀ a, c.rootDatum.root (g a) = E.inv ≫ dG.toSplitPinning.rootDatum.root a :=
    fun a => congrFun hg1 a
  have hgc : ∀ a, c.rootDatum.coroot (g a) = dG.toSplitPinning.rootDatum.coroot a ≫ E.hom :=
    fun a => congrFun hg2 a
  have hpairG : ∀ a m, c.rootDatum.toLinearMap (c.rootDatum.root (g a)) (m ≫ E.hom) =
      dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) m := by
    intro a m
    rw [hgr, hc.rootDatum.1, dG.toSplitPinning.isRootDatum.1]
    exact latticePairing_congr E _ m
  -- the `G` side
  obtain ⟨eG, heG⟩ := exists_equiv_of_weightEquiv dG.toSplitPinning.rootDatum.flip
    c.rootDatum.flip (cocharacterLattice.congr E).toIntLinearEquiv g
    (fun a => (hgc a).symm) (fun a m => hpairG a m)
  refine ⟨⟨eG, fun t => ?_⟩, ?_⟩
  · have hw : cocharacterTransport dH eH c.embedding = eG.weightMap.toAddMonoidHom.comp ℓ := by
      refine AddMonoidHom.ext fun y => ?_
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, heG, hτE]
      rfl
    rw [hτ t, hw]
  -- the `H` side: `ℓ` is bijective
  obtain ⟨jG, x₀, Ĝ, -, -, -, hGs, hcompat⟩ := hData.dualG
  obtain ⟨xH, hconn, Ĥ, -, -, -, hHs⟩ := hData.dualH
  have hℓ : Function.Bijective ℓ := by
    refine bijective_of_dualTorus ℓ jG jH hGs.1.injective hHs.1.injective hcompat.torus
      (fun s => ?_)
    obtain ⟨t, ht⟩ := hGs.1.centralizer_le _ (D.le (hHs.1.torus_mem s)) (fun t => by
      rw [← hcompat.torus, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm s _))
    exact ⟨t, ht⟩
  have hτbij : Function.Bijective (cocharacterTransport dH eH c.embedding) := by
    have : ⇑(cocharacterTransport dH eH c.embedding) = (cocharacterLattice.congr E) ∘ ℓ :=
      funext hτE
    rw [this]
    exact (cocharacterLattice.congr E).bijective.comp hℓ
  -- the roots of `H` among those of `G`
  choose a ha hpa using hcorr
  have hLroot : ∀ j, Lm ≫ dG.toSplitPinning.rootDatum.root (a j) =
      dH.toSplitPinning.rootDatum.root j := by
    intro j
    apply (LinearMap.IsPerfPair.bijective_left dH.toSplitPinning.rootDatum.toLinearMap).injective
    ext y
    rw [← hpa j y, dH.toSplitPinning.isRootDatum.1, dG.toSplitPinning.isRootDatum.1]
    exact (latticePairing_comp_hom Lm _ y).symm
  have hRH := IsRootDatumOf.torusTransport eH _ hsqH dH.toSplitPinning.isRootDatum
  have hbfroot : ∀ j, bf ≫ c.rootDatum.root (g (a j)) =
      eH.inv ≫ dH.toSplitPinning.rootDatum.root j := by
    intro j
    have h3 : bf = eH.inv ≫ Lm ≫ E.hom := by rw [← hmor, Iso.inv_hom_id_assoc]
    rw [hgr, h3, ← hLroot j]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hfin := roots_baseChange_finite hData.reductive c.inclusion hsplit
  have hmemH : ∀ j, c.rootDatum.root (g (a j)) ∈
      Set.range c.rootDatumH.root := by
    intro j
    rw [hc.rootsH]
    classical
    simp only [rootFinsetFrom, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨(mem_rootFinset hfin).2 ?_, ?_⟩
    · change _ ∈ roots _
      rw [← hc.rootDatum.2.1]
      exact ⟨_, rfl⟩
    · change bf ≫ c.rootDatum.root (g (a j)) ∈ roots _
      rw [hbfroot, ← hRH.2.1]
      exact ⟨j, rfl⟩
  choose k hk using hmemH
  have hkc : ∀ j, c.rootDatumH.coroot (k j) = c.rootDatum.coroot (g (a j)) := by
    intro j
    obtain ⟨i', hr', hc'⟩ := hc.rootSubpairing.root (k j)
    rw [hc', c.rootDatum.root.injective (hr'.symm.trans (hk j))]
  -- Precomposition `χ ↦ bf ≫ χ` is injective on characters of `T_K`.
  have hbfinj : ∀ χ χ' : splitCharacters F K c.torus, bf ≫ χ = bf ≫ χ' → χ = χ' := by
    intro χ χ' hχ
    apply (LinearMap.IsPerfPair.bijective_left c.rootDatum.toLinearMap).injective
    ext y'
    obtain ⟨y, rfl⟩ := hτbij.2 y'
    rw [hc.rootDatum.1]
    change latticePairing _ χ (y ≫ eH.hom ≫ bf) = latticePairing _ χ' (y ≫ eH.hom ≫ bf)
    rw [latticePairing_comp_hom (eH.hom ≫ bf), latticePairing_comp_hom (eH.hom ≫ bf),
      Category.assoc, Category.assoc, hχ]
  have hkbij : Function.Bijective k := by
    constructor
    · intro j j' hj
      have h1 : c.rootDatum.root (g (a j)) = c.rootDatum.root (g (a j')) := by
        rw [← hk, ← hk, hj]
      have h2 := g.injective (c.rootDatum.root.injective h1)
      apply dH.toSplitPinning.rootDatum.root.injective
      rw [← hLroot, ← hLroot, h2]
    · intro x
      have hx : c.rootDatumH.root x ∈
          (↑(rootFinsetFrom K c.inclusion c.inclusionH c.embedding) :
            Set (splitCharacters F K c.torus)) := by
        rw [← hc.rootsH]
        exact ⟨x, rfl⟩
      classical
      simp only [rootFinsetFrom, Finset.coe_filter, Set.mem_ofPred_eq] at hx
      have hx2 : bf ≫ c.rootDatumH.root x ∈ roots _ := hx.2
      rw [← hRH.2.1] at hx2
      obtain ⟨j, hj⟩ := hx2
      refine ⟨j, c.rootDatumH.root.injective (hbfinj _ _ ?_)⟩
      rw [hk, hbfroot]
      exact hj
  obtain ⟨eH'', heH''⟩ := exists_equiv_of_weightEquiv dH.toSplitPinning.rootDatum.flip
    c.rootDatumH.flip
    (LinearEquiv.ofBijective (cocharacterTransport dH eH c.embedding).toIntLinearMap hτbij)
    (Equiv.ofBijective k hkbij)
    (fun j => by
      change cocharacterTransport dH eH c.embedding (dH.toSplitPinning.rootDatum.coroot j) =
        c.rootDatumH.coroot (k j)
      rw [hkc, hgc, hτE, ← hL, ha])
    (fun j m => by
      change c.rootDatumH.toLinearMap (c.rootDatumH.root (k j))
          (cocharacterTransport dH eH c.embedding m) =
        dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) m
      rw [hc.rootSubpairing.pairing, hk, hτE, ← hL, hpairG, hpa])
  have hw : cocharacterTransport dH eH c.embedding = eH''.weightMap.toAddMonoidHom := by
    refine AddMonoidHom.ext fun y => ?_
    rw [LinearMap.toAddMonoidHom_coe, heH'']
    rfl
  exact ⟨eH'', fun t => by rw [hτ t, hw]⟩

end Langlands.Endoscopy.TransferFactor.Weil

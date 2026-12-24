import Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof
import Langlands.GroupScheme.Torus.CharacterIsomorphism

/-! # Transport of tori: the Weyl argument for the admissible embeddings -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Normalizing

variable {S : Scheme.{u}}

/-- `groupHom` turns composition of homomorphisms of commutative group schemes into
composition. -/
theorem groupHom_comp_groupHom {A B C : CommGroupScheme S} (f : A ⟶ B) (g : B ⟶ C) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g := rfl

/-- If an isomorphism `e : A ≅ B` satisfies `e ≫ j = j₀ ≫ Int(g)`, then
`e⁻¹ ≫ j₀ = j ≫ Int(g⁻¹)`. -/
theorem groupHom_inv_comp_eq_of_comp_eq {G : GroupScheme S} {A B : CommGroupScheme S}
    (e : A ≅ B) (j : B.toGrp ⟶ G) (j₀ : A.toGrp ⟶ G) (g : Over.mk (𝟙 S) ⟶ G.X)
    (h : CommGroupScheme.groupHom e.hom ≫ j = j₀ ≫ (G.innerIso g).hom) :
    CommGroupScheme.groupHom e.inv ≫ j₀ = j ≫ (G.innerIso g⁻¹).hom := by
  rw [innerIso_inv_hom]
  calc CommGroupScheme.groupHom e.inv ≫ j₀ =
        CommGroupScheme.groupHom e.inv ≫ (j₀ ≫ (G.innerIso g).hom) ≫ (G.innerIso g).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom e.hom) ≫ j ≫
          (G.innerIso g).inv := by
          rw [← h, Category.assoc, Category.assoc]
    _ = j ≫ (G.innerIso g).inv := by
          rw [← groupHom_comp_groupHom, Iso.inv_hom_id]
          exact Category.id_comp _

end Normalizing

section Weyl

variable {K : Type u} [Field K]

/-- Let `ῑ_H : T̄_H → H` and `ῑ : T̄ → G` be split maximal tori over a field `K`, with root data
`P` and `R`, and `L : T̄_H → T̄` a homomorphism carrying every coroot `β_j^∨` of `P` to a coroot
`α_a^∨` of `R` with `⟨α_a, L ∘ y⟩ = ⟨β_j, y⟩` for every cocharacter `y` of `T̄_H`. Then every
automorphism `σ` of `T̄_H` induced by a point normalizing `ῑ_H` lifts along `L` to an automorphism
`θ` of `T̄` induced by a point normalizing `ῑ`: `L ∘ σ = θ ∘ L`. -/
theorem exists_normalizingPoint_comp_eq_of_coroots
    {TH T : CommGroupScheme (Spec (CommRingCat.of K))}
    {H G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (hH : IsConnectedReductive H) (iH : TH.toGrp ⟶ H) (hiH : IsMaximalTorus iH)
    (hTH : IsSplitTorus TH.toGrp) (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    {J : Type u} (P : RootDatum J (characterLattice TH) (cocharacterLattice TH))
    (hP : IsRootDatumOf iH P)
    {I : Type*} (R : RootDatum I (characterLattice T) (cocharacterLattice T))
    (hR : IsRootDatumOf i R) (L : TH ⟶ T)
    (hcorr : ∀ j, ∃ a, P.coroot j ≫ L = R.coroot a ∧
      ∀ y : cocharacterLattice TH, R.toLinearMap (R.root a) (y ≫ L) = P.toLinearMap (P.root j) y)
    {nH : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X} {σ : TH ≅ TH}
    (hσ : IsNormalizingPoint iH nH σ) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (θ : T ≅ T),
      IsNormalizingPoint i n θ ∧ σ.hom ≫ L = L ≫ θ.hom := by
  have : IsClosedImmersion iH.hom.hom.left := hiH.2.1
  let φ : characterLattice T →+ characterLattice TH := characterLattice.precompose L
  let ψ : cocharacterLattice TH →+ cocharacterLattice T := Preadditive.rightComp _ L
  have hadj : ∀ x ν, R.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν := by
    intro x ν
    rw [hR.1, hP.1]
    exact latticePairing_comp_hom L x ν
  -- `σ` lies in the Weyl group of `P`
  have hW : ∃ w ∈ P.weylGroup, ∀ χ, RootPairing.Equiv.weightHom P w χ = σ.inv ≫ χ := by
    let n : normalizerPoints iH := ⟨nH, ⟨σ, hσ⟩⟩
    have hn : IsNormalizingPoint iH (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X) σ := hσ
    have hmem : weylAction iH n ∈ weylImage iH := ⟨n, rfl⟩
    rw [(Langlands.GroupScheme.weylGroup K H hH TH hTH iH hiH J P hP).1] at hmem
    obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.mp hmem
    refine ⟨w, hw, fun χ => ?_⟩
    rw [hwe]
    exact weylAction_eq iH hn χ
  -- the reflections of `P` come from normalizing points of `i`
  have hrefl : ∀ j, ∃ n θ, IsNormalizingPoint i n θ ∧
      ∀ χ, L ≫ characterAut θ χ = P.reflection j (L ≫ χ) := by
    intro j
    obtain ⟨a, hca, hra⟩ := hcorr j
    obtain ⟨n, θ, hn, hθ⟩ := hR.2.2 a
    refine ⟨n, θ, hn, fun χ => ?_⟩
    rw [hθ]
    refine map_reflection_of_adjoint R P φ ψ hadj ?_ (by rw [← hca]; rfl) χ
    apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
    ext y
    exact (hra y).symm.trans (hadj _ y)
  obtain ⟨w, hw, hwσ⟩ := hW
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_of_mem_weylGroup (fun χ => L ≫ χ) hrefl hw
  refine ⟨n, θ, hn, ?_⟩
  have h1 : L ≫ θ.inv = σ.inv ≫ L := by
    apply hT.hom_ext_of_characters
    intro χ
    rw [Category.assoc, Category.assoc, ← characterAut_apply]
    exact (hθ χ).trans (hwσ _)
  calc σ.hom ≫ L = σ.hom ≫ (L ≫ θ.inv) ≫ θ.hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = L ≫ θ.hom := by rw [h1, Category.assoc, Iso.hom_inv_id_assoc]

/-- The Weyl argument for two admissible embeddings over a field `K`. Let `ῑ : T̄ → G` and
`ῑ_H : T̄_H → H` be split maximal tori with root data `R` and `P` and `L : T̄_H → T̄` as in
`exists_normalizingPoint_comp_eq_of_coroots`. Let `i : T → G`, `i' : T' → G`, `i_H : T_H → H`,
`i'_H : T'_H → H` be tori with isomorphisms `e : T̄ ≅ T`, `e' : T̄ ≅ T'`, `e_H : T̄_H ≅ T_H`,
`e'_H : T̄_H ≅ T'_H` that are conjugations by points `g, g', g_H, g'_H`, and let `f : T_H → T`,
`f' : T'_H → T'` satisfy `f ∘ e_H = e ∘ L` and `f' ∘ e'_H = e' ∘ L`. Let `φ : T ≅ T'` be the
restriction of `Int(x)` and `ψ : T_H ≅ T'_H` satisfy `i'_H ∘ ψ = i_H`. Let `t ∈ T(K)` have its
centralizer in `G(K)` inside `i(T(K))`, with `t = f(δ)` and `f'(ψ(δ)) = φ(t)`. Then
`φ ∘ f = f' ∘ ψ`. -/
theorem comp_eq_comp_of_weyl
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {Tb T T' THb TH TH' : CommGroupScheme (Spec (CommRingCat.of K))}
    (ib : Tb.toGrp ⟶ G) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (i' : T'.toGrp ⟶ G)
    (iHb : THb.toGrp ⟶ H) (iH : TH.toGrp ⟶ H) (iH' : TH'.toGrp ⟶ H)
    (hH : IsConnectedReductive H) (hiHb : IsMaximalTorus iHb) (hTHb : IsSplitTorus THb.toGrp)
    (hTb : IsSplitTorus Tb.toGrp)
    {J : Type u} (P : RootDatum J (characterLattice THb) (cocharacterLattice THb))
    (hP : IsRootDatumOf iHb P)
    {I : Type*} (R : RootDatum I (characterLattice Tb) (cocharacterLattice Tb))
    (hR : IsRootDatumOf ib R) (L : THb ⟶ Tb)
    (hcorr : ∀ j, ∃ a, P.coroot j ≫ L = R.coroot a ∧
      ∀ y : cocharacterLattice THb, R.toLinearMap (R.root a) (y ≫ L) = P.toLinearMap (P.root j) y)
    (e : Tb ≅ T) (e' : Tb ≅ T') (eH : THb ≅ TH) (eH' : THb ≅ TH')
    (g g' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X)
    (gH gH' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X)
    (he : CommGroupScheme.groupHom e.hom ≫ i = ib ≫ (G.innerIso g).hom)
    (he' : CommGroupScheme.groupHom e'.hom ≫ i' = ib ≫ (G.innerIso g').hom)
    (heH : CommGroupScheme.groupHom eH.hom ≫ iH = iHb ≫ (H.innerIso gH).hom)
    (heH' : CommGroupScheme.groupHom eH'.hom ≫ iH' = iHb ≫ (H.innerIso gH').hom)
    (f : TH ⟶ T) (f' : TH' ⟶ T') (hf : eH.hom ≫ f = L ≫ e.hom) (hf' : eH'.hom ≫ f' = L ≫ e'.hom)
    (φ : T ≅ T') (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X)
    (hφ : CommGroupScheme.groupHom φ.hom ≫ i' = i ≫ (G.innerIso x).hom)
    (ψ : TH ≅ TH') (hψ : CommGroupScheme.groupHom ψ.hom ≫ iH' = iH)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    (hcent : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X,
      y * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * y →
      y ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (δ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ TH.X)
    (hδ : δ ≫ (CommGroupScheme.groupHom f).hom.hom = t)
    (hfix : δ ≫ (CommGroupScheme.groupHom (ψ.hom ≫ f')).hom.hom =
      t ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) :
    f ≫ φ.hom = ψ.hom ≫ f' := by
  -- `σ_H = e'_H⁻¹ ∘ ψ ∘ e_H` is induced by `g'_H⁻¹ g_H`
  let σH : THb ≅ THb := eH ≪≫ ψ ≪≫ eH'.symm
  have hσH : IsNormalizingPoint iHb (gH'⁻¹ * gH) σH := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eH' iH' iHb gH' heH'
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc, ← heH]
    change _ = CommGroupScheme.groupHom eH.hom ≫ CommGroupScheme.groupHom ψ.hom ≫
      CommGroupScheme.groupHom eH'.inv ≫ iHb
    rw [h1, ← hψ, Category.assoc, Category.assoc]
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_comp_eq_of_coroots hH iHb hiHb hTHb hTb ib
    P hP R hR L hcorr hσH
  -- `f ∘ e⁻¹ ∘ θ ∘ e' = ψ ∘ f'`
  have hkey : f ≫ e.inv ≫ θ.hom ≫ e'.hom = ψ.hom ≫ f' := by
    have h2 : f ≫ e.inv = eH.inv ≫ L := by
      rw [Iso.eq_inv_comp, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h3 : eH'.inv ≫ L ≫ e'.hom = f' := by
      rw [← hf', Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h2, Category.assoc, ← Category.assoc L, ← hθ]
    change eH.inv ≫ ((eH.hom ≫ ψ.hom ≫ eH'.inv) ≫ L) ≫ e'.hom = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h3]
  -- `τ = φ⁻¹ ∘ e' ∘ θ ∘ e⁻¹` is induced by `x⁻¹ g' n g⁻¹` and fixes `t`
  let τ : T ≅ T := e.symm ≪≫ θ ≪≫ e' ≪≫ φ.symm
  have hτ : IsNormalizingPoint i (x⁻¹ * g' * n * g⁻¹) τ := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq e i ib g he
    have h2 := groupHom_inv_comp_eq_of_comp_eq φ i' i x hφ
    rw [IsNormalizingPoint, innerIso_mul_hom, innerIso_mul_hom, innerIso_mul_hom]
    change _ = CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom θ.hom ≫
      CommGroupScheme.groupHom e'.hom ≫ CommGroupScheme.groupHom φ.inv ≫ i
    have hn' : ib ≫ (G.innerIso n).hom = CommGroupScheme.groupHom θ.hom ≫ ib := hn
    rw [h2, ← Category.assoc (CommGroupScheme.groupHom e'.hom), he']
    simp only [Category.assoc]
    rw [← Category.assoc (CommGroupScheme.groupHom θ.hom), ← hn']
    simp only [Category.assoc]
    rw [← Category.assoc (CommGroupScheme.groupHom e.inv) ib, h1]
    simp only [Category.assoc]
  have hτfix : t ≫ (CommGroupScheme.groupHom τ.hom).hom.hom = t := by
    have hfτ : f ≫ τ.hom = (ψ.hom ≫ f') ≫ φ.inv := by
      change f ≫ e.inv ≫ θ.hom ≫ e'.hom ≫ φ.inv = _
      rw [← hkey]
      simp only [Category.assoc]
    calc t ≫ (CommGroupScheme.groupHom τ.hom).hom.hom
        = δ ≫ (CommGroupScheme.groupHom (f ≫ τ.hom)).hom.hom := by
          rw [← hδ, comp_groupHom_comp]
      _ = (t ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
          (CommGroupScheme.groupHom φ.inv).hom.hom := by
          rw [hfτ, comp_groupHom_comp, hfix]
      _ = t := by
          rw [← comp_groupHom_comp, Iso.hom_inv_id]
          exact Category.comp_id t
  have hτrefl := eq_refl_of_isNormalizingPoint_of_fixes i t hcent hτ hτfix
  have hφeq : e.inv ≫ θ.hom ≫ e'.hom = φ.hom := by
    have h4 : (e.inv ≫ θ.hom ≫ e'.hom ≫ φ.inv) = 𝟙 T := congrArg Iso.hom hτrefl
    calc e.inv ≫ θ.hom ≫ e'.hom = (e.inv ≫ θ.hom ≫ e'.hom ≫ φ.inv) ≫ φ.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = φ.hom := by rw [h4, Category.id_comp]
  rw [← hφeq, hkey]

end Weyl

end Langlands.Endoscopy.TransferFactor

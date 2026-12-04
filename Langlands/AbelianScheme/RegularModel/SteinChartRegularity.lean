import Langlands.AbelianScheme.RegularModel.AffineSteinCollapse
import Langlands.AbelianScheme.RegularModel.ContractionPointRegularity
import Langlands.AbelianScheme.RegularModel.FirstKindProjectiveCollapse
import Langlands.AbelianScheme.RegularModel.HorizontalCartier
import Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.EffectiveCartier
import WeilConjectures.AlgebraicGeometry.Picard.Degree
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Regularity of the affine Stein chart at a contracted curve -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Order
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

attribute [-instance] AlgebraicGeometry.Scheme.Modules.monoidalCategory
  AlgebraicGeometry.Scheme.Modules.symmetricCategory AlgebraicGeometry.Scheme.Modules.monoidalClosed
  Langlands.Scheme.Modules.tensorMonoidalCategory Langlands.Scheme.Modules.tensorSymmetricCategory

namespace Langlands.AbelianScheme

open Scheme.Modules

section Transport

variable {k : Type u} [Field k] {Y E : Scheme.{u}} [Y.Over (Spec (.of k))]
  [E.Over (Spec (.of k))]

/-- Bijectivity of `k → Γ(𝒪)` is invariant under an isomorphism of `k`-schemes. -/
theorem globalSectionsBijective_of_isIso (e : Y ⟶ E) [IsIso e] [e.IsOver (Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] :
    Scheme.GlobalSectionsBijective k Y := by
  constructor
  have h : Scheme.globalSectionsRingHom k (X := Y) =
      e.appTop.hom.comp (Scheme.globalSectionsRingHom k (X := E)) := by
    rw [Scheme.globalSectionsRingHom, Scheme.globalSectionsRingHom, ← comp_over e,
      Scheme.Hom.comp_appTop, ← CommRingCat.hom_comp, Category.assoc]
  rw [h]
  have : IsIso e.appTop := inferInstanceAs (IsIso (e.app ⊤))
  exact (ConcreteCategory.bijective_of_isIso e.appTop).comp
    Scheme.GlobalSectionsBijective.bijective_globalSectionsRingHom

/-- The arithmetic genus is invariant under an isomorphism of `k`-schemes. -/
theorem arithmeticGenus_eq_of_isIso (e : Y ⟶ E) [IsIso e] [e.IsOver (Spec (.of k))] :
    Y.arithmeticGenus k = E.arithmeticGenus k := by
  have := SheafOfModules.isQuasicoherent_unit (R := E.ringCatSheaf)
  exact (finrankH_congr k (pullbackObjUnitIso e).symm 1).trans (finrankH_pullback_of_isIso e _ 1)

/-- The degree of an invertible module on a proper `k`-scheme is invariant
under pullback along an isomorphism of `k`-schemes. -/
theorem degree_pullback_of_isIso (e : Y ⟶ E) [IsIso e] [e.IsOver (Spec (.of k))]
    [IsProper (E ↘ Spec (.of k))] (L : E.Modules) [L.IsInvertible] :
    ((pullback e).obj L).degree k = L.degree k :=
  Scheme.Modules.degree_pullback_of_isPullback (𝟙 _) e
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, comp_over]⟩) L

end Transport

/-- If a preimmersion contains the image of a morphism from a reduced scheme,
then its base change along that morphism is an isomorphism. -/
theorem isIso_pullback_snd_of_isPreimmersion {X' X E : Scheme.{u}} (G : X' ⟶ X)
    [IsPreimmersion G] (j : E ⟶ X) [IsReduced E] (h : Set.range j ⊆ Set.range G) :
    IsIso (pullback.snd G j) := by
  have hs : Function.Surjective (pullback.snd G j) := fun a ↦ by
    obtain ⟨b, hb⟩ := h ⟨a, rfl⟩
    obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback b a hb
    exact ⟨t, ht⟩
  have : Surjective (pullback.snd G j) := ⟨hs⟩
  have : IsClosedImmersion (pullback.snd G j) := .of_isPreimmersion _ (by
    rw [Set.range_eq_univ.mpr hs]
    exact isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective _

/-- Two points outside the contracted curve with the same image in the affine
Stein chart are equal. -/
theorem CurveCollapse.eq_of_toSpecΓ_eq {S X E : Scheme.{u}} {x : X ⟶ S} {j : E ⟶ X}
    (d : CurveCollapse x j) (U : d.target.Opens) [IsAffine U.toScheme] [IsLocallyNoetherian U.toScheme]
    [IsProper (d.hom ∣_ U)] (s₁ s₂ : (d.hom ⁻¹ᵁ U).toScheme)
    (h₁ : (d.hom ⁻¹ᵁ U).ι s₁ ∉ Set.range j) (h₂ : (d.hom ⁻¹ᵁ U).ι s₂ ∉ Set.range j)
    (h : (d.hom ⁻¹ᵁ U).toScheme.toSpecΓ s₁ = (d.hom ⁻¹ᵁ U).toScheme.toSpecΓ s₂) : s₁ = s₂ := by
  let f := d.hom
  let A := f ⁻¹ᵁ U
  have hqa := toSpecΓ_collapseSteinMap (f ∣_ U)
  have hp (s : A.toScheme) : U.ι ((f ∣_ U) s) = f (A.ι s) :=
    congrArg (fun h : A.toScheme ⟶ d.target ↦ h s) (morphismRestrict_ι f U)
  have hf : f (A.ι s₁) = f (A.ι s₂) := by
    rw [← hp, ← hp, ← hqa, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg _ (congrArg _ h)
  have := d.isIso_compl
  let V : d.target.Opens := ⟨{d.point}ᶜ, d.isClosed.isOpen_compl⟩
  have hmem (s : A.toScheme) (hs : A.ι s ∉ Set.range j) : A.ι s ∈ f ⁻¹ᵁ V := by
    intro hV
    apply hs
    rw [← d.preimage_point]
    exact hV
  let t₁ : (f ⁻¹ᵁ V).toScheme := ⟨A.ι s₁, hmem s₁ h₁⟩
  let t₂ : (f ⁻¹ᵁ V).toScheme := ⟨A.ι s₂, hmem s₂ h₂⟩
  have ht : (f ∣_ V) t₁ = (f ∣_ V) t₂ := by
    apply V.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact hf
  have h' := congrArg Subtype.val ((f ∣_ V).isOpenEmbedding.injective ht)
  exact A.ι.isOpenEmbedding.injective h'


/-- On an integral scheme over a discrete valuation ring whose generic point
lies over the generic point of the base, every point of an irreducible
vertical closed curve other than its generic point has local dimension at
least two. -/
theorem two_le_ringKrullDim_stalk_of_vertical {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X E : Scheme.{u}} [IsIntegral X] [IrreducibleSpace E]
    (x : X ⟶ Spec (.of R)) (hη : x (genericPoint X) ≠ IsLocalRing.closedPoint R)
    (j : E ⟶ X) [IsPreimmersion j] (hvert : ∀ a : E, x (j a) = IsLocalRing.closedPoint R)
    (e : E) (he : e ≠ genericPoint E) : 2 ≤ ringKrullDim (X.presheaf.stalk (j e)) := by
  have hbe : j (genericPoint E) ⤳ j e := (genericPoint_specializes e).map j.continuous
  have hηb : genericPoint X ⤳ j (genericPoint E) := genericPoint_specializes _
  have hne₁ : j e ≠ j (genericPoint E) := fun h ↦ he (j.isEmbedding.injective h)
  have hne₂ : j (genericPoint E) ≠ genericPoint X := fun h ↦ hη (h ▸ hvert _)
  have hlt₁ : j e < j (genericPoint E) := ⟨hbe, fun h ↦ hne₁ (h.antisymm hbe).eq⟩
  have hlt₂ : j (genericPoint E) < genericPoint X := ⟨hηb, fun h ↦ hne₂ (h.antisymm hηb).eq⟩
  rw [ringKrullDim_stalk_eq_coheight]
  have h₁ := coheight_add_one_le hlt₁
  have h₂ := coheight_add_one_le hlt₂
  have h : (2 : ℕ∞) ≤ coheight (j e) := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ coheight (genericPoint X) + 1 + 1 := by gcongr; exact zero_le
      _ ≤ coheight (j (genericPoint E)) + 1 := by gcongr
      _ ≤ coheight (j e) := h₁
  exact (WithBot.coe_le_coe.mpr h : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)

/-- **Regularity at the contracted point.** Let a collapse of an integral
Cartier curve `E` in a regular model over a discrete valuation ring be given,
and let `w` be a point of the affine Stein chart whose fibre has the same
underlying set as `E`. If `E` is a smooth proper genus-zero curve over `k` with
conormal degree one, then the local ring at `w` is regular. The proof localizes
at `w`. Because `Spec 𝒪_{T,w} → T` is injective on points, the pulled-back
Cartier curve has the same points as the closed fibre, so it is the reduced
closed fibre. -/
theorem CurveCollapse.isRegularLocalRing_steinPoint
    {R k : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsRegular X] {x : X ⟶ Spec (.of R)} [IsProper x]
    (hη : x (genericPoint X) ≠ IsLocalRing.closedPoint R)
    (J : X.IdealSheafData) (hJ : J.IsInvertible) [IsIntegral J.subscheme]
    [Nontrivial J.subscheme]
    [J.subscheme.Over (Spec (.of k))] [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k J.subscheme]
    (hdim : topologicalKrullDim J.subscheme ≤ 1) (hg : J.subscheme.arithmeticGenus k = 0)
    (hdeg : ((pullback J.subschemeι).obj J.toModules).degree k = 1)
    (hvert : ∀ a : J.subscheme, x (J.subschemeι a) = IsLocalRing.closedPoint R)
    (d : CurveCollapse x J.subschemeι) (U : d.target.Opens) (hU : IsAffineOpen U)
    (hzU : d.point ∈ U) (w : Spec Γ((d.hom ⁻¹ᵁ U).toScheme, ⊤))
    (hw : (d.hom ⁻¹ᵁ U).toScheme.toSpecΓ ⁻¹' {w} =
      (d.hom ⁻¹ᵁ U).ι ⁻¹' Set.range J.subschemeι) :
    IsRegularLocalRing ((Spec Γ((d.hom ⁻¹ᵁ U).toScheme, ⊤)).presheaf.stalk w) := by
  classical
  have : IsAffine U.toScheme := hU
  let f := d.hom
  let j := J.subschemeι
  let A := f ⁻¹ᵁ U
  let p := f ∣_ U
  let q := A.toScheme.toSpecΓ
  let T := Spec Γ(A.toScheme, ⊤)
  have := d.isProper
  have : IsProper (f ≫ d.structureMap) := d.over_base.symm ▸ (inferInstance : IsProper x)
  have : IsProper f := IsProper.of_comp f d.structureMap
  have : IsLocallyNoetherian d.target := LocallyOfFiniteType.isLocallyNoetherian d.structureMap
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  obtain ⟨ha, hqP, hqs⟩ := collapseSteinMap_properties p
  have := ha
  have := hqP
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (collapseSteinMap p)
  -- the curve lies in the preimage of `U`
  have hEA (a : J.subscheme) : j a ∈ (A : Set X) := by
    have he : j a ∈ f ⁻¹' {d.point} := d.preimage_point ▸ Set.mem_range_self a
    change f (j a) ∈ U
    rw [show f (j a) = d.point from he]
    exact hzU
  -- base change to the local ring at `w`
  let O := T.presheaf.stalk w
  let g : Spec O ⟶ T := T.fromSpecStalk w
  let X' := Limits.pullback q g
  let gX : X' ⟶ A.toScheme := Limits.pullback.fst q g
  let q' : X' ⟶ Spec O := Limits.pullback.snd q g
  have hsb : q.steinFactorizationBase = 𝟙 T := by
    rw [Scheme.Hom.steinFactorizationBase, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Spec.map_id]
  have hsq : IsPullback g (𝟙 _) q.steinFactorizationBase g := by
    rw [hsb]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  have hcl := (stein_universally_closed_factor q).2.2.2.2.2.2.2 (Spec O) (Spec O) X' g
    inferInstance g (𝟙 _) gX q' hsq (IsPullback.of_hasPullback q g)
  have : IsIso q'.appTop := by
    let φ : Scheme.sheaf (Spec O) ⟶
        (TopCat.Sheaf.pushforward CommRingCat.{u} q'.base).obj (Scheme.sheaf X') := ⟨q'.c⟩
    let φ' := (TopCat.Sheaf.pushforward CommRingCat.{u} ((𝟙 (Spec O) : Scheme.Hom (Spec O) (Spec O))).base).map φ
    have : IsIso φ' := hcl
    exact NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget CommRingCat.{u} (Spec O)).map φ')
      (Opposite.op ⊤)
  -- the pulled-back Cartier curve
  let G : X' ⟶ X := gX ≫ A.ι
  let J' := J.comap G
  have hJ' : J'.IsInvertible := hJ.comap_of_flat G
  have hgw : g (IsLocalRing.closedPoint O) = w := Scheme.fromSpecStalk_closedPoint
  have hrange : Set.range j ⊆ Set.range G := by
    rintro _ ⟨a, rfl⟩
    let s : A.toScheme := ⟨j a, hEA a⟩
    have hqs : q s = w := by
      have : s ∈ q ⁻¹' {w} := by
        rw [hw]
        exact ⟨a, rfl⟩
      exact this
    obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := g) s
      (IsLocalRing.closedPoint O) (by rw [hqs, hgw])
    refine ⟨t, ?_⟩
    simp only [G, Scheme.Hom.comp_apply]
    rw [show gX t = s from ht]
    rfl
  have : IsIso (Limits.pullback.snd G j) := isIso_pullback_snd_of_isPreimmersion G j hrange
  let ψ : J'.subscheme ≅ J.subscheme := J.comapIso G ≪≫ asIso (Limits.pullback.snd G j)
  have hψ : J'.subschemeι ≫ G = ψ.hom ≫ j := by
    rw [Iso.trans_hom, asIso_hom, Category.assoc, ← Limits.pullback.condition,
      Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  let : J'.subscheme.Over (Spec (.of k)) := ⟨ψ.hom ≫ J.subscheme ↘ Spec (.of k)⟩
  have : ψ.hom.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Nonempty J'.subscheme := ⟨ψ.inv (Classical.arbitrary _)⟩
  have : IsIntegral J'.subscheme := isIntegral_of_isOpenImmersion ψ.hom
  have : IsProper (J'.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (ψ.hom ≫ J.subscheme ↘ Spec (.of k)))
  have : SmoothOfRelativeDimension 1 (J'.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (ψ.hom ≫ J.subscheme ↘ Spec (.of k)))
  have : Scheme.GlobalSectionsBijective k J'.subscheme := globalSectionsBijective_of_isIso ψ.hom
  have hdim' : topologicalKrullDim J'.subscheme ≤ 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ ψ.hom.homeomorph.isHomeomorph]
    exact hdim
  have hg' : J'.subscheme.arithmeticGenus k = 0 :=
    (arithmeticGenus_eq_of_isIso ψ.hom).trans hg
  have := hJ.isInvertible_toModules
  have hdeg' : ((pullback J'.subschemeι).obj J'.toModules).degree k = 1 := by
    obtain ⟨e₁⟩ := hJ.nonempty_pullback_toModules_iso G hJ'
    let e₂ : (pullback J'.subschemeι).obj J'.toModules ≅
        (pullback ψ.hom).obj ((pullback j).obj J.toModules) :=
      (pullback J'.subschemeι).mapIso e₁.symm ≪≫ (pullbackComp J'.subschemeι G).app _ ≪≫
        (pullbackCongr hψ).app _ ≪≫ ((pullbackComp ψ.hom j).app _).symm
    rw [degree_congr k e₂, degree_pullback_of_isIso ψ.hom, hdeg]
  -- the fibre over the closed point has the same points as the curve,
  -- by injectivity of `g` on points
  have hginj (t : Spec O) (ht : g t = w) : t = IsLocalRing.closedPoint O :=
    g.isEmbedding.injective (ht.trans hgw.symm)
  have hcomm (t : X') : q (gX t) = g (q' t) := by
    rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
  have hf : q' ⁻¹' {IsLocalRing.closedPoint O} = Set.range J'.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    ext t
    change q' t = IsLocalRing.closedPoint O ↔ G t ∈ (J.support : Set X)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    have hiff : gX t ∈ q ⁻¹' {w} ↔ G t ∈ Set.range j := by
      rw [hw]
      rfl
    rw [← hiff]
    constructor
    · intro ht
      change q (gX t) = w
      rw [hcomm, ht, hgw]
    · intro ht
      exact hginj _ ((hcomm t).symm.trans ht)
  -- the local dimension at `w`
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let r₀ : Γ(X, ⊤) := x.appTop (Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry.unif π)
  have hrw (a : X) : a ∈ X.basicOpen r₀ ↔ x a ≠ IsLocalRing.closedPoint R := by
    change a ∈ X.basicOpen
      (x.appTop (Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry.unif π)) ↔ _
    rw [← Scheme.preimage_basicOpen_top]
    exact Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry.mem_basicOpen_unif_iff hπ _
  have hr₀ : r₀ ≠ 0 := by
    intro h
    have h' := (hrw (genericPoint X)).mpr hη
    simp [h] at h'
  obtain ⟨e₀, he₀⟩ := exists_ne (genericPoint J.subscheme)
  have hdimX := two_le_ringKrullDim_stalk_of_vertical x hη j hvert e₀ he₀
  obtain ⟨z, hze, hzr, hzc, -⟩ := exists_cartier_generization_in_basicOpen (j e₀) hdimX hr₀
  have hzE : z ∉ Set.range j := by
    rintro ⟨a, rfl⟩
    exact (hrw _).mp hzr (hvert a)
  have hηE : genericPoint X ∉ Set.range j := by
    rintro ⟨a, ha⟩
    exact hη (ha ▸ hvert a)
  have hηmax : coheight (genericPoint X) = 0 :=
    coheight_eq_zero.mpr fun b _ ↦ genericPoint_specializes b
  have hzη : z ≠ genericPoint X := fun h ↦ by
    rw [h, hηmax] at hzc
    exact zero_ne_one hzc
  have heA := hEA e₀
  have hzA : z ∈ (A : Set X) := hze.mem_open A.isOpen heA
  have hηA : genericPoint X ∈ (A : Set X) := (genericPoint_specializes z).mem_open A.isOpen hzA
  let ae : A.toScheme := ⟨j e₀, heA⟩
  let az : A.toScheme := ⟨z, hzA⟩
  let aη : A.toScheme := ⟨genericPoint X, hηA⟩
  have hsp₁ : az ⤳ ae := (A.ι.isOpenEmbedding.isInducing.specializes_iff).mp hze
  have hsp₂ : aη ⤳ az :=
    (A.ι.isOpenEmbedding.isInducing.specializes_iff).mp (genericPoint_specializes z)
  have hqe : q ae = w := by
    have : ae ∈ q ⁻¹' {w} := by
      rw [hw]
      exact ⟨e₀, rfl⟩
    exact this
  have hqz : q az ≠ w := fun h ↦ by
    have : az ∈ q ⁻¹' {w} := h
    rw [hw] at this
    exact hzE this
  have hqη : q aη ≠ q az := fun h ↦
    hzη (congrArg Subtype.val (d.eq_of_toSpecΓ_eq U aη az hηE hzE h)).symm
  have hs₁ : q az ⤳ w := hqe ▸ hsp₁.map q.continuous
  have hs₂ : q aη ⤳ q az := hsp₂.map q.continuous
  have hlt₁ : w < q az := ⟨hs₁, fun h ↦ hqz (h.antisymm hs₁).eq.symm⟩
  have hlt₂ : q az < q aη := ⟨hs₂, fun h ↦ hqη (h.antisymm hs₂).eq.symm⟩
  have hco : (2 : ℕ∞) ≤ coheight w := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ coheight (q aη) + 1 + 1 := by gcongr; exact zero_le
      _ ≤ coheight (q az) + 1 := by gcongr; exact coheight_add_one_le hlt₂
      _ ≤ coheight w := coheight_add_one_le hlt₁
  have hlocal : 2 ≤ ringKrullDim ((Spec O).presheaf.stalk (IsLocalRing.closedPoint O)) := by
    rw [ringKrullDim_eq_of_ringEquiv (stalkClosedPointIso O).commRingCatIsoToRingEquiv,
      ringKrullDim_stalk_eq_coheight]
    exact (WithBot.coe_le_coe.mpr hco : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)
  have : IsNoetherianRing O := inferInstanceAs (IsNoetherianRing (T.presheaf.stalk w))
  have : IsLocalRing O := inferInstanceAs (IsLocalRing (T.presheaf.stalk w))
  have h := isRegularLocalRing_of_projectiveLineCartierFibre (R := O) q' J' hJ' hdim' hg' hdeg'
    hf hlocal
  have : IsRegularLocalRing ((Spec O).presheaf.stalk (IsLocalRing.closedPoint O)) := h
  exact IsRegularLocalRing.of_ringEquiv (stalkClosedPointIso O).commRingCatIsoToRingEquiv


/-- **Contraction of a curve of the first kind.** Let `X` be a regular proper
integral scheme over a discrete valuation ring whose generic point lies over
the generic point of the base and which carries a very ample module. An
integral effective Cartier curve in the special fibre which is a smooth proper
genus-zero curve over `k`, with `H⁰(𝒪) = k` and normal degree minus one, admits a
regular proper contraction to a closed point. -/
theorem nonempty_verticalCurveContraction_of_firstKind
    {R k : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsRegular X] (x : X ⟶ Spec (.of R)) [IsProper x]
    (hη : x (genericPoint X) ≠ IsLocalRing.closedPoint R)
    (J : X.IdealSheafData) (hJ : J.IsInvertible) [IsIntegral J.subscheme]
    [Nontrivial J.subscheme]
    [J.subscheme.Over (Spec (.of k))] [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k J.subscheme]
    (hdim : topologicalKrullDim J.subscheme ≤ 1) (hg : J.subscheme.arithmeticGenus k = 0)
    (hN : ((pullback J.subschemeι).obj J.toModulesᵛ).degree k = -1)
    (hvert : ∀ a : J.subscheme, x (J.subschemeι a) = IsLocalRing.closedPoint R)
    (A₀ : X.Modules) (hA₀ : IsVeryAmple x A₀) :
    Nonempty (VerticalCurveContraction x J.subschemeι) := by
  have := hJ.isInvertible_toModules
  have hdeg : ((pullback J.subschemeι).obj J.toModules).degree k = 1 := by
    obtain ⟨e⟩ := nonempty_pullback_dual_iso J.subschemeι J.toModules
    have h := hN
    rw [degree_congr k e, degree_dual] at h
    omega
  have hz : IsClosed ({IsLocalRing.closedPoint R} : Set (Spec (.of R))) :=
    IsLocalRing.isClosed_singleton_closedPoint _
  obtain ⟨d⟩ := nonempty_curveCollapse_of_normal_degree_neg_one x J hJ hdim hg hN _ hz hvert A₀ hA₀
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show d.point ∈ (⊤ : d.target.Opens) from trivial)
  exact d.nonempty_verticalCurveContraction_of_regular_stein U hU hzU
    (fun w hw ↦ d.isRegularLocalRing_steinPoint hη J hJ hdim hg hdeg hvert U hU hzU w hw)

end Langlands.AbelianScheme

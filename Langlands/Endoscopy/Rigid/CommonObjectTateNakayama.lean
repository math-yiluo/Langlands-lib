import Langlands.Endoscopy.TransferFactor.SUElementUniqueness
import Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan

/-! # The Tate–Nakayama value of the comparison cocycle on a common torus

Let `c`, `c'` be admissible choices for two strongly regular points, `U` the quotient of
`T_sc × T'_sc` by the antidiagonal centre and `s_U` an element as in Langlands–Shelstad (3.4).
Let `V` be a torus with homomorphisms `fᵢ : Sᵢ → V` from tori `S₁ ≅ T`, `S₂ ≅ T'`, a
homomorphism `ρ : V_K → S₁_K` retracting `f₁` and restricting on `S₂` to the comparison
`φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`, and a homomorphism `m : U → V` restricting to the maps
`T_sc → T ≅ S₁ → V` and `T'_sc → T' ≅ S₂ → V`. This module computes the Tate–Nakayama value, at
`κ(λ) = s_T(φ₁⁻¹ ρ λ)`, of a cocycle of `V` of the form `m(B) a₁(A₁) a₂(A₂)⁻¹`: it is
`r w₁ w₂⁻¹` for the values `r`, `w₁`, `w₂` of `B`, `A₁`, `A₂`. The corrections from `A₁` and
`A₂` allow arbitrary admissible choices in the comparison of Kaletha 2016, Proposition 5.6.
The comparison of `s_T` and `s_{T'}` through `e' ∘ e⁻¹` comes from the
injectivity of the embedding `jG` of the dual torus of `G`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor
open TwistedConjugacy StableOrbit

universe u

set_option backward.isDefEq.respectTransparency false

section Values

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]

/-- **Tate–Nakayama value of a product of images of cocycles.** If `e = m(B) a₁(A₁) a₂(A₂)⁻¹`
for homomorphisms of tori `m : U → V`, `aᵢ : Tᵢ → V` along which `κ` pulls back to `κ_U`,
`κ₁`, `κ₂`, then the value of `[e]` at `κ` is `r w₁ w₂⁻¹` for the values `r`, `w₁`, `w₂` of
`[B]`, `[A₁]`, `[A₂]` (multiplicativity and naturality of the Tate–Nakayama pairing). -/
theorem hasTorusValue_lcClass_of_eq_mul_mul_inv
    {U T₁ T₂ V : CommGroupScheme (Spec (CommRingCat.of F))}
    (hU : IsTorus U.toGrp) (hT₁ : IsTorus T₁.toGrp) (hT₂ : IsTorus T₂.toGrp)
    (hV : IsTorus V.toGrp) (m : U ⟶ V) (a₁ : T₁ ⟶ V) (a₂ : T₂ ⟶ V)
    {κU : fixedDual (torusAction F K U)} {κ₁ : fixedDual (torusAction F K T₁)}
    {κ₂ : fixedDual (torusAction F K T₂)} {κ : fixedDual (torusAction F K V)}
    (hm : IsDualPullback F K m κU κ) (h₁ : IsDualPullback F K a₁ κ₁ κ)
    (h₂ : IsDualPullback F K a₂ κ₂ κ)
    (B : Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hB : IsLocallyConstant B.val)
    (A₁ : Cocycle (K ≃ₐ[F] K) (affinePoints T₁.toGrp (CommAlgCat.of F K)))
    (hA₁ : IsLocallyConstant A₁.val)
    (A₂ : Cocycle (K ≃ₐ[F] K) (affinePoints T₂.toGrp (CommAlgCat.of F K)))
    (hA₂ : IsLocallyConstant A₂.val)
    (e : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (he : IsLocallyConstant e.val)
    (h : ∀ σ, e.val σ =
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (B.val σ) *
        affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom a₁) (CommAlgCat.of F K)
          (A₁.val σ) *
        (affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom a₂) (CommAlgCat.of F K)
          (A₂.val σ))⁻¹)
    {r w₁ w₂ : ℂˣ} (hr : HasTorusValue F K U κU (lcClass B hB) r)
    (hw₁ : HasTorusValue F K T₁ κ₁ (lcClass A₁ hA₁) w₁)
    (hw₂ : HasTorusValue F K T₂ κ₂ (lcClass A₂ hA₂) w₂) :
    HasTorusValue F K V κ (lcClass e he) (r * w₁ * w₂⁻¹) := by
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff V hV κ
  have e₀ := (hχ _ _).1 (hasTorusValue_torusH1Map hU hV m hm hr)
  have e₁ := (hχ _ _).1 (hasTorusValue_torusH1Map hT₁ hV a₁ h₁ hw₁)
  have e₂ := (hχ _ _).1 (hasTorusValue_torusH1Map hT₂ hV a₂ h₂ hw₂)
  have key : ∀ (z t : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val),
      (∀ σ, z.val σ = t.val σ) → lcClass z hz = lcClass t ht := by
    intro z t hz ht hzt
    cases (Subtype.ext (funext hzt) : z = t)
    rfl
  have hcl : lcClass e he = torusH1Map F K m (lcClass B hB) *
      torusH1Map F K a₁ (lcClass A₁ hA₁) * (torusH1Map F K a₂ (lcClass A₂ hA₂))⁻¹ := by
    rw [torusH1Map_lcClass_eq_mapCocycle, torusH1Map_lcClass_eq_mapCocycle,
      torusH1Map_lcClass_eq_mapCocycle, ← lcClass_invCocycle_eq, ← lcClass_mulCocycle_eq,
      ← lcClass_mulCocycle_eq]
    exact key _ _ _ _ h
  apply (hχ _ _).2
  rw [hcl, map_mul, map_mul, map_inv, e₀, e₁, e₂]

end Values

section Choices

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

/-- **`s_T` and `s_{T'}` correspond under `e' ∘ e⁻¹`.** For admissible choices `c`, `c'` with
conjugating isomorphisms `e`, `e'`, `e_H`, `e'_H` satisfying `f_* e_H = e ∘ ℓ`,
`f'_* e'_H = e' ∘ ℓ`, the characters `s_T ∘ e_*` and `s_{T'} ∘ e'_*` of the cocharacters of the
pinned torus of `G` have the same image `s` under `jH ∘ ℓ^* = jG`; as `jG` is injective, they
are equal. -/
theorem sT_comp_inv_hom_eq
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {jG : PinnedDualTorus dG →* ComplexGL L.n} (hjG : Function.Injective jG)
    (hℓG : ∀ t : PinnedDualTorus dG, jH (t.comp ℓ.toMultiplicative) = jG t)
    {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G (CommAlgCat.of F F)}
    {c c' : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus}
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
        ℓ y ≫ e'.hom)
    (lam : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) :
    c.sT (Multiplicative.ofAdd (lam ≫ e'.inv ≫ e.hom)) = c'.sT (Multiplicative.ofAdd lam) := by
  let t : PinnedDualTorus dG := c.sT.comp (Preadditive.rightComp _ e.hom).toMultiplicative
  let t' : PinnedDualTorus dG := c'.sT.comp (Preadditive.rightComp _ e'.hom).toMultiplicative
  have ht : t.comp ℓ.toMultiplicative =
      c.sT.comp (cocharacterTransport dH eH c.embedding).toMultiplicative := by
    refine MonoidHom.ext fun ξ => ?_
    change c.sT (Multiplicative.ofAdd (ℓ (Multiplicative.toAdd ξ) ≫ e.hom)) =
      c.sT (Multiplicative.ofAdd (Multiplicative.toAdd ξ ≫ eH.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding))
    rw [hℓ]
  have ht' : t'.comp ℓ.toMultiplicative =
      c'.sT.comp (cocharacterTransport dH eH' c'.embedding).toMultiplicative := by
    refine MonoidHom.ext fun ξ => ?_
    change c'.sT (Multiplicative.ofAdd (ℓ (Multiplicative.toAdd ξ) ≫ e'.hom)) =
      c'.sT (Multiplicative.ofAdd (Multiplicative.toAdd ξ ≫ eH'.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding))
    rw [hℓ']
  have heq : t = t' := hjG (by
    rw [← hℓG, ← hℓG, ht, ht', dualTorus_transport_eq_of_isConjugatingIso hdata hc heH,
      dualTorus_transport_eq_of_isConjugatingIso hdata hc' heH'])
  have h := DFunLike.congr_fun heq (Multiplicative.ofAdd (lam ≫ e'.inv))
  change c.sT (Multiplicative.ofAdd ((lam ≫ e'.inv) ≫ e.hom)) =
    c'.sT (Multiplicative.ofAdd ((lam ≫ e'.inv) ≫ e'.hom)) at h
  rwa [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h

/-- **The Tate–Nakayama value of the comparison cocycle on a common torus.** Let `c`, `c'` be
admissible choices, `e`, `e'`, `e_H`, `e'_H` conjugating isomorphisms with `f_* e_H = e ∘ ℓ`,
`f'_* e'_H = e' ∘ ℓ`, and `U` the quotient of `T_sc × T'_sc` by the antidiagonal centre with an
element `κ_U` satisfying the last two conditions of `IsSUElement` for `φ_sc` lifting `e' ∘ e⁻¹`.
Let `φ₁ : T ≅ S₁`, `φ₂ : T' ≅ S₂`, `fᵢ : Sᵢ → V` and `ρ : V_K → S₁_K` with `ρ ∘ f₁ = 1`,
`ρ ∘ f₂ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`, let `κ(λ) = s_T(φ₁⁻¹ ρ λ)`, and let `m : U → V` restrict to
`f₁ φ₁ π` and `f₂ φ₂ π'` on `T_sc` and `T'_sc`. If a cocycle `e_V` of `V` is
`m(B) a₁(A₁) a₂(A₂)⁻¹` with `aᵢ = fᵢ φᵢ π`, where `⟨[B], κ_U⟩ = R` and
`⟨[Aᵢ], s_{Tᵢ}|_{T_{i,sc}}⟩ = dᵢ⁻¹`, then the value of `[e_V]` at `κ` is `R d₁⁻¹ d₂`. -/
theorem hasTorusValue_comparisonCocycle [CharZero F]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {jG : PinnedDualTorus dG →* ComplexGL L.n} (hjG : Function.Injective jG)
    (hℓG : ∀ t : PinnedDualTorus dG, jH (t.comp ℓ.toMultiplicative) = jG t)
    {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G (CommAlgCat.of F F)}
    {c c' : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus}
    (he : IsConjugatingIso dG c.inclusion h e) (he' : IsConjugatingIso dG c'.inclusion h' e')
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
        ℓ y ≫ e'.hom)
    {U : CommGroupScheme (Spec (CommRingCat.of F))}
    {left : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ⟶ U}
    {right : (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus ⟶ U}
    (hq : IsInvariantQuotient F K (choiceWithTorus a₀ c.inclusion c.isMaximal).scInclusion
      (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scInclusion left right)
    (φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scLattice K →+
      (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scLattice K)
    (hφsc : ∀ ν, (choiceWithTorus a₀ c'.inclusion c'.isMaximal).corootMap K (φsc ν) =
      (choiceWithTorus a₀ c.inclusion c.isMaximal).corootMap K ν ≫ e.inv ≫ e'.hom)
    {κU : fixedDual (torusAction F K U)}
    (hright : ∀ ν', κU.val (Multiplicative.ofAdd
        (ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right)) =
      c'.sT (Multiplicative.ofAdd
        ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).corootMap K ν')))
    (hsat : ∀ (mu : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
        (ν : (choiceWithTorus a₀ c.inclusion c.isMaximal).scLattice K) (n : ℤ), n ≠ 0 →
        n • mu = φsc ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right -
          ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left →
        κU.val (Multiplicative.ofAdd mu) = 1)
    {S₁ S₂ V : CommGroupScheme (Spec (CommRingCat.of F))} (hS₁ : IsTorus S₁.toGrp)
    (hV : IsTorus V.toGrp) (φ₁ : c.torus ≅ S₁) (φ₂ : c'.torus ≅ S₂) (f₁ : S₁ ⟶ V)
    (f₂ : S₂ ⟶ V) (ρ : baseChanged F K V ⟶ baseChanged F K S₁)
    (hρ₁ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₁ ≫ ρ = 𝟙 _)
    (hρ₂ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₂ ≫ ρ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom)
    {κ : fixedDual (torusAction F K V)}
    (hκ : ∀ lam : Ylat F K V, κ.val (Multiplicative.ofAdd lam) =
      c.sT (Multiplicative.ofAdd
        (lam ≫ ρ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv)))
    (m : U ⟶ V)
    (hm₁ : left ≫ m = (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫ f₁)
    (hm₂ : right ≫ m = (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫ f₂)
    (B : Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hB : IsLocallyConstant B.val)
    (A₁ : Cocycle (K ≃ₐ[F] K) (affinePoints
      (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp (CommAlgCat.of F K)))
    (hA₁ : IsLocallyConstant A₁.val)
    (A₂ : Cocycle (K ≃ₐ[F] K) (affinePoints
      (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus.toGrp (CommAlgCat.of F K)))
    (hA₂ : IsLocallyConstant A₂.val)
    (eV : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (heV : IsLocallyConstant eV.val)
    (hcoc : ∀ σ, eV.val σ =
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (B.val σ) *
        affinePointsTarget _ (CommGroupScheme.groupHom
            ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫ f₁))
          (CommAlgCat.of F K) (A₁.val σ) *
        (affinePointsTarget _ (CommGroupScheme.groupHom
            ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫ f₂))
          (CommAlgCat.of F K) (A₂.val σ))⁻¹)
    {κ₁ : fixedDual (torusAction F K (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus)}
    (hκ₁ : κ₁.val = scRestriction F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.sT)
    {κ₂ : fixedDual (torusAction F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus)}
    (hκ₂ : κ₂.val = scRestriction F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) c'.sT)
    {R d₁ d₂ : ℂˣ} (hR : HasTorusValue F K U κU (lcClass B hB) R)
    (hd₁ : HasTorusValue F K _ κ₁ (lcClass A₁ hA₁) d₁⁻¹)
    (hd₂ : HasTorusValue F K _ κ₂ (lcClass A₂ hA₂) d₂⁻¹) :
    HasTorusValue F K V κ (lcClass eV heV) (R * d₁⁻¹ * d₂) := by
  have hkey := sT_comp_inv_hom_eq hdata hjG hℓG hc hc' heH heH' hℓ hℓ'
  have e₁ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₁ ≫ ρ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom := by
    rw [hρ₁, Category.comp_id]
  have e₂ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₂ ≫ ρ =
      e'.inv ≫ e.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom := by
    rw [hρ₂, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hinv : (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h₁ : IsDualPullback F K
      ((choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ φ₁.hom ≫ f₁) κ₁ κ := by
    intro x
    rw [hκ₁, hκ]
    change c.sT (Multiplicative.ofAdd (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus)) = _
    refine congrArg (fun y => c.sT (Multiplicative.ofAdd y)) ?_
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% e₁, hinv, Category.comp_id]
  have h₂ : IsDualPullback F K
      ((choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus ≫ φ₂.hom ≫ f₂) κ₂ κ := by
    intro x
    rw [hκ₂, hκ]
    change c'.sT (Multiplicative.ofAdd (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus)) = _
    refine (hkey _).symm.trans (congrArg (fun y => c.sT (Multiplicative.ofAdd y)) ?_)
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% e₂, hinv, Category.comp_id]
  have hφsc' : ∀ ν, φsc ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scToTorus =
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫ e.inv ≫ e'.hom :=
    fun ν => hφsc ν
  have hR₁ : ∀ ν : (choiceWithTorus a₀ c.inclusion c.isMaximal).scLattice K,
      ((ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map left) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map m) ≫ ρ =
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom := by
    intro ν
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hm₁, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [e₁]
  have hR₂ : ∀ ν : (choiceWithTorus a₀ c.inclusion c.isMaximal).scLattice K,
      ((φsc ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map m) ≫ ρ =
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (choiceWithTorus a₀ c.inclusion c.isMaximal).scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom := by
    intro ν
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hm₂, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [e₂, ← Category.assoc, hφsc' ν]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  obtain ⟨x, hx⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal he he' φsc hφsc
  have hκm := eq_of_isInvariantQuotient_of_saturation a₀ c.inclusion c.isMaximal c'.inclusion
    c'.isMaximal left right hq φsc x hx κU.val
    (κ.val.comp (Preadditive.rightComp _
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map m)).toMultiplicative)
    (fun ν' => by
      rw [hright]
      change _ = κ.val (Multiplicative.ofAdd
        ((ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map right) ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map m))
      rw [Category.assoc, ← Functor.map_comp, hm₂]
      have := h₂ ν'
      rw [hκ₂] at this
      exact this)
    hsat
    (fun mu ν n hn hmu => by
      change κ.val (Multiplicative.ofAdd
        (mu ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map m)) = 1
      have hzero : (mu ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map m) ≫ ρ = 0 := by
        apply ylat_smul_injective (K := K) hS₁ hn
        dsimp only
        rw [smul_zero, ← Preadditive.zsmul_comp, ← Preadditive.zsmul_comp, hmu,
          Preadditive.sub_comp, Preadditive.sub_comp, hR₂, hR₁, sub_self]
      rw [hκ, ← Category.assoc, hzero, Limits.zero_comp, ofAdd_zero, map_one])
  have hm : IsDualPullback F K m κU κ := fun y => DFunLike.congr_fun hκm (Multiplicative.ofAdd y)
  have hval := hasTorusValue_lcClass_of_eq_mul_mul_inv hq.isTorus
    (choiceWithTorus a₀ c.inclusion c.isMaximal).scPreimage_isTorus
    (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scPreimage_isTorus hV m _ _ hm h₁ h₂ B hB
    A₁ hA₁ A₂ hA₂ eV heV hcoc hR hd₁ hd₂
  rwa [inv_inv] at hval

end Choices

end Langlands.Endoscopy.Rigid

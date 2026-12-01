import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.DirectImageRestriction
import WeilConjectures.WeilSheaf.MiddleExtension
import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunctionWeil
import WeilConjectures.WeilSheaf.UpperStarLowerStar
import WeilConjectures.WeilSheaf.LisseFiltration

/-!
# Restricting a direct image along an open immersion to an open

For quasi-compact open immersions of schemes over a finite field `k₀`, the direct image of Weil
sheaves commutes with restriction to an open. For a factorization `j = φ ≫ ψ` through an open
immersion `ψ`, the Weil sheaves `ψ^* j_* F` and `φ_* F` have isomorphic underlying pro-étale Weil
sheaves (`WeilSheaf.obj`); these do not depend on the finiteness instances carried by
`WeilSheaf.lowerStar`. For a cartesian square `j' ≫ ι = ι' ≫ j` with `j`, `j'` quasi-compact open
immersions and `ι`, `ι'` open immersions, `ι^* j_* F` and `j'_* ι'^* F` have isomorphic
underlying `ℓ`-adic sheaves on the geometric fibre (`.obj.carrier`), by base change along the
base change of the square to `k̄`.

Consequently, if `j` factors as `φ ≫ ψ` with `φ` of dense image and `ψ : W ⟶ C` an open immersion
with `W` smooth of relative dimension one over `k₀`, and `F` is the restriction of a lisse Weil
sheaf on `W`, then `ψ^* j_* F` is lisse. Lissity of a Weil sheaf only depends on its underlying
pro-étale Weil sheaf (`Langlands.Henniart.Laumon.isLisse_of_obj_iso`), indeed only on its
underlying `ℓ`-adic sheaf on the geometric fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- Lissity of a Weil sheaf only depends on its underlying pro-étale Weil sheaf. -/
theorem isLisse_of_obj_iso {X : Scheme.{u}} [X.Over (Spec (.of k₀))] {F G : WeilSheaf k₀ l X}
    (e : F.obj ≅ G.obj) (hF : F.IsLisse) : G.IsLisse :=
  hF.of_iso (ObjectProperty.isoMk _ e)

section Factorization

variable {C U W : Scheme.{u}} [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))]
  [W.Over (Spec (.of k₀))] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (W ↘ Spec (.of k₀))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
  (φ : U ⟶ W) [IsOpenImmersion φ] [QuasiCompact φ] [φ.IsOver (Spec (.of k₀))]
  (ψ : W ⟶ C) [IsOpenImmersion ψ] [ψ.IsOver (Spec (.of k₀))]

omit [Fact (ringChar k₀ ≠ l)] [IsOpenImmersion j] [QuasiCompact j] [IsOpenImmersion φ]
  [QuasiCompact φ] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (W ↘ Spec (.of k₀))] in
/-- On pro-étale Weil sheaves, if `j = φ ≫ ψ` with `ψ` an open immersion, then
`ψ^* j_* F ≅ φ_* F`: `j_* = ψ_* φ_*` and the counit `ψ^* ψ_* ≅ 𝟭` is an isomorphism. -/
theorem nonempty_proEtale_upperStar_lowerStar_iso_of_comp_eq (h : φ ≫ ψ = j)
    (F : ProEtaleWeilSheaf k₀ l U) :
    Nonempty ((ProEtaleWeilSheaf.upperStar k₀ l ψ).obj
        ((ProEtaleWeilSheaf.lowerStar k₀ l j).obj F) ≅
      (ProEtaleWeilSheaf.lowerStar k₀ l φ).obj F) := by
  have e₃ : (ProEtaleWeilSheaf.lowerStar k₀ l φ ⋙ ProEtaleWeilSheaf.lowerStar k₀ l ψ).obj F =
      (ProEtaleWeilSheaf.lowerStar k₀ l ψ).obj ((ProEtaleWeilSheaf.lowerStar k₀ l φ).obj F) :=
    Functor.comp_obj _ _ _
  have e₄ : (ProEtaleWeilSheaf.lowerStar k₀ l ψ ⋙ ProEtaleWeilSheaf.upperStar k₀ l ψ).obj
      ((ProEtaleWeilSheaf.lowerStar k₀ l φ).obj F) =
      (ProEtaleWeilSheaf.upperStar k₀ l ψ).obj
        ((ProEtaleWeilSheaf.lowerStar k₀ l ψ).obj ((ProEtaleWeilSheaf.lowerStar k₀ l φ).obj F)) :=
    Functor.comp_obj _ _ _
  exact ⟨(ProEtaleWeilSheaf.upperStar k₀ l ψ).mapIso
    ((ProEtaleWeilSheaf.lowerStarCongr k₀ l h.symm).app F ≪≫
      ((ProEtaleWeilSheaf.lowerStarCompIso k₀ l φ ψ).app F).symm ≪≫ eqToIso e₃) ≪≫
    eqToIso e₄.symm ≪≫ (ProEtaleWeilSheaf.lowerStarCompUpperStarIso k₀ l ψ).app _ ≪≫
    eqToIso (Functor.id_obj _)⟩

/-- If a quasi-compact open immersion `j` factors as `φ ≫ ψ` with `ψ` an open immersion, then
`ψ^* j_* F` and `φ_* F` have isomorphic underlying pro-étale Weil sheaves. -/
theorem nonempty_upperStar_directImage_obj_iso_of_comp_eq (h : φ ≫ ψ = j)
    (F : WeilSheaf k₀ l U) :
    Nonempty (((upperStar ψ).obj ((directImage j).obj F)).obj ≅ ((directImage φ).obj F).obj) := by
  have e₁ : ((directImage j).obj F).obj = (ProEtaleWeilSheaf.lowerStar k₀ l j).obj F.obj := rfl
  have e₂ : ((upperStar ψ).obj ((directImage j).obj F)).obj =
      (ProEtaleWeilSheaf.upperStar k₀ l ψ).obj ((directImage j).obj F).obj := rfl
  have e₃ : ((directImage φ).obj F).obj = (ProEtaleWeilSheaf.lowerStar k₀ l φ).obj F.obj := rfl
  obtain ⟨e⟩ := nonempty_proEtale_upperStar_lowerStar_iso_of_comp_eq j φ ψ h F.obj
  rw [e₂, e₁, e₃]
  exact ⟨e⟩

/-- Let a quasi-compact open immersion `j : U ⟶ C` factor as `φ ≫ ψ` through an open
immersion `ψ : W ⟶ C` from a smooth curve `W`, with `φ` of dense image. If a Weil sheaf `F` on
`U` is the restriction of a lisse Weil sheaf `G` on `W`, then the restriction `ψ^* j_* F` of its
direct image is lisse: it is `φ_* F ≅ φ_* φ^* G ≅ G`
(`AlgebraicGeometry.WeilSheaf.IsLisse.nonempty_iso_directImage_upperStar`). -/
theorem isLisse_upperStar_directImage_of_iso [SmoothOfRelativeDimension 1 (W ↘ Spec (.of k₀))]
    (h : φ ≫ ψ = j) (hφ : Dense (Set.range φ.base)) {F : WeilSheaf k₀ l U}
    {G : WeilSheaf k₀ l W} (hG : G.IsLisse) (e : (upperStar φ).obj G ≅ F) :
    ((upperStar ψ).obj ((directImage j).obj F)).IsLisse := by
  obtain ⟨e₁⟩ := nonempty_upperStar_directImage_obj_iso_of_comp_eq j φ ψ h F
  obtain ⟨e₂⟩ := hG.nonempty_iso_directImage_upperStar φ hφ
  exact isLisse_of_obj_iso e₁.symm (hG.of_iso (e₂ ≪≫ (directImage φ).mapIso e))

end Factorization

section FactorizationExists

/-- Existential form of `Langlands.Henniart.Laumon.isLisse_upperStar_directImage_of_iso`:
under its hypotheses, if the open `ψ : W ⟶ C` contains a point `x` and consists of points of
`U` and `x`, then `j_* F` is lisse on some open of `C` with these two properties.

The scheme `W` is determined by the type of `φ`, which precedes the instance arguments on `W`. -/
theorem exists_isLisse_upperStar_directImage_of_factorization {C U : Scheme.{u}}
    [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
    {W : Scheme.{u}} (φ : U ⟶ W) (ψ : W ⟶ C) [hW : W.Over (Spec (.of k₀))]
    [hWf : LocallyOfFiniteType (W ↘ Spec (.of k₀))]
    [hWs : SmoothOfRelativeDimension 1 (W ↘ Spec (.of k₀))] [hφo : IsOpenImmersion φ]
    [hφq : QuasiCompact φ] [hφk : φ.IsOver (Spec (.of k₀))] [hψo : IsOpenImmersion ψ]
    [hψk : ψ.IsOver (Spec (.of k₀))] (h : φ ≫ ψ = j) (hφ : Dense (Set.range φ.base))
    {F : WeilSheaf k₀ l U} {G : WeilSheaf k₀ l W} (hG : G.IsLisse)
    (e : (upperStar φ).obj G ≅ F) (x : C) (hx : x ∈ Set.range ψ.base)
    (hψx : ∀ w, ψ.base w ∈ Set.range j.base ∨ ψ.base w = x) :
    ∃ (W' : Scheme.{u}) (_ : W'.Over (Spec (.of k₀))) (ι : W' ⟶ C) (_ : IsOpenImmersion ι)
      (_ : ι.IsOver (Spec (.of k₀))), x ∈ Set.range ι.base ∧
      (∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x) ∧
      ((upperStar ι).obj ((directImage j).obj F)).IsLisse :=
  ⟨W, _, ψ, hψo, _, hx, hψx, isLisse_upperStar_directImage_of_iso j φ ψ h hφ hG e⟩

end FactorizationExists

section Pullback

variable {C X' U U' : Scheme.{u}} [C.Over (Spec (.of k₀))] [X'.Over (Spec (.of k₀))]
  [U.Over (Spec (.of k₀))] [U'.Over (Spec (.of k₀))] {j : U ⟶ C} {ι : X' ⟶ C} {j' : U' ⟶ X'}
  {ι' : U' ⟶ U}
  [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
  [IsOpenImmersion ι] [ι.IsOver (Spec (.of k₀))]
  [IsOpenImmersion j'] [QuasiCompact j'] [j'.IsOver (Spec (.of k₀))]
  [IsOpenImmersion ι'] [ι'.IsOver (Spec (.of k₀))]
  [LocallyOfFiniteType (C ↘ Spec (.of k₀))] [LocallyOfFiniteType (X' ↘ Spec (.of k₀))]

/-- **The direct image commutes with restriction to an open**, on underlying sheaves. For a
cartesian square `j' ≫ ι = ι' ≫ j` of `k₀`-schemes with `j` a quasi-compact open immersion and
`ι` an open immersion, the underlying sheaves of `ι^* j_* F` and `j'_* ι'^* F` are isomorphic:
weakly étale base change (`AlgebraicGeometry.ProEtale.adicBaseChangeMap`) along the base change
to `k̄` of the square. -/
def upperStarDirectImageCarrierIsoOfIsPullback (h : IsPullback j' ι' ι j)
    (F : WeilSheaf k₀ l U) :
    ((upperStar ι).obj ((directImage j).obj F)).obj.carrier ≅
      ((directImage j').obj ((upperStar ι').obj F)).obj.carrier :=
  have hsq := Scheme.Hom.isPullback_geometricFiberMap_of_isPullback h
    (comp_over j' (Spec (.of k₀))) (comp_over ι' (Spec (.of k₀)))
    (comp_over ι (Spec (.of k₀))) (comp_over j (Spec (.of k₀)))
  have := ProEtale.isIso_adicBaseChangeMap_of_isPullback l hsq
  (asIso (ProEtale.adicBaseChangeMap l hsq.toCommSq)).app F.obj.carrier

/-- For a cartesian square `j' ≫ ι = ι' ≫ j` as in
`Langlands.Henniart.Laumon.upperStarDirectImageCarrierIsoOfIsPullback` and a morphism
`w : W ⟶ X'`, if the restriction `w^* j'_* ι'^* F` is lisse then so is `(w ≫ ι)^* j_* F`. -/
theorem isLisse_upperStar_comp_directImage_of_isPullback (h : IsPullback j' ι' ι j)
    (F : WeilSheaf k₀ l U) {W : Scheme.{u}} [W.Over (Spec (.of k₀))] (w : W ⟶ X')
    [w.IsOver (Spec (.of k₀))]
    (hw : ((upperStar w).obj ((directImage j').obj ((upperStar ι').obj F))).IsLisse) :
    ((upperStar (w ≫ ι)).obj ((directImage j).obj F)).IsLisse := by
  obtain ⟨e⟩ := WeilSheaf.nonempty_iso_upperStar_obj_upperStar_obj w ι (w ≫ ι) rfl
    ((directImage j).obj F)
  have h₁ : ((upperStar w).obj ((upperStar ι).obj ((directImage j).obj F))).IsLisse :=
    ProEtale.IsAdicLisseSheaf.of_iso ((Scheme.Hom.geometricFiberMap w (comp_over w (Spec (.of k₀))))^*ᵃ[l].mapIso
      (upperStarDirectImageCarrierIsoOfIsPullback h F).symm) hw
  exact h₁.of_iso e

end Pullback

end Langlands.Henniart.Laumon

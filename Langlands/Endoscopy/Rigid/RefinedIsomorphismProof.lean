import Langlands.Endoscopy.Rigid.RefinedCocycleProof
import Langlands.Endoscopy.Rigid.CenterImageProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Isomorphisms of refined endoscopic data (Kaletha 2016, §5.3, p. 599)

An isomorphism of refined endoscopic data is an isomorphism of the underlying ordinary endoscopic
data (`refinedIsomorphism`, proving `RefinedIsomorphismStatement`). The auxiliary result
`IsPinnedProjection.map_iso` says that pinned projections `X_*(T̄) → π₁(H)` are natural for an
isomorphism `β : H → H'` that carries the torus of one splitting onto the torus of the other after
a geometric conjugation. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped Pointwise

universe u v

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H H' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- The presentation of `π₁(H')` by the torus `T̄` of the splitting `d` of `H`, embedded into `H'`
through the isomorphism `β : H → H'`, with the derived cover of the chosen presentation of `H'`. -/
def transportedPinnedChoice (d : GaloisPinningData F K H) (β : H ≅ H')
    (hH' : IsConnectedReductive H') : Choice F H' :=
  { chosenChoice F H' hH' with
    torus := d.torus
    inclusion := d.inclusion ≫ β.hom
    isMaximal := (galoisPinning_isMaximalTorus d).comp_iso β }

/-- Pinned projections are natural for an isomorphism `β : H → H'` that carries the torus of the
splitting `d` onto the torus of `d'` after conjugation by `h ∈ H'(K)`, through `e`:
`β_*(p ν) = p'(e ∘ ν)`. -/
theorem IsPinnedProjection.map_iso [IsSepClosure F K] [IsAffineHom H'.X.hom]
    {d : GaloisPinningData F K H} {hH : IsConnectedReductive H}
    {d' : GaloisPinningData F K H'} {hH' : IsConnectedReductive H'}
    {p : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH}
    {p' : cocharacterLattice d'.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H' K hH'}
    (hp : IsPinnedProjection d hH p) (hp' : IsPinnedProjection d' hH' p')
    (β : H ≅ H') (h : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H'))
    (e : d.toSplitPinning.torus ≅ d'.toSplitPinning.torus)
    (he : (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map β.hom ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj H').innerIso h).hom =
      CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map d'.inclusion)
    (ν : cocharacterLattice d.toSplitPinning.torus) :
    fundamentalGroupMap F K H H' hH hH' β.hom (p ν) = p' (ν ≫ e.hom) := by
  have hcmpH' := algebraicFundamentalGroupComparison F K H' hH'
  have hmap := algebraicFundamentalGroupMap F K H H' hH hH' (pinnedChoice d hH)
    (chosenChoice F H' hH') β.hom
  have hnat := hmap.2.2.2 (chosenChoice F H hH) (chosenChoice F H' hH')
  rw [hcmpH'.2.1, LinearMap.id_comp] at hnat
  have hfact : (pinnedChoice d hH).IsTorusFactorization K (transportedPinnedChoice d β hH') β.hom
      (𝟙 _) := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map β.hom =
      (𝟙 _) ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map (d.inclusion ≫ β.hom)
    rw [Functor.map_comp, Category.id_comp]
  have hconj : (transportedPinnedChoice d β hH').IsConjugationComparison K (pinnedChoice d' hH')
      h e := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map (d.inclusion ≫ β.hom) ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H').innerIso h).hom =
      CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map d'.inclusion
    rw [Functor.map_comp, Category.assoc]
    exact he
  rw [hp.eq_comparison, hp'.eq_comparison]
  change (chosenChoice F H hH).mapTo K (chosenChoice F H' hH') β.hom
      ((pinnedChoice d hH).comparison K (chosenChoice F H hH)
        ((pinnedChoice d hH).projection K ν)) = _
  rw [← LinearMap.comp_apply, ← hnat, hmap.2.1.2 (transportedPinnedChoice d β hH') (𝟙 _) hfact ν,
    Category.comp_id, ← hcmpH'.2.2 (transportedPinnedChoice d β hH') (pinnedChoice d' hH')
      (chosenChoice F H' hH'), LinearMap.comp_apply,
    (hcmpH'.1 (transportedPinnedChoice d β hH') (pinnedChoice d' hH')).2.2.2.2 h e hconj ν]

end Transport

/-- **Kaletha 2016, §5.3, p. 599.** An isomorphism of refined endoscopic data is an isomorphism
of the underlying endoscopic data. -/
theorem refinedIsomorphism : RefinedIsomorphismStatement.{u, v} := by
  intro F K _ _ _ _ WF _ _ L D D' q XG _ _ dG jG xG XH _ _ hXH dH jH xH ℓ ζ s
    XH' _ _ hXH' dH' jH' xH' ℓ' ζ' s' g h1 h2 h3
  -- Work in `ComplexGL L.untwisted.n`, the matrix group of the conclusion.
  change ComplexGL L.untwisted.n at g
  change PinnedDualTorus dH →* ComplexGL L.untwisted.n at jH
  change PinnedDualTorus dH' →* ComplexGL L.untwisted.n at jH'
  obtain ⟨hg, hgrp, β, βbar, hdual, -, hq, hs⟩ := h3
  refine ⟨hg, hgrp, ?_⟩
  obtain ⟨p, hp, hps₀⟩ := h1.image
  obtain ⟨p', hp', hps'₀⟩ := h2.image
  have hps : jH (pinnedCenter p (centerImage s)) = D.s := hps₀
  have hps' : jH' (pinnedCenter p' (centerImage s')) = D'.s := hps'₀
  obtain ⟨h, e, x, he, hx, hxt⟩ := hdual
  have hfun := algebraicFundamentalGroupFunctor F K
  -- `β⁻¹_*`, the induced map `π₁(H') → π₁(H)`.
  let βi : fundamentalGroup F XH'.G K hXH'.reductive →ₗ[ℤ]
      fundamentalGroup F XH.G K hXH.reductive :=
    fundamentalGroupMap F K XH'.G XH.G hXH'.reductive hXH.reductive β.inv
  have hinv : ∀ m, βi (fundamentalGroupMap F K XH.G XH'.G hXH.reductive hXH'.reductive β.hom m) =
      m := by
    intro m
    have hc := hfun.2 XH.G XH'.G XH.G hXH.reductive hXH'.reductive hXH.reductive
      (chosenChoice F XH.G hXH.reductive) (chosenChoice F XH'.G hXH'.reductive)
      (chosenChoice F XH.G hXH.reductive) β.hom β.inv
    rw [Iso.hom_inv_id, hfun.1 XH.G hXH.reductive,
      (algebraicFundamentalGroupComparison F K XH.G hXH.reductive).2.1] at hc
    exact LinearMap.congr_fun hc m
  -- `q ∘ β⁻¹ = β̄⁻¹ ∘ q'` on fundamental groups.
  have hqcomp : ∀ m, fundamentalGroupMap F K XH.G XH.Gbar hXH.reductive hXH.reductive_bar XH.q
      (βi m) = fundamentalGroupMap F K XH'.Gbar XH.Gbar hXH'.reductive_bar hXH.reductive_bar
        βbar.inv (fundamentalGroupMap F K XH'.G XH'.Gbar hXH'.reductive hXH'.reductive_bar
          XH'.q m) := by
    intro m
    have hmor : β.inv ≫ XH.q = XH'.q ≫ βbar.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hq
    have hc1 := hfun.2 XH'.G XH.G XH.Gbar hXH'.reductive hXH.reductive hXH.reductive_bar
      (chosenChoice F XH'.G hXH'.reductive) (chosenChoice F XH.G hXH.reductive)
      (chosenChoice F XH.Gbar hXH.reductive_bar) β.inv XH.q
    have hc2 := hfun.2 XH'.G XH'.Gbar XH.Gbar hXH'.reductive hXH'.reductive_bar
      hXH.reductive_bar (chosenChoice F XH'.G hXH'.reductive)
      (chosenChoice F XH'.Gbar hXH'.reductive_bar) (chosenChoice F XH.Gbar hXH.reductive_bar)
      XH'.q βbar.inv
    rw [hmor, ← hc2] at hc1
    exact LinearMap.congr_fun hc1 m
  -- `β⁻¹_*` is Galois equivariant.
  have hgal : ∀ (σ : K ≃ₐ[F] K) m, βi (fundamentalGroupGalois F XH'.G K hXH'.reductive σ m) =
      fundamentalGroupGalois F XH.G K hXH.reductive σ (βi m) :=
    (algebraicFundamentalGroupMap F K XH'.G XH.G hXH'.reductive hXH.reductive
      (chosenChoice F XH'.G hXH'.reductive) (chosenChoice F XH.G hXH.reductive) β.inv).2.2.1
  -- `χ₁ = centerImage ṡ ∘ β⁻¹_*` and `χ = χ₁ · (centerImage ṡ')⁻¹`.
  let χ₁ : ReductiveCenterDual hXH' :=
    (centerImage s).comp βi.toAddMonoidHom.toMultiplicative
  let χ : ReductiveCenterDual hXH' := χ₁ * (centerImage s')⁻¹
  have hχ₁ : χ₁ = χ * centerImage s' := (inv_mul_cancel_right χ₁ (centerImage s')).symm
  -- `x` commutes with `g s g⁻¹`, since `g⁻¹ x g ∈ Ĥ` centralizes `s`.
  have hcomm : x * (g * D.s * g⁻¹) * x⁻¹ = g * D.s * g⁻¹ := by
    have hgrp' : D.group = ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) WF g⁻¹) •
        D'.group := by
      rw [← hgrp, ← mul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul]
    have hmem := Subgroup.smul_mem_pointwise_smul (MonoidHom.inl (ComplexGL L.untwisted.n) WF x)
      (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) WF g⁻¹)) D'.group hx
    rw [← hgrp', ConjAct.toConjAct_smul, ← map_inv, ← map_mul, ← map_mul] at hmem
    have hy : g⁻¹ * x * g⁻¹⁻¹ ∈
        {y | MonoidHom.inl (ComplexGL L.untwisted.n) WF y ∈ D.group} := hmem
    rw [D.dual_eq] at hy
    have hsy := (connectedComponentIn_subset _ _ hy).2
    calc x * (g * D.s * g⁻¹) * x⁻¹
        = g * ((g⁻¹ * x * g⁻¹⁻¹) * D.s) * (g⁻¹ * x * g⁻¹⁻¹)⁻¹ * g⁻¹ := by group
      _ = g * (D.s * (g⁻¹ * x * g⁻¹⁻¹)) * (g⁻¹ * x * g⁻¹⁻¹)⁻¹ * g⁻¹ := by rw [hsy]
      _ = g * D.s * g⁻¹ := by group
  -- The dual torus element of `ṡ` is carried to that of `χ₁`.
  have htor : pinnedCenter p (centerImage s) =
      (pinnedCenter p' χ₁).comp (Preadditive.rightComp _ e.hom :
        cocharacterLattice dH.toSplitPinning.torus →+
          cocharacterLattice dH'.toSplitPinning.torus).toMultiplicative := by
    refine MonoidHom.ext fun y => ?_
    change centerImage s (Multiplicative.ofAdd (p (Multiplicative.toAdd y))) =
      centerImage s (Multiplicative.ofAdd (βi (p' (Multiplicative.toAdd y ≫ e.hom))))
    rw [← IsPinnedProjection.map_iso hp hp' β h e he, hinv]
  have hmain : g * D.s * g⁻¹ = jH' (pinnedCenter p' χ₁) := by
    calc g * D.s * g⁻¹ = x * (g * D.s * g⁻¹) * x⁻¹ := hcomm.symm
      _ = x * g * jH (pinnedCenter p (centerImage s)) * g⁻¹ * x⁻¹ := by rw [hps]; group
      _ = jH' (pinnedCenter p' χ₁) := by rw [htor]; exact hxt _
  refine ⟨p', hp', χ, ⟨?_, ?_⟩, 1, (center L).one_mem, ?_⟩
  · -- `χ` is Galois fixed.
    intro σ m
    change χ₁ (Multiplicative.ofAdd (fundamentalGroupGalois F XH'.G K hXH'.reductive σ m)) *
        (centerImage s' (Multiplicative.ofAdd
          (fundamentalGroupGalois F XH'.G K hXH'.reductive σ m)))⁻¹ =
      χ₁ (Multiplicative.ofAdd m) * (centerImage s' (Multiplicative.ofAdd m))⁻¹
    rw [centerImage_isGaloisFixedCenter s' σ m]
    congr 1
    change centerImage s (Multiplicative.ofAdd
        (βi (fundamentalGroupGalois F XH'.G K hXH'.reductive σ m))) =
      centerImage s (Multiplicative.ofAdd (βi m))
    rw [hgal]
    exact centerImage_isGaloisFixedCenter s σ (βi m)
  · -- `χ` is trivial on the torsion of `π₁(H')_Γ`.
    rintro m ⟨n, hn, hm⟩
    have htm : (augmentationImageRed hXH').mkQ (fundamentalGroupMap F K XH'.G XH'.Gbar
        hXH'.reductive hXH'.reductive_bar XH'.q m) ∈ Submodule.torsion ℤ (YbarPlusRed hXH') := by
      refine (Submodule.mem_torsion_iff _).mpr ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
      change n • toYbarPlusRed hXH' m = 0
      rw [← map_smul]
      exact LinearMap.mem_ker.mp (augmentationRed_le_ker_toYbarPlusRed hXH' hm)
    have hsm := hs _ htm
    change s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ
        (fundamentalGroupMap F K XH.G XH.Gbar hXH.reductive hXH.reductive_bar XH.q (βi m)))) *
      (s' (Multiplicative.ofAdd ((augmentationImageRed hXH').mkQ (fundamentalGroupMap F K XH'.G
        XH'.Gbar hXH'.reductive hXH'.reductive_bar XH'.q m))))⁻¹ = 1
    rw [hsm, hqcomp]
    exact mul_inv_cancel _
  · -- `g s g⁻¹ = jH'(χ ∘ p') · s'`.
    rw [hmain, one_mul, ← hps', ← map_mul, hχ₁]
    rfl

end Langlands.Endoscopy.Rigid

import Langlands.Endoscopy.Rigid.TorusPointFactorization
import Langlands.Endoscopy.Rigid.TorusProjection
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.Integral
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeDensity
import Langlands.GroupScheme.Reductive.LocalSplitNegSimple

/-! # Descent of homomorphisms over `K` to quotient tori

Let `F` be a field of characteristic `0` with separable closure `K`, and let `q : S → S̄`,
`q' : S' → S̄'` be homomorphisms of tori over `F` that are surjective on `K`-points. A
homomorphism `φ : S_K → S'_K` over `K` that carries the kernel of `q` on `K`-points into the
kernel of `q'` descends to a homomorphism `φ̄ : S̄_K → S̄'_K` with `q_K ≫ φ̄ = φ ≫ q'_K`. If `S̄`
is a maximal torus of a group `H̄` through `j̄`, and `φ̄` is induced by conjugation by a point of
`H̄(K)`, then the canonical projections to `π₁(H̄)` and the refined endoscopic elements
transported to `S̄` and `S̄'` correspond under `φ̄`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Langlands.AlgebraicGeometry.PointTopology TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Descent

/-- The value at `x` of a cocharacter `c ≫ g` is the image under `g` of the value of `c`. -/
theorem cocharacterEval_comp_baseChange {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : Ylat F K A) (g : baseChanged F K A ⟶ baseChanged F K A') (x : Kˣ) :
    cocharacterEval (c ≫ g) x = basePointsEquiv F K A'
      (rationalPoints.map (CommGroupScheme.groupHom g)
        ((basePointsEquiv F K A).symm (cocharacterEval c x))) := by
  rw [cocharacterEval_eq_basePointsEquiv, cocharacterEval_eq_basePointsEquiv,
    MulEquiv.symm_apply_apply]
  rfl

/-- The image of a rational point of `S_K` under `q_K` corresponds to the image of the
corresponding `K`-point under `q`. -/
theorem basePointsEquiv_map_baseChange {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : A ⟶ A') (x : rationalPoints (baseChanged F K A).toGrp) :
    basePointsEquiv F K A' (rationalPoints.map
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q)) x) =
      affinePointsTarget A.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K)
        (basePointsEquiv F K A x) :=
  GaloisPointComparison.baseChangeCoeffEquiv_map F K (CommGroupScheme.groupHom q) x

variable [CharZero F] [IsSepClosure F K]

/-- A homomorphism of tori that is surjective on `K`-points has a section of its cocharacter map
up to a positive multiple. -/
theorem exists_latticeSection_of_surjective {S Sb : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp) (hSb : IsTorus Sb.toGrp) (q : S ⟶ Sb)
    (honto : Function.Surjective
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K))) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Ylat F K Sb →ₗ[ℤ] Ylat F K S,
      ∀ ν, latticeMap q (s ν) = (n : ℤ) • ν := by
  obtain ⟨n, hn, s₁, s₂, hP⟩ := exists_section_nsmul_of_onto hS hS hSb q q (fun u => by
    obtain ⟨x, hx⟩ := honto u
    exact ⟨x, 1, by rw [map_one, mul_one, hx]⟩)
  exact ⟨n, hn, s₁ + s₂, fun ν => by rw [LinearMap.add_apply, map_add, hP]⟩

/-- Homomorphisms over `K` out of `S̄_K` that agree after `q_K` agree, when `q` is surjective on
`K`-points. -/
theorem baseChange_cancel_of_surjective {S Sb V : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp) (hSb : IsTorus Sb.toGrp) (hV : IsTorus V.toGrp) (q : S ⟶ Sb)
    (honto : Function.Surjective
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K)))
    {a b : baseChanged F K Sb ⟶ baseChanged F K V}
    (h : (CommGroupScheme.baseChange (algebraBaseMap F K)).map q ≫ a =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map q ≫ b) : a = b := by
  obtain ⟨n, hn, s, hs⟩ := exists_latticeSection_of_surjective hS hSb q honto
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) Sb
    hSb).hom_ext_of_cocharacters_over_field
  intro ν
  apply ylat_smul_injective (K := K) hV hn'
  change (n : ℤ) • (ν ≫ a) = (n : ℤ) • (ν ≫ b)
  rw [← Preadditive.zsmul_comp, ← Preadditive.zsmul_comp, ← hs ν, latticeMap_apply,
    Category.assoc, Category.assoc, h]

/-- **Descent to the quotient tori.** Let `q : S → S̄` and `q' : S' → S̄'` be homomorphisms of
tori over `F` with `q` surjective on `K`-points. A homomorphism `φ : S_K → S'_K` over `K` that
carries the kernel of `q` on `K`-points into the kernel of `q'` induces `φ̄ : S̄_K → S̄'_K` with
`q_K ≫ φ̄ = φ ≫ q'_K`. -/
theorem exists_baseChange_descent {S S' Sb Sb' : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp) (hSb : IsTorus Sb.toGrp) (hSb' : IsTorus Sb'.toGrp)
    (q : S ⟶ Sb) (q' : S' ⟶ Sb')
    (honto : Function.Surjective
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K)))
    (φ : baseChanged F K S ⟶ baseChanged F K S')
    (hker : ∀ x : rationalPoints (baseChanged F K S).toGrp,
      rationalPoints.map
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q)) x =
        1 →
      rationalPoints.map
          (CommGroupScheme.groupHom (φ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q'))
          x = 1) :
    ∃ φb : baseChanged F K Sb ⟶ baseChanged F K Sb',
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map q ≫ φb =
        φ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q' := by
  obtain ⟨n, hn, s, hs⟩ := exists_latticeSection_of_surjective hS hSb q honto
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  set g : baseChanged F K S ⟶ baseChanged F K Sb' :=
    φ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q' with hg
  -- the kernel condition on cocharacters
  have hval : ∀ (y : Ylat F K S) (x : Kˣ), cocharacterEval (latticeMap q y) x = 1 →
      cocharacterEval (y ≫ g) x = 1 := by
    intro y x hy
    rw [cocharacterEval_comp_baseChange]
    have h1 : rationalPoints.map
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q))
        ((basePointsEquiv F K S).symm (cocharacterEval y x)) = 1 := by
      apply (basePointsEquiv F K Sb).injective
      rw [map_one, ← hy, latticeMap_apply, cocharacterEval_comp_baseChange]
    rw [hker _ h1, map_one]
  have hzero : ∀ y : Ylat F K S, latticeMap q y = 0 → y ≫ g = 0 := by
    intro y hy
    apply cocharacterEvalHom_injective hSb'
    ext x : 1
    rw [cocharacterEvalHom_zero]
    exact hval y x (by rw [hy, cocharacterEval_zero])
  -- the composite `g ∘ s` is divisible by `n`
  let Qs : Ylat F K Sb →ₗ[ℤ] Ylat F K Sb' := (Preadditive.rightComp _ g).toIntLinearMap ∘ₗ s
  have hQs (ν : Ylat F K Sb) : Qs ν = s ν ≫ g := rfl
  have hdiv (ν : Ylat F K Sb) : ∃ w, Qs ν = (n : ℤ) • w := by
    obtain ⟨w, hw⟩ := exists_eq_zsmul_of_cocharacterEval_eq_one hSb' ⟨n, hn⟩ (Qs ν)
      (fun x hx => hval (s ν) x (by
        rw [hs, cocharacterEval_zsmul, ← cocharacterEval_zpow, zpow_natCast]
        change cocharacterEval ν (x ^ n) = 1
        rw [show x ^ n = 1 from hx, cocharacterEval_one]))
    exact ⟨w, hw⟩
  let D : Ylat F K Sb' →ₗ[ℤ] Ylat F K Sb' := (n : ℤ) • LinearMap.id
  have hD : Function.Injective D := fun a b h => ylat_smul_injective hSb' hn' h
  have hQsD (ν : Ylat F K Sb) : Qs ν ∈ LinearMap.range D := by
    obtain ⟨w, hw⟩ := hdiv ν
    exact ⟨w, hw.symm⟩
  let l : Ylat F K Sb →ₗ[ℤ] Ylat F K Sb' :=
    (LinearEquiv.ofInjective D hD).symm.toLinearMap ∘ₗ Qs.codRestrict (LinearMap.range D) hQsD
  have hl (ν : Ylat F K Sb) : (n : ℤ) • l ν = Qs ν :=
    congrArg Subtype.val
      ((LinearEquiv.ofInjective D hD).apply_symm_apply (Qs.codRestrict (LinearMap.range D) hQsD ν))
  obtain ⟨φb, hφb⟩ := (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K)
    Sb hSb).exists_hom_of_cocharacterMap l
  refine ⟨φb, ?_⟩
  apply (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S
    hS).hom_ext_of_cocharacters_over_field
  intro ν
  rw [← Category.assoc, hφb]
  apply ylat_smul_injective (K := K) hSb' hn'
  change (n : ℤ) • l _ = (n : ℤ) • (ν ≫ g)
  rw [hl, hQs]
  have h0 := hzero (s (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q) - (n : ℤ) • ν)
    (by rw [map_sub, map_zsmul, hs, latticeMap_apply, sub_self])
  rw [Preadditive.sub_comp, Preadditive.zsmul_comp, sub_eq_zero] at h0
  exact h0

/-- **Descent of an isomorphism to the quotient tori.** If `φ : S_K ≅ S'_K` and its inverse
carry the kernels of `q` and `q'` on `K`-points into each other, then `φ` induces an
isomorphism `φ̄ : S̄_K ≅ S̄'_K` with `q_K ≫ φ̄ = φ ≫ q'_K`. -/
theorem exists_baseChange_descent_iso {S S' Sb Sb' : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp) (hS' : IsTorus S'.toGrp) (hSb : IsTorus Sb.toGrp)
    (hSb' : IsTorus Sb'.toGrp) (q : S ⟶ Sb) (q' : S' ⟶ Sb')
    (honto : Function.Surjective
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K)))
    (honto' : Function.Surjective
      (affinePointsTarget S'.toGrp (CommGroupScheme.groupHom q') (CommAlgCat.of F K)))
    (φ : baseChanged F K S ≅ baseChanged F K S')
    (hker : ∀ x : rationalPoints (baseChanged F K S).toGrp,
      rationalPoints.map
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q)) x =
        1 →
      rationalPoints.map (CommGroupScheme.groupHom
          (φ.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q')) x = 1)
    (hker' : ∀ x : rationalPoints (baseChanged F K S').toGrp,
      rationalPoints.map
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q')) x =
        1 →
      rationalPoints.map (CommGroupScheme.groupHom
          (φ.inv ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q)) x = 1) :
    ∃ φb : baseChanged F K Sb ≅ baseChanged F K Sb',
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map q ≫ φb.hom =
        φ.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map q' := by
  obtain ⟨a, ha⟩ := exists_baseChange_descent hS hSb hSb' q q' honto φ.hom hker
  obtain ⟨b, hb⟩ := exists_baseChange_descent hS' hSb' hSb q' q honto' φ.inv hker'
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply baseChange_cancel_of_surjective hS hSb hSb q honto
    rw [← Category.assoc, ha, Category.assoc, hb, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply baseChange_cancel_of_surjective hS' hSb' hSb' q' honto'
    rw [← Category.assoc, hb, Category.assoc, ha, Iso.inv_hom_id_assoc, Category.comp_id]

end Descent

section Conjugation

variable [IsSepClosure F K]

/-- Let `q : S → S̄` be surjective on `K`-points and `j : S̄ → H̄`, `j' : S̄' → H̄`
homomorphisms. If `q_K ≫ j_K ≫ Int(g) = q_K ≫ φ̄ ≫ j'_K` for `φ̄ : S̄_K → S̄'_K` and
`g ∈ H̄(K)`, then `j_K ≫ Int(g) = φ̄ ≫ j'_K`. -/
theorem comp_innerIso_eq_of_baseChange_comp {S Sb Sb' : CommGroupScheme (Spec (CommRingCat.of F))}
    (hSb : IsTorus Sb.toGrp) {Hb : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Hb.X.hom]
    (q : S ⟶ Sb)
    (honto : Function.Surjective
      (affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K)))
    (j : Sb.toGrp ⟶ Hb) (j' : Sb'.toGrp ⟶ Hb) (φb : baseChanged F K Sb ⟶ baseChanged F K Sb')
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj Hb))
    (h : CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj Hb).innerIso g).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q ≫ φb) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map j') :
    (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj Hb).innerIso g).hom =
      CommGroupScheme.groupHom φb ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map j' := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Infinite K := _root_.infinite_of_isSepClosed K
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) Sb hSb
  have : IsIntegral (baseChanged F K Sb).toGrp.X.left := hsplit.isIntegral
  have hdense : HasDenseRationalPoints K (baseChanged F K Sb).toGrp.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting
      hsplit.isTorus
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints hdense
  intro t
  obtain ⟨x, hx⟩ := honto (basePointsEquiv F K Sb t)
  have ht : rationalPoints.map
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map q))
      ((basePointsEquiv F K S).symm x) = t := by
    apply (basePointsEquiv F K Sb).injective
    rw [basePointsEquiv_map_baseChange, MulEquiv.apply_symm_apply, hx]
  rw [← ht]
  have h' := congrArg (fun m => (basePointsEquiv F K S).symm x ≫ m.hom.hom) h
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h' ⊢
  exact h'

omit [IsSepClosure F K] in
/-- **Transport of canonical projections by conjugation.** If `p` is the canonical projection
for the maximal torus `j : T → H` and `j'_K ≫ Int(g) = φ ≫ j_K` for an isomorphism
`φ : T'_K ≅ T_K` and `g ∈ H(K)`, then `ν ↦ p(ν ≫ φ)` is the canonical projection for `j'`. -/
theorem IsTorusProjection.of_conj {H : GroupScheme (Spec (CommRingCat.of F))}
    {hH : IsConnectedReductive H} {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ H} {j' : T'.toGrp ⟶ H} {p : Ylat F K T →ₗ[ℤ] AlgebraicFundamentalGroup.fundamentalGroup F H K hH}
    (hp : IsTorusProjection hH j p) (φ : baseChanged F K T' ≅ baseChanged F K T)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map j' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso g).hom =
      CommGroupScheme.groupHom φ.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map j) :
    IsTorusProjection hH j' (p ∘ₗ (Preadditive.rightComp _ φ.hom).toIntLinearMap) := by
  obtain ⟨g₀, e, he, hpe⟩ := hp
  refine ⟨g₀ * g, φ ≪≫ e, ?_, fun ν => ?_⟩
  · rw [innerIso_mul_hom, ← Category.assoc, h, Category.assoc, he]
    rfl
  · change p (ν ≫ φ.hom) = _
    rw [hpe, Iso.trans_hom, Category.assoc]

/-- **Transport of the refined endoscopic element by conjugation.** Let `ṡ_S`, `ṡ_{S'}` be the
images of `ṡ` for maximal tori `j̄ : S̄ → H̄` and `j̄' : S̄' → H̄` (`IsTransportedRefinement`). If
`j̄'_K ≫ Int(g) = φ̄ ≫ j̄_K` for an isomorphism `φ̄ : S̄'_K ≅ S̄_K` and `g ∈ H̄(K)`, then
`ṡ_{S'}(ν) = ṡ_S(ν ≫ φ̄)` on `X_*(S̄')`. -/
theorem IsTransportedRefinement.apply_mk_of_conj {XH : ReductiveObject F}
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {s : ReductiveDualPlus hXH}
    {XS XS' : TorusObject F} {jbar : XS.Sbar.toGrp ⟶ XH.Gbar} {jbar' : XS'.Sbar.toGrp ⟶ XH.Gbar}
    {sS : TorusDualPlus (K := K) XS} {sS' : TorusDualPlus (K := K) XS'}
    (hsS : IsTransportedRefinement hXH s XS jbar sS)
    (hsS' : IsTransportedRefinement hXH s XS' jbar' sS')
    (φ : baseChanged F K XS'.Sbar ≅ baseChanged F K XS.Sbar)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar))
    (h : (GroupScheme.baseChange (algebraBaseMap F K)).map jbar' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj XH.Gbar).innerIso g).hom =
      CommGroupScheme.groupHom φ.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map jbar)
    (ν : Ylat F K XS'.Sbar) :
    sS' (Multiplicative.ofAdd (YbarPlus.mk (K := K) XS'.q ν)) =
      sS (Multiplicative.ofAdd (YbarPlus.mk (K := K) XS.q (ν ≫ φ.hom))) := by
  obtain ⟨p, hp, hsp⟩ := hsS
  obtain ⟨p', hp', hsp'⟩ := hsS'
  have hq := IsTorusProjection.of_conj hp φ g h
  rw [hsp', hsp, IsTorusProjection.unique hp'.isMaximalTorus hp' hq]
  rfl

end Conjugation

end Langlands.Endoscopy.Rigid

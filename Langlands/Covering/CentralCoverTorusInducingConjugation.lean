import Langlands.Covering.CentralCoverParabolicSubgroupConjugation
import Langlands.Covering.CentralCoverTorusLeftTranslation
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence

/-! # Rational conjugation of smooth torus inducing data -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P P₁ M M₁ : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {p₁ : P₁ ⟶ G} {l : M ⟶ P} {l₁ : M₁ ⟶ P₁}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {H : Subgroup E} {χ : H →* ℂˣ}

/-- Conjugation by the lift of a rational point preserves the inducing character conditions
for an isomorphic presentation of the conjugate Levi. -/
theorem IsCoverTorusInducingCharacter.conjugate
    (hχ : IsCoverTorusInducingCharacter π p l σ H χ)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (k : M₁ ≅ M) (hk : k.hom ≫ (l ≫ p) ≫ (G.innerIso s).hom = l₁ ≫ p₁)
    (hσ : IsRationalLift π σ) :
    let α := MulAut.conj (σ (rationalInnerPoint F G s))
    IsCoverTorusInducingCharacter π p₁ l₁ σ (H.map α.toMonoidHom)
      (χ.comp (α.subgroupMap H).symm.toMonoidHom) := by
  intro α
  let β := MulAut.conj (innerAdelicPoint F G s)
  let H₁ := H.map α.toMonoidHom
  let e := α.subgroupMap H
  obtain ⟨hM, hH, hKer, hRat, hCont, hTriv, hInj⟩ := hχ
  have hπ' (z : E) : π (α z) = β (π z) := by
    simp only [α, β, MulAut.conj_apply, map_mul, map_inv,
      show π (σ (rationalInnerPoint F G s)) = innerAdelicPoint F G s from hσ _]
  have hAd (z : E) : π (α z) ∈ (map F M₁ G (l₁ ≫ p₁)).toMonoidHom.range ↔
      π z ∈ (map F M G (l ≫ p)).toMonoidHom.range := by
    rw [hπ', adelicImage_conjugate_of_iso (l ≫ p) (l₁ ≫ p₁) k s hk, Subgroup.mem_map_equiv]
    change β.symm (β (π z)) ∈ _ ↔ _
    rw [β.symm_apply_apply]
  have hComm (z : E) :
      α z ∈ Subgroup.centralizer (H₁ : Set E) ↔ z ∈ Subgroup.centralizer (H : Set E) := by
    simp only [Subgroup.mem_centralizer_iff]
    constructor
    · intro hz y hy
      have hy' : α y ∈ H₁ := ⟨y, hy, rfl⟩
      apply α.injective
      simpa only [map_mul] using hz (α y) hy'
    · intro hz y hy
      obtain ⟨x, hx, rfl⟩ := hy
      change α x * α z = α z * α x
      simpa only [map_mul] using congrArg α (hz x hx)
  have hKer' (z : E) : α z ∈ π.ker ↔ z ∈ π.ker := by
    simp only [MonoidHom.mem_ker, hπ', β.map_eq_one_iff]
  have hR := coverRationalLeviImage_conjugate (σ := σ) k s hk
  change IsCoverTorusInducingCharacter π p₁ l₁ σ H₁ (χ.comp e.symm.toMonoidHom)
  refine ⟨IsSplitTorus.of_iso k hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    obtain ⟨z, rfl⟩ := α.surjective z
    change (π (α z) ∈ (map F M₁ G (l₁ ≫ p₁)).toMonoidHom.range ∧
      α z ∈ Subgroup.centralizer (H₁ : Set E)) ↔ α z ∈ H₁
    rw [hAd, hComm]
    change z ∈ (map F M G (l ≫ p)).toMonoidHom.range.comap π ⊓
      Subgroup.centralizer (H : Set E) ↔ α z ∈ H₁
    rw [hH]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨y, hy, h⟩ => α.injective h ▸ hy⟩
  · intro z hz
    obtain ⟨z, rfl⟩ := α.surjective z
    exact ⟨z, hKer ((hKer' z).1 hz), rfl⟩
  · rw [hR]
    exact Subgroup.map_mono hRat
  · have he : Continuous (fun t : H₁ => (e.symm t : E)) := by
      change Continuous (fun t : H₁ => α.symm (t : E))
      simp only [α, MulAut.conj_symm_apply]
      fun_prop
    exact hCont.comp (he.subtype_mk fun t => (e.symm t).property)
  · intro t ht
    rw [hR, Subgroup.mem_map_equiv] at ht
    exact hTriv (e.symm t) ht
  · intro t ht y hy hty
    obtain ⟨x, rfl⟩ := e.surjective t
    obtain ⟨z, rfl⟩ := e.surjective y
    apply congrArg e
    apply hInj ((hKer' x).1 ht) ((hKer' z).1 hy)
    change χ (e.symm (e x)) = χ (e.symm (e z)) at hty
    simpa only [MulEquiv.symm_apply_apply] using hty

section Sections

variable [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine P₁.X.left] [LocallyOfFiniteType P₁.X.hom]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion p₁.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}

omit [NumberField F] in
/-- The half-modulus parameter is natural under an isomorphism of parabolics. -/
theorem halfModulusParameter_restrict_iso (j : P₁ ≅ P) :
    parameterRestrict j.hom (halfModulusParameter F P) = halfModulusParameter F P₁ := by
  have h : characterRestrict j.hom (Lie.adjointDeterminantCharacter P) =
      Lie.adjointDeterminantCharacter P₁ :=
    AutomorphicAction.characterRestrict_determinantCharacter_of_intertwining
      (AutomorphicAction.conjugation (𝟙 P₁)) (AutomorphicAction.conjugation (𝟙 P)) j.hom j
      (fun h x => by
        simp only [AutomorphicAction.conjugation_act, MonObj.mul_comp, GrpObj.inv_comp,
          Grp.id_hom_hom, Category.comp_id])
      _ _
  change (1 / 2 : ℂ) ⊗ₜ[ℤ] characterRestrict j.hom (Lie.adjointDeterminantCharacter P) =
    (1 / 2 : ℂ) ⊗ₜ[ℤ] Lie.adjointDeterminantCharacter P₁
  rw [h]

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))
  (hK : IsIwasawaCompact p K) (hK₁ : IsIwasawaCompact p₁ K)

/-- Rational conjugation transports the normalized inducing law, smooth sections and
right compact finiteness. The left invariance subgroup is transported by the same lift. -/
def CoverTorusInducingConjugationStatement : Prop :=
  have := ‹IsClosedImmersion p₁.hom.hom.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsTopologicalGroup E›;
  ∀ (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (j : P₁ ≅ P) (k : M₁ ≅ M),
    j.hom ≫ p ≫ (G.innerIso s).hom = p₁ →
    l₁ ≫ j.hom = k.hom ≫ l →
    IsRationalLift π σ →
    ∀ {H : Subgroup E} {χ : H →* ℂˣ},
      IsCoverTorusInducingCharacter π p l σ H χ →
      let b := σ (rationalInnerPoint F G s)
      let α := MulAut.conj b
      let H₁ := H.map α.toMonoidHom
      let χ₁ := χ.comp (α.subgroupMap H).symm.toMonoidHom
      IsCoverTorusInducingCharacter π p₁ l₁ σ H₁ χ₁ ∧
      ∀ (Γ : Subgroup E) (L : Subgroup (InfiniteAdelicGroupPoints F G)) (φ : E → ℂ),
        φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ →
        IsInfiniteSubgroupFinite π L φ →
        (fun g => φ (b⁻¹ * g)) ∈
          coverSmoothTorusSections hsmooth hcalc rho π (Γ.map α.toMonoidHom) hK₁ H₁ χ₁ ∧
        IsInfiniteSubgroupFinite π L (fun g => φ (b⁻¹ * g))

theorem coverTorusInducingConjugation :
    CoverTorusInducingConjugationStatement (l := l) (l₁ := l₁) (π := π) (σ := σ)
      hsmooth hcalc rho hK hK₁ := by
  intro s j k hp hl hσ H χ hχ b α H₁ χ₁
  have hk : k.hom ≫ (l ≫ p) ≫ (G.innerIso s).hom = l₁ ≫ p₁ := by
    simpa only [Category.assoc, hp] using
      (congrArg (fun f => f ≫ p ≫ (G.innerIso s).hom) hl).symm
  have hχ₁ : IsCoverTorusInducingCharacter π p₁ l₁ σ H₁ χ₁ := hχ.conjugate s k hk hσ
  refine ⟨hχ₁, fun Γ L φ hφ hf => ⟨?_, hf.leftTranslate b⁻¹⟩⟩
  refine coverSmoothTorusLeftTranslation hsmooth hcalc hK hK₁ b⁻¹ χ χ₁ ?_ ?_ φ hφ
  · intro z hz
    rw [Subgroup.mem_map_equiv] at hz
    simpa only [α, MulAut.conj_symm_apply, inv_inv] using hz
  · intro t₁
    let t := (α.subgroupMap H).symm t₁
    have ht : (t : E) = b⁻¹ * (t₁ : E) * b := by
      change α.symm (t₁ : E) = _
      exact MulAut.conj_symm_apply b _
    refine ⟨t, by simpa only [inv_inv] using ht, ?_⟩
    have hAd : π (t₁ : E) ∈ (map F M₁ G (l₁ ≫ p₁)).toMonoidHom.range := by
      have h : (t₁ : E) ∈ H₁ := t₁.property
      rw [← hχ₁.2.1] at h
      exact h.1
    obtain ⟨m, hm⟩ := hAd
    let a := map F M₁ P₁ l₁ m
    have ha : map F P₁ G p₁ a = π (t₁ : E) := by
      rw [← map_comp_apply_of_hom]
      exact hm
    have hb : π b = innerAdelicPoint F G s := hσ _
    have hOld : map F P G p (map F P₁ P j.hom a) = π (t : E) := by
      apply (MulAut.conj (innerAdelicPoint F G s)).injective
      calc
        _ = map F P₁ G (j.hom ≫ p ≫ (G.innerIso s).hom) a := by
          rw [← Category.assoc, map_comp_apply_of_hom, map_comp_apply_of_hom]
          exact (affinePointsTarget_innerIso_hom F G s _).symm
        _ = _ := by
          rw [hp, ha, MulAut.conj_apply, ht, map_mul, map_mul, map_inv, hb]
          group
    change (χ t : ℂ) * hK₁.heightPower (halfModulusParameter F P₁) (π (t₁ : E)) =
      (χ t : ℂ) * hK.heightPower (halfModulusParameter F P) (π (t : E))
    congr 1
    rw [← ha, ← hOld]
    calc
      _ = parameterPower F P₁ (halfModulusParameter F P₁) a := by
        rw [IsIwasawaCompact.heightPower, hK₁.height_map, parameterPower]
      _ = parameterPower F P (halfModulusParameter F P) (map F P₁ P j.hom a) := by
        rw [← halfModulusParameter_restrict_iso j, parameterPower_parameterRestrict]
      _ = _ := by rw [IsIwasawaCompact.heightPower, hK.height_map, parameterPower]

end Sections

end Langlands.Covering.CentralCover

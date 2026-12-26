import Langlands.Stabilization.Elliptic.TorusShaPairing
import Langlands.Stabilization.Elliptic.KerOneFiniteLevel

/-! # Naturality of the duality between homology modulo corestrictions and the localization
kernel -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaPairingNatural

open _root_.CategoryTheory CharacterDuality TorusShaPairing

set_option autoImplicit false

section Sha

variable {k G : Type} [CommRing k] [Group G] {X Y : Rep.{0} k G} (φ : X ⟶ Y) {ι : Type}
  (H : ι → Subgroup G)

/-- Pullback of first cohomology with coefficients in `Hom(-, ℂˣ)` along a morphism of
representations. -/
abbrev pull : DualH1 Y (Additive ℂˣ) →+ DualH1 X (Additive ℂˣ) :=
  pullH1 (Additive ℂˣ) (MonoidHom.id G) (φ : X ⟶ Rep.res (MonoidHom.id G) Y)

/-- The map induced by `φ` on first homology modulo corestrictions. -/
def homologyMap : (groupHomology.H1 X ⧸ coresRange X H) →+ (groupHomology.H1 Y ⧸ coresRange Y H) :=
  QuotientAddGroup.map _ _ (groupHomology.map (MonoidHom.id G) φ 1).hom.toAddMonoidHom (by
    unfold coresRange
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    rw [AddSubgroup.mem_comap]
    refine AddSubgroup.mem_iSup_of_mem i ⟨groupHomology.map (MonoidHom.id (H i))
      ((Rep.resFunctor (H i).subtype).map φ) 1 z, ?_⟩
    change (groupHomology.map (MonoidHom.id (H i)) ((Rep.resFunctor (H i).subtype).map φ) 1 ≫
      groupHomology.map (H i).subtype (𝟙 _) 1) z =
        (groupHomology.map (H i).subtype (𝟙 _) 1 ≫ groupHomology.map (MonoidHom.id G) φ 1) z
    rw [← groupHomology.map_comp, ← groupHomology.map_comp]
    rfl)

theorem homologyMap_mk (y : groupHomology.H1 X) :
    homologyMap φ H (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk (groupHomology.map (MonoidHom.id G) φ 1 y) :=
  rfl

/-- Pullback preserves the classes trivial on all `H i`. -/
theorem pull_mem_sha (c : DualH1 Y (Additive ℂˣ)) (hc : c ∈ sha Y (Additive ℂˣ) H) :
    pull φ c ∈ sha X (Additive ℂˣ) H := by
  rw [mem_sha_iff _ (Additive ℂˣ) _ (Module.Baer.of_divisible _)] at hc ⊢
  intro y hy
  rw [AddMonoidHom.mem_ker]
  have hmap : groupHomology.map (MonoidHom.id G) φ 1 y ∈ coresRange Y H := by
    have h := QuotientAddGroup.eq_zero_iff (N := coresRange Y H)
      (groupHomology.map (MonoidHom.id G) φ 1 y)
    rw [← h, ← homologyMap_mk, (QuotientAddGroup.eq_zero_iff y).mpr hy, map_zero]
  have h := toChar_map (Additive ℂˣ) (MonoidHom.id G)
    (φ : X ⟶ Rep.res (MonoidHom.id G) Y) c y
  rw [← h]
  exact hc hmap

/-- Pullback on the classes trivial on all `H i`. -/
def pullSha : sha Y (Additive ℂˣ) H →+ sha X (Additive ℂˣ) H where
  toFun c := ⟨pull φ c.1, pull_mem_sha φ H c.1 c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' c c' := Subtype.ext (map_add _ c.1 c'.1)

/-- **Naturality of the character pairing.** -/
theorem shaCharEquiv_natural (s : sha Y (Additive ℂˣ) H)
    (q : groupHomology.H1 X ⧸ coresRange X H) :
    shaCharEquiv Y H s (homologyMap φ H q) = shaCharEquiv X H (pullSha φ H s) q := by
  induction q using QuotientAddGroup.induction_on with
  | H y =>
    rw [homologyMap_mk, shaCharEquiv_apply, shaCharEquiv_apply]
    exact congrArg (fun z => ((Additive.toMul z : ℂˣ) : ℂ))
      (toChar_map (Additive ℂˣ) (MonoidHom.id G) (φ : X ⟶ Rep.res (MonoidHom.id G) Y) s.1 y)

end Sha

section KerOne

open KerOneFiniteLevel Langlands.Stabilization.Coefficient ProfiniteCohomology

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  {k : Type} [CommRing k] {X Y : Rep.{0} k Gal(E/F)} (φ : X ⟶ Y)
  {MX MY : Type} [AddCommGroup MX] [AddCommGroup MY]
  {ρX : Representation ℤ Gal(AlgebraicClosure F/F) MX}
  {ρY : Representation ℤ Gal(AlgebraicClosure F/F) MY} {eX : X ≃+ MX} {eY : Y ≃+ MY}

/-- **Naturality of the comparison with the localization kernel**: pulling back along `φ`
corresponds to the map of coefficients dual to `φ`. -/
theorem kerOneEquiv_natural (hρX : IsOpen (ρX.ker : Set Gal(AlgebraicClosure F/F)))
    (hρY : IsOpen (ρY.ker : Set Gal(AlgebraicClosure F/F)))
    (heX : ∀ σ x, eX (X.ρ (res E σ) x) = ρX σ (eX x))
    (heY : ∀ σ x, eY (Y.ρ (res E σ) x) = ρY σ (eY x))
    (hEX : (res (F := F) E).ker ≤ ρX.ker) (hEY : (res (F := F) E).ker ≤ ρY.ker)
    (f : centreRep ρY ⟶ centreRep ρX)
    (hf : ∀ χ m, asLin ρX (f.hom χ) m = asLin ρY χ (eY (φ.hom (eX.symm m))))
    (s : sha Y (Additive ℂˣ) (decomp E)) :
    letI := centreRep_smooth ρX hρX
    letI := centreRep_smooth ρY hρY
    (kerOneEquiv hρX heX hEX (pullSha φ (decomp E) s)).1 =
      (coeffMap f 1).hom (kerOneEquiv hρY heY hEY s).1 := by
  let _ := centreRep_smooth ρX hρX
  let _ := centreRep_smooth ρY hρY
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective s.1
  rw [kerOneEquiv_apply, kerOneEquiv_apply]
  change inflateH1 hρX heX (pull φ s.1) = (coeffMap f 1).hom (inflateH1 hρY heY s.1)
  rw [← hz, pull, pullH1_mk, inflateH1_mk, inflateH1_mk]
  refine (?_ : _ = _).trans (cohomologyMap_cohomologyπ f (inflateCocycle hρY heY z)).symm
  congr 1
  apply KerOneFiniteLevel.cocycles_ext
  intro σ
  rw [val_inflateCocycle]
  change _ = cochainOf (centreRep ρX) (cocycleι (centreRep ρX) 1
    (HomologicalComplex.cyclesMap (coeffCochainsMap f) 1 (inflateCocycle hρY heY z))) (fun _ => σ)
  rw [cochainOf_cocycleι_cyclesMap]
  change _ = f.hom (val (centreRep ρY) (inflateCocycle hρY heY z) σ)
  rw [val_inflateCocycle]
  apply asLin_injective
  ext m
  rw [hf, inflateFun_apply, inflateFun_apply, AddEquiv.symm_apply_apply]
  rfl

end KerOne

end Langlands.Stabilization.Elliptic.TorusShaPairingNatural

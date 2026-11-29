import Langlands.Global.AdelicRankOneGaloisOrbitHeight
import Langlands.Global.AdelicSiegelSetupChamberTransport
import Langlands.Global.AdelicSiegelSetupConjugacyStatement
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Rational.PseudoParabolicAmbientTransport
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy

/-! # Rational conjugacy of adelic Siegel sets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints AdelicSiegelFactors GaloisPointComparison

section Algebraic

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  {ν : cocharacterLattice T} {ν' : cocharacterLattice T'}
  {T₀ T₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {j : T₀ ⟶ T} {j' : T₀' ⟶ T'}

private theorem exists_siegelUnipotentIso (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j') (f : G ≅ G)
    (eP : Standard.parabolicScheme i ν ∅ ≅ Standard.parabolicScheme i' ν' ∅)
    (hp : Standard.parabolicHom i ν ∅ ≫ f.hom =
      eP.hom ≫ Standard.parabolicHom i' ν' ∅) :
    ∃ eN : Standard.unipotentScheme i ν ∅ ≅ Standard.unipotentScheme i' ν' ∅,
      Standard.unipotentHom i ν ∅ ≫ f.hom =
        eN.hom ≫ Standard.unipotentHom i' ν' ∅ := by
  let u := Standard.unipotentToParabolic i ν ∅
  let u' := Standard.unipotentToParabolic i' ν' ∅
  have hu : IsUnipotentRadical (u ≫ eP.hom) := h.2.2.2.2.1.1.comp_iso eP
  have hu' : IsUnipotentRadical u' := h'.2.2.2.2.1.1
  have hr := hu.range_eq hu'
  have hrep : (SubgroupFunctor.range (u ≫ eP.hom)).IsRepresentedBy (u ≫ eP.hom) :=
    ⟨hu.isClosedSubgroup.mono_overHom, rfl⟩
  have hrep' : (SubgroupFunctor.range (u ≫ eP.hom)).IsRepresentedBy u' :=
    ⟨hu'.isClosedSubgroup.mono_overHom, hr.symm⟩
  refine ⟨hrep.isoOfIsRepresentedBy hrep', ?_⟩
  rw [← Standard.unipotentToParabolic_comp i ν ∅, ← Standard.unipotentToParabolic_comp i' ν' ∅,
    Category.assoc, hp, ← Category.assoc, ← Category.assoc, hrep.isoOfIsRepresentedBy_hom_comp hrep']

private theorem exists_siegelLeviIso (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j') (f : G ≅ G) (e : T ≅ T')
    (hi : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i') :
    ∃ eM : Standard.leviScheme i ν ∅ ≅ Standard.leviScheme i' ν' ∅,
      Standard.leviHom i ν ∅ ≫ f.hom = eM.hom ≫ Standard.leviHom i' ν' ∅ := by
  have hc := (torusCentralizer_eq_comap_of_iso_square i i' (CommGroupScheme.groupIso e) f hi).symm
  rw [← h.2.2.2.2.2.1, ← h'.2.2.2.2.2.1] at hc
  let rep := Standard.isRepresentedBy_leviHom i ν ∅
  let rep' := Standard.isRepresentedBy_leviHom i' ν' ∅
  exact ⟨rep.isoOfComap rep' f hc, (rep.isoOfComap_hom_comp rep' f hc).symm⟩

end Algebraic

/-- A single rational left translate carries one Siegel set into the other setup with the same
chamber threshold and preserves the modulus of its positive coordinate. -/
theorem siegelSetupConjugacy : SiegelSetupConjugacyStatement := by
  intro F _ _ G _ _ _ hG T i ν T₀ j h T' i' ν' T₀' j' h' C t Ω hΩ
  obtain ⟨q, eP, e, e₀, hp, hi, hchamber⟩ := exists_siegelSetupChamberTransport hG h h' t
  let f := G.innerIso q
  obtain ⟨eN, hN⟩ := exists_siegelUnipotentIso h h' f eP hp
  obtain ⟨eM, hM⟩ := exists_siegelLeviIso h h' f e hi
  let qF := rationalCoeffEquiv F G q
  let qA := rational F G qF
  let c := map F G G f.hom
  let nMap := map F _ _ eN.hom
  let mMap := mapNormOne F _ _ eM.hom
  let C' : CompactFactors F G (Standard.unipotentScheme i' ν' ∅) (Standard.leviScheme i' ν' ∅) :=
    { omegaN := nMap '' C.omegaN
      omegaM := mMap '' C.omegaM
      compact_omegaN := C.compact_omegaN.image nMap.continuous
      compact_omegaM := C.compact_omegaM.image mMap.continuous
      compactSubgroup := C.compactSubgroup.map c.toMonoidHom
      compact_compactSubgroup := by
        rw [Subgroup.coe_map]
        exact C.compact_compactSubgroup.image c.continuous }
  have hnMap (n : AdelicGroupPoints F (Standard.unipotentScheme i ν ∅)) :
      c (map F _ G (Standard.unipotentHom i ν ∅) n) =
        map F _ G (Standard.unipotentHom i' ν' ∅) (nMap n) := by
    change map F G G f.hom (map F _ G (Standard.unipotentHom i ν ∅) n) = _
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hN]
  have hmMap (m : normOneSubgroup F (Standard.leviScheme i ν ∅)) :
      c (map F _ G (Standard.leviHom i ν ∅) m) =
        map F _ G (Standard.leviHom i' ν' ∅) (mMap m) := by
    change map F G G f.hom (map F _ G (Standard.leviHom i ν ∅) m) =
      map F _ G (Standard.leviHom i' ν' ∅) (map F _ _ eM.hom m)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hM]
  have hconj (y : AdelicGroupPoints F G) : c y = qA * y * qA⁻¹ :=
    map_innerIso_hom F G q y
  refine ⟨qA, ⟨qF, rfl⟩, C', t, (qA * ·) '' Ω, hΩ.image
    (continuous_const.mul continuous_id), ?_⟩
  intro a x hx
  obtain ⟨z, hz, n, hn, m, hm, ha, k, hk, w, hw, rfl⟩ := hx
  obtain ⟨ha', haMap, hmod⟩ := hchamber a ha
  let a' := siegelPositivePointMap e₀.hom a
  refine ⟨a', ⟨z, hz, nMap n, ⟨n, hn, rfl⟩, mMap m, ⟨m, hm, rfl⟩, ha', c k,
    ⟨k, hk, rfl⟩, qA * w, ⟨w, hw, rfl⟩, ?_⟩, hmod⟩
  have hqz : qA * z = z * qA :=
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G hz) qA
  rw [← hnMap n, ← hmMap m, ← haMap, ← map_mul c, ← map_mul c, ← map_mul c, hconj]
  rw [← mul_assoc, ← mul_assoc, hqz]
  group

end Langlands.Global

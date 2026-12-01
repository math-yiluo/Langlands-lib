import Langlands.Representation.Exponents.FullPieceConjugatedInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegular
import Langlands.Representation.Aubert.General.RepresentedStandardCuspidality
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisExactnessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitUniformAnnihilators

/-! # Full geometric-lemma pieces of standard parabolics as lower induced representations -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily RepresentedParabolic

section Membership

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- A point `x` of `H` lies in the preimage under `j : H ⟶ G` of the conjugate `n S n⁻¹`
exactly when `n⁻¹ j(x) n ∈ S`. -/
theorem mem_comap_comap_innerIso_inv_iff (S : SubgroupFunctor G) (j : H ⟶ G)
    (n : rationalPoints G) (x : rationalPoints H) :
    x ∈ ((S.comap (G.innerIso n).inv).comap j).rationalPoints ↔
      n⁻¹ * rationalPoints.map j x * n ∈ S.rationalPoints := by
  rw [SubgroupFunctor.rationalPoints_comap, Subgroup.mem_comap,
    SubgroupFunctor.rationalPoints_comap_innerIso_inv, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]

/-- The point image of a representing homomorphism is the subgroup of rational points. -/
theorem pointImage_eq_of_isRepresentedBy {S : SubgroupFunctor G} {j : H ⟶ G}
    (h : S.IsRepresentedBy j) : pointImage j = S.rationalPoints := by
  rw [pointImage_eq_range_carrier, h.2]

/-- `Int(g⁻¹)⁻¹ = Int(g)`. -/
theorem innerIso_inv_inv (g : rationalPoints G) :
    (G.innerIso g⁻¹).inv = (G.innerIso g).hom := by
  rw [← G.innerIso_inv_hom g⁻¹, inv_inv]

end Membership

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "pₛ" => Standard.parabolicHom i ν (rootSet i ν I)
set_option hygiene false in
local notation "lₛ" => Standard.leviToParabolic i ν (rootSet i ν I)
set_option hygiene false in
local notation "rₛ" => Standard.unipotentToParabolic i ν (rootSet i ν I)
set_option hygiene false in
local notation "pₛ'" => Standard.parabolicHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "lₛ'" => Standard.leviToParabolic i ν (rootSet i ν I')
set_option hygiene false in
local notation "rₛ'" => Standard.unipotentToParabolic i ν (rootSet i ν I')
set_option hygiene false in
local notation "geom" =>
  standard_representatives_geometric_of_standardCocharacter i ν standardCocharacter hG hi hν I
set_option hygiene false in
local notation "geom'" =>
  standard_representatives_geometric_of_standardCocharacter i ν standardCocharacter hG hi hν I'
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ

set_option linter.overlappingInstances false in
set_option maxHeartbeats 3200000 in
/-- **A full piece of the standard geometric lemma is a lower induced representation.**
Let `P = P_I` and `Q = P_{I'}` be standard parabolics and `z ∈ G(F)` such that the first
intersection parabolic `P' = M ∩ zQz⁻¹` of the geometric lemma is all of `M = M_I`. Then
there is a normalizer element `n` of the maximal split torus with `n M_I n⁻¹ ⊆ M_{I'}` and
`n⁻¹ ∈ P(F) z Q(F)`, such that the geometric-lemma piece `i^L_{Q'} e^* r^M_{P'}(π ⊗ χ)`
of the twist of `π` by a unitary unramified character `χ` is equivalent to the lower induced
representation `I^{M_{I'}}_{M_{I'} ∩ nPn⁻¹}(n(π ⊗ χ))`. -/
theorem exists_lowerInducedRepresentation_equiv_fullPiece
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
    (χ : unitaryUnramifiedCharacters νM) {z : rationalPoints G}
    (D : GeometricLemmaIntersectionDatum pₛ lₛ rₛ geom.1 geom.2.2.1 geom.2.1 geom.2.2.2
      pₛ' lₛ' rₛ' geom'.1 geom'.2.2.1 geom'.2.1 geom'.2.2.2 z)
    [IsIso D.p'] :
    ∃ (n : normalizerPoints i)
      (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I')),
      (∃ a ∈ pointImage pₛ, ∃ b ∈ pointImage pₛ', ((n : rationalPoints G))⁻¹ = a * z * b) ∧
      Nonempty ((D.pieceFunctor.obj
          (SmoothRep.pullback (leviRationalPointHomeomorph i ν I) (twistRep χ).val.obj)).ρ.Equiv
        (lowerInducedRepresentation hG hi hν I I' hζ n hn π χ).representation) := by
  have hiM : Standard.leviTorusHom i ν (rootSet i ν I) ≫ lₛ ≫ pₛ = i := by
    rw [Standard.leviToParabolic_comp, Standard.leviTorusHom_comp]
  have hiL : Standard.leviTorusHom i ν (rootSet i ν I') ≫ lₛ' ≫ pₛ' = i := by
    rw [Standard.leviToParabolic_comp, Standard.leviTorusHom_comp]
  obtain ⟨mS, mT, n0, hn0⟩ := D.exists_normalizerPoint_of_torus i hi _ hiM _ hiL
  set A := rationalPoints.map (lₛ ≫ pₛ) mS with hA_def
  set B := rationalPoints.map (lₛ' ≫ pₛ') mT with hB_def
  have hcoe : ((n0⁻¹ : normalizerPoints i) : rationalPoints G) = (A * z * B⁻¹)⁻¹ := by
    rw [Subgroup.coe_inv, hn0]
  have hcoe' : (((n0⁻¹ : normalizerPoints i) : rationalPoints G))⁻¹ = A * z * B⁻¹ := by
    rw [hcoe, inv_inv]
  -- The standard point images.
  have hPpts : pointImage pₛ = (standardParabolic i ν (rootSet i ν I)).rationalPoints :=
    pointImage_eq_of_isRepresentedBy (Standard.isRepresentedBy_parabolicHom i ν _)
  have hMpts (J : Finset (SimpleRoot i ν)) :
      pointImage (Standard.leviToParabolic i ν (rootSet i ν J) ≫
        Standard.parabolicHom i ν (rootSet i ν J)) =
        (standardLevi i ν (rootSet i ν J)).rationalPoints := by
    rw [Standard.leviToParabolic_comp]
    exact pointImage_eq_of_isRepresentedBy (Standard.isRepresentedBy_leviHom i ν _)
  have hUpts : pointImage (rₛ ≫ pₛ) = (standardUnipotent i ν (rootSet i ν I)).rationalPoints := by
    rw [Standard.unipotentToParabolic_comp]
    exact pointImage_eq_of_isRepresentedBy (Standard.isRepresentedBy_unipotentHom i ν _)
  have hMrange (J : Finset (SimpleRoot i ν)) :
      SubgroupFunctor.range (Standard.leviToParabolic i ν (rootSet i ν J) ≫
        Standard.parabolicHom i ν (rootSet i ν J)) = standardLevi i ν (rootSet i ν J) := by
    rw [Standard.leviToParabolic_comp]
    exact (Standard.isRepresentedBy_leviHom i ν _).2
  have hAmem : A ∈ (standardLevi i ν (rootSet i ν I)).rationalPoints := by
    rw [← hMpts I]
    exact ⟨mS, rfl⟩
  have hBmem : B⁻¹ ∈ (standardLevi i ν (rootSet i ν I')).rationalPoints := by
    rw [← hMpts I']
    exact inv_mem ⟨mT, rfl⟩
  -- `M ⊆ zLz⁻¹` on every test scheme.
  have hz : standardLevi i ν (rootSet i ν I) ≤
      (standardLevi i ν (rootSet i ν I')).comap (G.innerIso z).inv := by
    rw [← hMrange I, ← hMrange I',
      ← MultiplicativeTypeGaloisExactness.range_comp_iso_hom, Category.assoc]
    exact D.range_le_range_innerIso_of_isIso
  -- The conjugated Levi lies in `M_{I'}`.
  have hn : conjugatedLevi i ν (rootSet i ν I) n0⁻¹ ≤ standardLevi i ν (rootSet i ν I') := by
    change (standardLevi i ν (rootSet i ν I)).comap
      (G.innerIso ((n0⁻¹ : normalizerPoints i) : rationalPoints G)).inv ≤ _
    rw [hcoe, innerIso_inv_inv, G.innerIso_mul_hom, G.innerIso_mul_hom,
      SubgroupFunctor.comap_comp, SubgroupFunctor.comap_comp,
      SubgroupFunctor.comap_innerIso_hom_eq_of_mem _ hAmem]
    calc ((standardLevi i ν (rootSet i ν I)).comap (G.innerIso z).hom).comap
          (G.innerIso B⁻¹).hom
        ≤ (((standardLevi i ν (rootSet i ν I')).comap (G.innerIso z).inv).comap
            (G.innerIso z).hom).comap (G.innerIso B⁻¹).hom :=
          SubgroupFunctor.comap_mono (SubgroupFunctor.comap_mono hz)
      _ = standardLevi i ν (rootSet i ν I') := by
          rw [← SubgroupFunctor.comap_comp (G.innerIso z).hom (G.innerIso z).inv, Iso.hom_inv_id, SubgroupFunctor.comap_id,
            SubgroupFunctor.comap_innerIso_hom_eq_of_mem _ hBmem]
  refine ⟨n0⁻¹, hn, ⟨A, levi_pointImage_le pₛ lₛ ⟨mS, rfl⟩, B⁻¹,
    inv_mem (levi_pointImage_le pₛ' lₛ' ⟨mT, rfl⟩), hcoe'⟩, ?_⟩
  -- The dynamic subgroups of the lower cocharacter.
  have hdyn := lowerCocharacter_dynamic i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
    (rootSet_subset i ν I) ζ hζ n0⁻¹
  have hleviHom' : rationalPoints.map (Standard.leviHom i ν (rootSet i ν I')) =
      rationalPoints.map (lₛ' ≫ pₛ') := by
    rw [Standard.leviToParabolic_comp]
  have hPP : ∀ x, x ∈ DynamicOppositeStandardIntertwining.parabolic (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹) ↔
      mT⁻¹ * x * mT ∈ pointImage D.q' := by
    intro x
    change x ∈ (Dynamic.parabolic (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹)).carrier _ ↔ _
    rw [hdyn.1, D.conj_mem_pointImage_q'_iff mS mT x, ← hA_def, ← hB_def, hPpts]
    change x ∈ (((standardParabolic i ν (rootSet i ν I)).comap
      (G.innerIso ((n0⁻¹ : normalizerPoints i) : rationalPoints G)).inv).comap
        (Standard.leviHom i ν (rootSet i ν I'))).rationalPoints ↔ _
    rw [mem_comap_comap_innerIso_inv_iff, hcoe', hcoe, hleviHom']
  have hMM : ∀ x, x ∈ DynamicOppositeStandardIntertwining.levi (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹) ↔
      mT⁻¹ * x * mT ∈ pointImage (D.lQ' ≫ D.q') := by
    intro x
    change x ∈ (Dynamic.centralizer (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹)).carrier _ ↔ _
    rw [hdyn.2.1, D.conj_mem_pointImage_lQ'_iff mS mT x, ← hA_def, ← hB_def, hMpts I]
    change x ∈ (((standardLevi i ν (rootSet i ν I)).comap
      (G.innerIso ((n0⁻¹ : normalizerPoints i) : rationalPoints G)).inv).comap
        (Standard.leviHom i ν (rootSet i ν I'))).rationalPoints ↔ _
    rw [mem_comap_comap_innerIso_inv_iff, hcoe', hcoe, hleviHom']
  have hUU : ∀ x, x ∈ DynamicOppositeStandardIntertwining.radical (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹) ↔
      mT⁻¹ * x * mT ∈ pointImage (D.rQ' ≫ D.q') := by
    intro x
    change x ∈ (Dynamic.unipotent (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹)).carrier _ ↔ _
    rw [hdyn.2.2, D.conj_mem_pointImage_rQ'_iff mS mT x, ← hA_def, ← hB_def, hUpts]
    change x ∈ (((standardUnipotent i ν (rootSet i ν I)).comap
      (G.innerIso ((n0⁻¹ : normalizerPoints i) : rationalPoints G)).inv).comap
        (Standard.leviHom i ν (rootSet i ν I'))).rationalPoints ↔ _
    rw [mem_comap_comap_innerIso_inv_iff, hcoe', hcoe, hleviHom']
  -- The intertwiner `(π ⊗ χ)(mS)`.
  let eM := leviRationalPointHomeomorph i ν I
  let eₛ := lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
    (rootSet_subset i ν I) ζ hζ n0⁻¹ hn
  have hab : ∀ x, eₛ.symm.toMonoidHom x =
      eM mS * (eM.toMonoidHom.comp (D.conjugatedLeviHom mT hMM)) x * (eM mS)⁻¹ := by
    intro x
    apply Subtype.ext
    change ((eₛ.symm x : 𝐌) : rationalPoints G) =
      (eM mS : rationalPoints G) * (eM (D.conjugatedLeviHom mT hMM x) : rationalPoints G) *
        (eM mS : rationalPoints G)⁻¹
    rw [lowerLeviConjugation_symm_coe, leviRationalPointHomeomorph_apply_coe,
      leviRationalPointHomeomorph_apply_coe, ← Standard.leviToParabolic_comp i ν (rootSet i ν I),
      D.map_conjugatedLeviHom, ← hA_def, hleviHom', hcoe', hcoe]
    simp only [map_mul, map_inv, ← hB_def, mul_inv_rev, inv_inv, mul_assoc]
  let E := Representation.equivCompOfConj (twistRep χ).val.obj.representation (eM mS) hab
  exact D.nonempty_pieceFunctor_equiv_of_isIso
    (SmoothRep.pullback eM (twistRep χ).val.obj) mT
    (decomposition (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹))
    (radical_isClosed (lowerCocharacter i ν (rootSet i ν I') ζ n0⁻¹)) hPP hMM hUU
    (lowerTwistedRepresentation hG hi hν I I' hζ n0⁻¹ hn π χ) E

end Langlands.HarishChandraSchwartz.WeakExpansion

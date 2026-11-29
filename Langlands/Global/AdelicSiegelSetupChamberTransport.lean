import Langlands.Global.AdelicIwasawaHeight
import Langlands.Global.AdelicSiegelReductionStatement
import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Derived.IsomorphismFunctoriality
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof
import Langlands.GroupScheme.Rational.MinimalParabolicSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Rational conjugation and root transport for algebraic Siegel setups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global.AdelicSiegelFactors

open Langlands.GroupScheme PositiveRealTorus

section Algebraic

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  {ν : cocharacterLattice T} {ν' : cocharacterLattice T'}
  {T₀ T₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {j : T₀ ⟶ T} {j' : T₀' ⟶ T'}

/-- One rational point conjugates the minimal parabolic and the maximal split torus in it,
with commuting squares for both supplied inclusions. -/
theorem exists_siegelParabolicTorusConjugacy (hG : IsConnectedReductive G)
    (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j') :
    ∃ (q : rationalPoints G)
      (eP : Standard.parabolicScheme i ν ∅ ≅ Standard.parabolicScheme i' ν' ∅)
      (e : T ≅ T'),
      Standard.parabolicHom i ν ∅ ≫ (G.innerIso q).hom =
        eP.hom ≫ Standard.parabolicHom i' ν' ∅ ∧
      torusToStandardParabolic F G T i ν ≫ eP.hom =
        CommGroupScheme.groupHom e.hom ≫ torusToStandardParabolic F G T' i' ν' := by
  let P := Standard.parabolicScheme i ν ∅
  let P' := Standard.parabolicScheme i' ν' ∅
  let p : P ⟶ G := Standard.parabolicHom i ν ∅
  let p' : P' ⟶ G := Standard.parabolicHom i' ν' ∅
  let f : T.toGrp ⟶ P := torusToStandardParabolic F G T i ν
  let f' : T'.toGrp ⟶ P' := torusToStandardParabolic F G T' i' ν'
  have hf : f ≫ p = i := torusToStandardParabolic_comp F G T i ν
  have hf' : f' ≫ p' = i' := torusToStandardParabolic_comp F G T' i' ν'
  have hmin : IsMinimalParabolicSubgroup p := h.2.2.1
  have hmin' : IsMinimalParabolicSubgroup p' := h'.2.2.1
  obtain ⟨q₁, eP, hP⟩ := minimalParabolicConjugacy F G hG P P' p p' hmin hmin'
  have hfactor : (f ≫ eP.hom) ≫ p' = i ≫ (G.innerIso q₁).hom := by
    rw [Category.assoc, ← hP, ← Category.assoc, hf]
  obtain ⟨q₂, eT, hT⟩ := minimalParabolicSplitTorusConjugacy F G hG P' p' hmin' T T'
    (i ≫ (G.innerIso q₁).hom) i' (h.1.comp_iso (G.innerIso q₁)) h'.1
    (f ≫ eP.hom) f' hfactor hf'
  refine ⟨rationalPoints.map p' q₂ * q₁, eP ≪≫ P'.innerIso q₂,
    CommGroupScheme.isoOfGroupIso eT, ?_, ?_⟩
  · change p ≫ (G.innerIso (q₂ ≫ p'.hom.hom * q₁)).hom =
      (eP.hom ≫ (P'.innerIso q₂).hom) ≫ p'
    rw [innerIso_mul_hom, ← Category.assoc, hP, Category.assoc, ← innerIso_hom_comp,
      Category.assoc]
  · simpa only [Iso.trans_hom, Category.assoc, CommGroupScheme.isoOfGroupIso,
      CommGroupScheme.groupHom, toMul_ofMul] using hT

/-- In the torus square of a conjugated minimal parabolic, the character congruence identifies
its positive ambient roots for the original cocharacters of the two setups. -/
theorem siegelPositiveRoots_image (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j')
    (eP : Standard.parabolicScheme i ν ∅ ≅ Standard.parabolicScheme i' ν' ∅)
    (e : T ≅ T')
    (he : torusToStandardParabolic F G T i ν ≫ eP.hom =
      CommGroupScheme.groupHom e.hom ≫ torusToStandardParabolic F G T' i' ν') :
    characterLattice.congr e '' positiveRelativeRoots i ν = positiveRelativeRoots i' ν' := by
  let := (Standard.isClosedSubgroup_parabolicHom i ν ∅).isAffineHom
  let := (Standard.isClosedSubgroup_parabolicHom i' ν' ∅).isAffineHom
  rw [← h.2.2.2.2.2.2.1, ← h'.2.2.2.2.2.2.1]
  exact relativeRoots_image_of_transport e eP he

/-- The same character congruence preserves and reflects the simple roots, by indecomposability
in the transported positive root sets. -/
theorem siegelSimpleRoots_mem_iff (e : T ≅ T')
    (he : characterLattice.congr e '' positiveRelativeRoots i ν = positiveRelativeRoots i' ν')
    (β : characterLattice T) :
    characterLattice.congr e β ∈ simpleRelativeRoots i' ν' ↔ β ∈ simpleRelativeRoots i ν := by
  let c := characterLattice.congr e
  have hpos (α : characterLattice T) : c α ∈ positiveRelativeRoots i' ν' ↔
      α ∈ positiveRelativeRoots i ν := by
    rw [← he]
    exact c.injective.mem_set_image
  change (c β ∈ positiveRelativeRoots i' ν' ∧ ¬ ∃ b ∈ positiveRelativeRoots i' ν',
      ∃ d ∈ positiveRelativeRoots i' ν', c β = b + d) ↔
    (β ∈ positiveRelativeRoots i ν ∧ ¬ ∃ b ∈ positiveRelativeRoots i ν,
      ∃ d ∈ positiveRelativeRoots i ν, β = b + d)
  refine and_congr (hpos β) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨b, hb, d, hd, hsum⟩
    obtain ⟨b, rfl⟩ := c.surjective b
    obtain ⟨d, rfl⟩ := c.surjective d
    exact ⟨b, (hpos b).mp hb, d, (hpos d).mp hd, c.injective (by simpa only [map_add] using hsum)⟩
  · rintro ⟨b, hb, d, hd, rfl⟩
    exact ⟨c b, (hpos b).mpr hb, c d, (hpos d).mpr hd, map_add c b d⟩

/-- The maximal split tori of the derived group in the two setups correspond under an ambient
isomorphism that carries one maximal split torus of the ambient group to the other. -/
theorem exists_siegelDerivedTorusIso (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j') (f : G ≅ G) (e : T ≅ T')
    (he : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i') :
    ∃ e₀ : T₀ ≅ T₀', j ≫ e.hom = e₀.hom ≫ j' := by
  obtain ⟨D, d, s, hd, hs, hsd⟩ := h.2.2.2.2.2.2.2.1
  obtain ⟨D', d', s', hd', hs', hsd'⟩ := h'.2.2.2.2.2.2.2.1
  let : IsAffineHom D'.X.hom := hd'.1.isAffineHom
  let : Mono d'.hom.hom := hd'.isRepresentedBy.1
  let b := s ≫ (hd.mapIso hd' f).hom
  have hb : IsMaximalSplitTorus b := hs.comp_iso (hd.mapIso hd' f)
  have hbd : b ≫ d' = CommGroupScheme.groupHom (j ≫ e.hom) ≫ i' := by
    rw [Category.assoc, hd.mapIso_hom_comp, ← Category.assoc, hsd, Category.assoc, he,
      ← Category.assoc]
    rfl
  have hcomm (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T₀.X)
      (y : U ⟶ T₀'.X) : Commute (x ≫ b.hom.hom) (y ≫ s'.hom.hom) := by
    have hx : (x ≫ b.hom.hom) ≫ d'.hom.hom =
        (x ≫ (CommGroupScheme.groupHom (j ≫ e.hom)).hom.hom) ≫ i'.hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, hbd, Grp.comp_hom_hom, ← Category.assoc]
    have hy : (y ≫ s'.hom.hom) ≫ d'.hom.hom =
        (y ≫ (CommGroupScheme.groupHom j').hom.hom) ≫ i'.hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, hsd', Grp.comp_hom_hom, ← Category.assoc]
    apply (cancel_mono d'.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, hx, hy, ← MonObj.mul_comp, ← MonObj.mul_comp]
    exact congrArg (fun z => z ≫ i'.hom.hom) (mul_comm _ _)
  obtain ⟨g, hg⟩ := hs'.exists_factor_of_commute hb.1.1 b hcomm
  let : IsIso g := hb.2 T₀' s' hs'.1 g hg
  refine ⟨CommGroupScheme.isoOfGroupIso (asIso g), ?_⟩
  apply CommGroupScheme.hom_ext_points
  intro U x
  let : Mono i'.hom.hom := IsClosedSubgroup.mono_overHom h'.1.1.2
  apply (cancel_mono i'.hom.hom).mp
  have hcomp : CommGroupScheme.groupHom (j ≫ e.hom) ≫ i' = (g ≫ (s' ≫ d')) := by
    rw [← hbd, ← hg, Category.assoc]
  rw [comp_groupHom_comp x (CommGroupScheme.isoOfGroupIso (asIso g)).hom j']
  simpa only [Grp.comp_hom_hom, Category.assoc, hsd', CommGroupScheme.isoOfGroupIso,
    CommGroupScheme.groupHom, toMul_ofMul, asIso_hom] using
    congrArg (fun p => x ≫ p.hom.hom) hcomp

end Algebraic

section Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  {ν : cocharacterLattice T} {ν' : cocharacterLattice T'}
  {T₀ T₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {j : T₀ ⟶ T} {j' : T₀' ⟶ T'}

/-- Map a positive point along a homomorphism of the underlying tori. -/
def siegelPositivePointMap (e₀ : T₀ ⟶ T₀') (a : intrinsicSubgroup F T₀) :
    intrinsicSubgroup F T₀' :=
  ⟨pointMap F T₀.toGrp T₀'.toGrp (Adeles F) (CommGroupScheme.groupHom e₀) a,
    map_intrinsicSubgroup_le F T₀ T₀' e₀ ⟨a, a.property, rfl⟩⟩

/-- The norms of corresponding restricted characters agree at the transported positive point. -/
theorem siegelNormCharacter_transport (e : T ≅ T') (e₀ : T₀ ≅ T₀')
    (hj : j ≫ e.hom = e₀.hom ≫ j') (a : intrinsicSubgroup F T₀)
    (β : characterLattice T) :
    normCharacter F T₀' (j' ≫ characterLattice.congr e β) (siegelPositivePointMap e₀.hom a) =
      normCharacter F T₀ (j ≫ β) a := by
  change normCharacter F T₀' (j' ≫ characterLattice.congr e β)
      (pointMap F T₀.toGrp T₀'.toGrp (Adeles F) (CommGroupScheme.groupHom e₀.hom) a) = _
  rw [← normCharacter_pullback F T₀ T₀', characterLattice.congr_apply, ← Category.assoc, ← hj,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- A torus square transporting the positive root set carries the weak chamber at the same
threshold to the weak chamber of the second setup. -/
theorem siegelPositivePointMap_mem_chamber (e : T ≅ T') (e₀ : T₀ ≅ T₀')
    (hj : j ≫ e.hom = e₀.hom ≫ j')
    (he : characterLattice.congr e '' positiveRelativeRoots i ν = positiveRelativeRoots i' ν')
    (t : ℝ≥0ˣ) (a : intrinsicSubgroup F T₀)
    (ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν t) :
    siegelPositivePointMap e₀.hom a ∈ weakSimpleRootChamber F T₀' T' j' G i' ν' t := by
  intro β' hβ'
  obtain ⟨β, rfl⟩ := (characterLattice.congr e).surjective β'
  rw [siegelNormCharacter_transport e e₀ hj]
  exact ha β ((siegelSimpleRoots_mem_iff e he β).mp hβ')

/-- The Siegel modulus is invariant under transport of the positive coordinate and the
corresponding ambient and acting Lie groups. -/
theorem siegelModulus_transport [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (f : G ≅ G) (e : T ≅ T') (e₀ : T₀ ≅ T₀')
    (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i')
    (hj : j ≫ e.hom = e₀.hom ≫ j')
    (he : characterLattice.congr e '' positiveRelativeRoots i ν = positiveRelativeRoots i' ν')
    (a : intrinsicSubgroup F T₀) :
    siegelModulus F G T' i' ν' T₀' j' (siegelPositivePointMap e₀.hom a) =
      siegelModulus F G T i ν T₀ j a := by
  symm
  unfold siegelModulus
  refine finprod_mem_eq_of_bijOn (characterLattice.congr e) ?_ fun β _ => ?_
  · exact ⟨fun β hβ => he ▸ ⟨β, hβ, rfl⟩, (characterLattice.congr e).injective.injOn,
      fun β' hβ' => he.symm ▸ hβ'⟩
  · rw [siegelNormCharacter_transport e e₀ hj, (weightSpaceTransportEquiv e f h β).finrank_eq]

/-- The same rational conjugation carries the minimal parabolic, the maximal split torus,
and the adelic positive coordinates. The latter retain their chamber threshold and modulus. -/
theorem exists_siegelSetupChamberTransport [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (h : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (h' : IsSiegelAlgebraicSetup F G T' i' ν' T₀' j') (t : ℝ≥0ˣ) :
    ∃ (q : rationalPoints G)
      (eP : Standard.parabolicScheme i ν ∅ ≅ Standard.parabolicScheme i' ν' ∅)
      (e : T ≅ T') (e₀ : T₀ ≅ T₀'),
      Standard.parabolicHom i ν ∅ ≫ (G.innerIso q).hom =
        eP.hom ≫ Standard.parabolicHom i' ν' ∅ ∧
      i ≫ (G.innerIso q).hom = CommGroupScheme.groupHom e.hom ≫ i' ∧
      ∀ a ∈ weakSimpleRootChamber F T₀ T j G i ν t,
        let a' := siegelPositivePointMap e₀.hom a
        a' ∈ weakSimpleRootChamber F T₀' T' j' G i' ν' t ∧
        AdelicGroupPoints.map F G G (G.innerIso q).hom (positiveMap F G T i T₀ j a) =
          positiveMap F G T' i' T₀' j' a' ∧
        siegelModulus F G T' i' ν' T₀' j' a' = siegelModulus F G T i ν T₀ j a := by
  obtain ⟨q, eP, e, hp, he⟩ := exists_siegelParabolicTorusConjugacy hG h h'
  have hi : i ≫ (G.innerIso q).hom = CommGroupScheme.groupHom e.hom ≫ i' := by
    rw [← torusToStandardParabolic_comp F G T i ν, Category.assoc, hp, ← Category.assoc, he,
      Category.assoc, torusToStandardParabolic_comp]
  obtain ⟨e₀, hj⟩ := exists_siegelDerivedTorusIso h h' (G.innerIso q) e hi
  have hpos := siegelPositiveRoots_image h h' eP e he
  have haMap : (CommGroupScheme.groupHom j ≫ i) ≫ (G.innerIso q).hom =
      CommGroupScheme.groupHom e₀.hom ≫ (CommGroupScheme.groupHom j' ≫ i') := by
    rw [Category.assoc, hi, ← Category.assoc]
    change CommGroupScheme.groupHom (j ≫ e.hom) ≫ i' = _
    rw [hj]
    exact Category.assoc _ _ _
  refine ⟨q, eP, e, e₀, hp, hi, fun a ha => ⟨
    siegelPositivePointMap_mem_chamber e e₀ hj hpos t a ha, ?_,
    siegelModulus_transport (G.innerIso q) e e₀ hi hj hpos a⟩⟩
  change AdelicGroupPoints.map F G G (G.innerIso q).hom
      (AdelicGroupPoints.map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ i) (a : _)) =
    AdelicGroupPoints.map F T₀'.toGrp G (CommGroupScheme.groupHom j' ≫ i')
      (AdelicGroupPoints.map F T₀.toGrp T₀'.toGrp (CommGroupScheme.groupHom e₀.hom) (a : _))
  rw [← AdelicGroupPoints.map_comp_apply_of_hom, ← AdelicGroupPoints.map_comp_apply_of_hom,
    haMap]

end Adelic

end Langlands.Global.AdelicSiegelFactors

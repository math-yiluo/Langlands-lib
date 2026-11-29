import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinFamilySourceRange
import Langlands.Global.AdelicIntertwiningLeftInvariance
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicNestedLeviEisensteinRestriction
import Langlands.Global.AdelicNestedLeviIwasawaCompact
import Langlands.Global.CuspidalTestExpansion.FullPiece

/-! # Full-source Bruhat summands as intrinsic Levi Eisenstein series -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ Q : StandardIndex F G fam.i fam.ν, IsIwasawaCompact (fam.p Q) K)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Γ" I => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)
local notation "hKmin" => hK (StandardParabolicFamily.indexOfSimpleRoots fam ∅)
local notation "hKI" => hK I

attribute [local instance] isClosedImmersion_p closedU

set_option maxHeartbeats 1700000 in
private theorem fullSource_piece_twist {I₁ L : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ L n) (hs : I₁ = I)
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (hI : IsIwasawaCompact (fam.p I) K) (hL : IsIwasawaCompact (fam.p L) K)
    (φ : Fun) (hφ : IsLeftInvariantUnder F G (Γ I) φ) :
    ∃ (c : fam.M L ⟶ fam.M I) (π : fam.P L ⟶ fam.M L),
      fam.l L ≫ π = 𝟙 (fam.M L) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) n.val c ∧
      ∀ lam : ComplexCharacterParameter F (fam.P I),
        let f := hI.intertwiningOperator hL (fam.iU I) (fam.l I) (fam.iU L) c π n.val φ lam
        IsLeftInvariantUnder F G (Γ L) f ∧
        hK₁.intertwiningIntegral (fam.iU I₁) (fam.iU L ≫ pc.target.inclusion ≫ fam.p J) n.val
          (subgroupConstantTerm F (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I) φ)
          (parameterRestrict pc.source.inclusion lam) =
        hL.parameterTwist f (weylParameter (fam.l I) c π lam) := by
  subst I₁
  have hp : pc.source.inclusion ≫ fam.p I = fam.p I := pc.source.inclusion_comp
  have hinc : pc.source.inclusion = 𝟙 (fam.P I) := by
    apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
    simpa only [Category.id_comp] using hp
  have hjU : fam.iU I ≫ pc.source.inclusion ≫ fam.p I = fam.iU I ≫ fam.p I := by rw [hp]
  have hjV : fam.iU L ≫ pc.target.inclusion ≫ fam.p J = fam.iU L ≫ fam.p L := by
    rw [pc.target.inclusion_comp]
  let : IsClosedImmersion (fam.iU I ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left := by
    rw [hjU]
    infer_instance
  let : IsClosedImmersion (fam.iU L ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left := by
    rw [hjV]
    infer_instance
  have hCT : subgroupConstantTerm F (fam.iU I ≫ pc.source.inclusion ≫ fam.p I) φ = φ :=
    (subgroupConstantTerm_congr_hom hjU φ).trans
      (fam.constantTerm_eq_self_of_unipotent_invariant I fun x hx => hφ x (Subgroup.mem_sup_left hx))
  let s := (fam.standardNestedLeviParabolic L L le_rfl).some
  let π := s.projection
  refine ⟨pc.conjugation, π, s.section_projection, pc.weylLevi, fun lam => ⟨?_, ?_⟩⟩
  · exact hI.intertwiningOperator_leftInvariant (fam.iU I) (fam.iU L) π hL
      (fam.isUnipotentRadical I) (fam.isUnipotentRadical L) hφ lam pc.weylLevi
      (fam.isCompatible I).levi
  · have hparam : parameterRestrict pc.source.inclusion lam = lam := by
      rw [hinc, parameterRestrict_id]
      rfl
    rw [hCT, hparam, (intertwining_congr_hom hp hjV hK₁ hI (fam.iU I) n.val φ lam).1]
    exact fam.intertwiningIntegral_eq_parameterTwist hI hL pc.conjugation π n.val φ lam

/-- A full-source intertwining integral is the twist of the normalized operator to the
intersection parabolic, with the original inducing form as input. -/
theorem fullSourceIntertwiningValue_eq_twist (w : b.FullSourceIndex) (φ : Fun)
    (hφ : IsLeftInvariantUnder F G (Γ I) φ) :
    let L := b.targetIndex w.val
    let hKL := hK L
    ∃ (c : fam.M L ⟶ fam.M I) (π : fam.P L ⟶ fam.M L),
      fam.l L ≫ π = 𝟙 (fam.M L) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) (b.lift w.val).val c ∧
      ∀ lam : ComplexCharacterParameter F (fam.P I),
        let f := (hKI).intertwiningOperator hKL (fam.iU I) (fam.l I) (fam.iU L) c π
          (b.lift w.val).val φ lam
        IsLeftInvariantUnder F G (Γ L) f ∧
        b.intertwiningValue hKmin w.val φ lam = hKL.parameterTwist f (weylParameter (fam.l I) c π lam) :=
  fullSource_piece_twist (b.piece w.val) w.property (b.sourceIwasawa hKmin w.val) hKI
    (hK (b.targetIndex w.val)) φ hφ

/-- A full-source summand restricts to an actual Eisenstein series inside the target Levi.
Its inducing function is the restriction of the normalized intertwining operator to the
Levi and the fixed right compact translate. -/
def FullSourceBruhatLeviRestrictionStatement : Prop :=
  (∀ Q, IsMaximalCompactSubgroup F (fam.M Q)
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
  ∀ (w : b.FullSourceIndex) (φ : Fun), IsLeftInvariantUnder F G (Γ I) φ →
    let L := b.targetIndex w.val
    let t := (b.piece w.val).target
    let leviMap := map F (fam.M J) G (fam.l J ≫ fam.p J)
    let KM := K.comap leviMap.toMonoidHom
    let hKL := hK L
    haveI : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
    haveI : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
    ∃ (hKM : IsIwasawaCompact t.p KM) (c : fam.M L ⟶ fam.M I) (π : fam.P L ⟶ fam.M L)
      (j : t.P ⟶ fam.P L),
      fam.l L ≫ π = 𝟙 (fam.M L) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) (b.lift w.val).val c ∧
      j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J ∧
      (L < J → SubgroupFunctor.range t.p ≠ ⊤) ∧
      ∀ (lam : ComplexCharacterParameter F (fam.P I)) (k : K) (m : AdelicGroupPoints F (fam.M J)),
        let f := (hKI).intertwiningOperator hKL (fam.iU I) (fam.l I) (fam.iU L) c π
          (b.lift w.val).val φ lam
        b.summand hKmin w.val φ lam (leviMap m * k.val) =
          hKM.eisensteinSeries (fun x => f (leviMap x * k.val))
          (parameterRestrict j (weylParameter (fam.l I) c π lam)) m

set_option maxHeartbeats 1600000 in
theorem fullSourceBruhatLeviRestriction : b.FullSourceBruhatLeviRestrictionStatement hK := by
  intro hMax w φ hφ L t leviMap KM hKL
  let : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
  let : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
  let hKM := t.nestedLeviIwasawaCompact K hKL (hMax J)
  obtain ⟨c, π, hπ, hConj, hTwist⟩ := b.fullSourceIntertwiningValue_eq_twist hK w φ hφ
  obtain ⟨j, hj⟩ := t.exists_innerParabolicFactor
  refine ⟨hKM, c, π, j, hπ, hConj, hj, t.proper, fun lam k m => ?_⟩
  obtain ⟨hInv, he⟩ := hTwist lam
  let f := (hKI).intertwiningOperator hKL (fam.iU I) (fam.l I) (fam.iU L) c π
    (b.lift w.val).val φ lam
  let eta := weylParameter (fam.l I) c π lam
  change t.relativeEisensteinSeries (b.intertwiningValue hKmin w.val φ lam) (leviMap m * k.val) =
    hKM.eisensteinSeries (fun x => f (leviMap x * k.val)) (parameterRestrict j eta) m
  rw [he]
  exact t.relativeEisensteinLeviRestriction hKL hKM j hj le_rfl f hInv eta k m

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

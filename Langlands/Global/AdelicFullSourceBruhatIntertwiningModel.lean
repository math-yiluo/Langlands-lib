import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.CuspidalTestExpansion.FullPiece

/-! # The normalized intertwiner in a full-source Bruhat summand -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)
local notation "Quot[" J "]" => parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)

attribute [local instance] isClosedImmersion_p closedU

set_option maxHeartbeats 2700000 in
private theorem fullSourcePieceIntertwiningModel {I Q I₁ J : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I Q I₁ J n) (hs : I₁ = I)
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (hI : IsIwasawaCompact (fam.p I) K) (hJ : IsIwasawaCompact (fam.p J) K)
    [IsClosedImmersion (fam.iU J ≫ pc.target.inclusion ≫ fam.p Q).hom.hom.left] :
    let π := ((fam.standardNestedLeviParabolic J J le_rfl).some).projection
    ∃ (c : fam.M J ⟶ fam.M I) (e : Param[I] ≃ₗ[ℂ] Param[J]),
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c ∧
      e.toLinearMap = (weylParameter (fam.l I₁) pc.conjugation π).comp
        (parameterRestrict pc.source.inclusion) ∧
      (∀ mu : RealCharacterParameter F (fam.P I),
        e (imaginaryParameter F (fam.P I) mu) ∈ range (imaginaryParameter F (fam.P J))) ∧
      ∀ φ : A → ℂ, IsLeftInvariantUnder F G Quot[I] φ →
        ∀ lam : Param[I],
          hK₁.intertwiningIntegral (fam.iU I₁) (fam.iU J ≫ pc.target.inclusion ≫ fam.p Q)
            n.val (subgroupConstantTerm F (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I) φ)
            (parameterRestrict pc.source.inclusion lam) =
          hJ.parameterTwist (hI.intertwiningOperator hJ (fam.iU I) (fam.l I)
            (fam.iU J) c π n.val φ lam) (e lam) := by
  subst I₁
  intro π
  let c := pc.conjugation
  have hπ : fam.l J ≫ π = 𝟙 (fam.M J) :=
    ((fam.standardNestedLeviParabolic J J le_rfl).some).section_projection
  let : IsIso c := pc.weylLevi.isIso
  obtain ⟨e, he⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l J)
    (fam.isCompatible I).levi (fam.isCompatible J).levi c π hπ
  have hp : pc.source.inclusion ≫ fam.p I = fam.p I := pc.source.inclusion_comp
  have hinc : pc.source.inclusion = 𝟙 (fam.P I) := by
    apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
    simpa only [Category.id_comp] using hp
  refine ⟨c, e, pc.weylLevi, ?_, ?_, ?_⟩
  · rw [hinc, parameterRestrict_id, LinearMap.comp_id]
    exact he
  · intro mu
    change e.toLinearMap (imaginaryParameter F (fam.P I) mu) ∈ _
    rw [he, weylParameter_imaginaryParameter]
    exact mem_range_self _
  · intro φ hφ lam
    have ht : fam.iU J ≫ pc.target.inclusion ≫ fam.p Q = fam.iU J ≫ fam.p J := by
      rw [pc.target.inclusion_comp]
    have hC : subgroupConstantTerm F (fam.iU I ≫ pc.source.inclusion ≫ fam.p I) φ = φ :=
      (subgroupConstantTerm_congr_hom (by rw [hp]) φ).trans
        (fam.constantTerm_eq_self_of_unipotent_invariant I
          (fun x hx => hφ x (Subgroup.mem_sup_left hx)))
    have hParam : parameterRestrict pc.source.inclusion lam = lam := by
      rw [hinc, parameterRestrict_id]
      rfl
    rw [hC, hParam]
    have hInt := (intertwining_congr_hom hp ht hK₁ hI (fam.iU I) n.val φ lam).1
    change hK₁.intertwiningIntegral (fam.iU I) (fam.iU J ≫ pc.target.inclusion ≫ fam.p Q)
      n.val φ lam = _
    rw [hInt]
    funext g
    have hE : e lam = weylParameter (fam.l I) c π lam := LinearMap.congr_fun he lam
    rw [hE]
    simp only [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.intertwiningOperator]
    rw [mul_right_comm, hJ.heightPower_neg_mul, one_mul]

namespace StandardBruhatConstantTermData

variable {fam}

set_option maxHeartbeats 2150000 in
/-- The actual full-source Bruhat integrals are twists of normalized intertwining operators.
The twist parameter is a linear equivalence of the full parameter spaces and preserves
imaginary parameters. -/
def FullSourceBruhatIntertwiningModelStatement {I Q : Idx} (b : fam.StandardBruhatConstantTermData I Q)
    (w : b.FullSourceIndex)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hI : IsIwasawaCompact (fam.p I) K)
    (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K) : Prop :=
  let J := b.targetIndex w.val
  let π := b.targetLeviRetraction w.val
  ∃ (c : fam.M J ⟶ fam.M I) (e : Param[I] ≃ₗ[ℂ] Param[J]),
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (b.lift w.val).val c ∧
    e.toLinearMap = b.transportedParameter w.val ∧
    (∀ mu : RealCharacterParameter F (fam.P I),
      e (imaginaryParameter F (fam.P I) mu) ∈ range (imaginaryParameter F (fam.P J))) ∧
    ∀ φ : A → ℂ, IsLeftInvariantUnder F G Quot[I] φ →
      ∀ lam : Param[I], b.intertwiningValue hKmin w.val φ lam =
        hJ.parameterTwist (hI.intertwiningOperator hJ (fam.iU I) (fam.l I)
          (fam.iU J) c π (b.lift w.val).val φ lam) (e lam)

set_option maxHeartbeats 2200000 in
theorem fullSourceBruhatIntertwiningModel {I Q : Idx} (b : fam.StandardBruhatConstantTermData I Q)
    (w : b.FullSourceIndex) (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hI : IsIwasawaCompact (fam.p I) K)
    (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K) :
    b.FullSourceBruhatIntertwiningModelStatement w hKmin hI hJ :=
  fullSourcePieceIntertwiningModel fam (b.piece w.val) w.property (b.sourceIwasawa hKmin w.val) hI hJ

end StandardBruhatConstantTermData

end Langlands.Global.StandardParabolicFamily

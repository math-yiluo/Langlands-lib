import Langlands.Global.AdelicFullSourceBruhatCovariance
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicIntertwiningIdentity

/-! # Bruhat pieces with full source and target Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I J)

local notation "Weyl" => relativeWeylGroup fam.i
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Γ" I => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)

attribute [local instance] isClosedImmersion_p closedU

omit [NumberField F] in
/-- A target intersection is full exactly when the inverse Weyl element maps its simple roots
into the source simple roots. -/
theorem targetIndex_eq_iff (w : b.Index) :
    b.targetIndex w = J ↔
      ∀ α ∈ J.val, schemeWeylCharacterAction fam.i w.val⁻¹ α ∈ I.val := by
  let reverse : StandardBruhatConstantTermData fam J I :=
    ⟨b.matrix, b.system, b.realizes, fun v => (QuotientGroup.mk_surjective v.val).choose,
      fun v => (QuotientGroup.mk_surjective v.val).choose_spec⟩
  let v : reverse.Index := ⟨w.val⁻¹, isMinimal_inv b.system w.property⟩
  exact reverse.sourceIndex_eq_iff v

/-- The full source pieces whose target intersection is also full. -/
abbrev EqualLeviIndex := {w : b.FullSourceIndex // b.targetIndex w.val = J}

instance : Fintype b.EqualLeviIndex := Fintype.ofFinite _

omit [NumberField F] in
/-- Both intersection parabolics are full exactly when the two sets of Levi simple roots
are matched by the Weyl element. -/
theorem fullEndpoints_iff (w : b.Index) :
    b.sourceIndex w = I ∧ b.targetIndex w = J ↔
      schemeWeylCharacterAction fam.i w.val⁻¹ '' J.val = I.val := by
  have hLeft (α) : schemeWeylCharacterAction fam.i w.val⁻¹
      (schemeWeylCharacterAction fam.i w.val α) = α := by
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hRight (α) : schemeWeylCharacterAction fam.i w.val
      (schemeWeylCharacterAction fam.i w.val⁻¹ α) = α := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [b.sourceIndex_eq_iff w, b.targetIndex_eq_iff w]
  constructor
  · rintro ⟨hs, ht⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨α, hα, rfl⟩
      exact ht α hα
    · intro α hα
      exact ⟨_, hs α hα, hLeft α⟩
  · intro h
    constructor
    · intro α hα
      obtain ⟨β, hβ, he⟩ := show α ∈ schemeWeylCharacterAction fam.i w.val⁻¹ '' J.val by
        rw [h]
        exact hα
      rwa [← he, hRight]
    · intro β hβ
      rw [← h]
      exact ⟨β, hβ, rfl⟩

omit [NumberField F] in
/-- The equal Levi index is among the full source pieces. Each other full source piece has
strictly smaller target intersection. -/
theorem targetIndex_lt_of_not_equal (w : b.FullSourceIndex) (hn : b.targetIndex w.val ≠ J) :
    b.targetIndex w.val < J := lt_of_le_of_ne (b.targetIndex_le w.val) hn

/-- These representatives have the same Weyl classes and lift the identity class to the
identity rational point. -/
def withIdentityLift : StandardBruhatConstantTermData fam I J := by
  classical
  refine ⟨b.matrix, b.system, b.realizes, fun w => if w.val = 1 then 1 else b.lift w, ?_⟩
  intro w
  by_cases hw : w.val = 1
  · rw [ite_eq_left hw, hw, QuotientGroup.mk_one]
  · rw [ite_eq_right hw, b.lift_spec]

omit [NumberField F] in
@[simp] theorem withIdentityLift_lift_of_eq_one (w : b.withIdentityLift.Index)
    (hw : w.val = 1) : b.withIdentityLift.lift w = 1 := by
  classical
  exact ite_eq_left hw

/-- The identity class belongs to the pieces with full source and target for a parabolic
paired with itself. -/
def identityIndex (b : StandardBruhatConstantTermData fam I I) : b.EqualLeviIndex := by
  let w : b.Index := ⟨1, isMinimal_one b.system _ _⟩
  have h := (b.fullEndpoints_iff w).mpr (by
    change schemeWeylCharacterAction fam.i (1 : Weyl)⁻¹ '' I.val = I.val
    rw [inv_one, map_one]
    exact Set.image_id _)
  exact ⟨⟨w, h.1⟩, h.2⟩

omit [NumberField F] in
@[simp] theorem identityIndex_val (b : StandardBruhatConstantTermData fam I I) :
    b.identityIndex.val.val.val = 1 := rfl

omit [NumberField F] in
/-- The identity Weyl class occurs once among the equal-Levi pieces at the same parabolic. -/
theorem eq_identityIndex (b : StandardBruhatConstantTermData fam I I) (w : b.EqualLeviIndex)
    (hw : w.val.val.val = 1) : w = b.identityIndex :=
  Subtype.ext (Subtype.ext (Subtype.ext hw))

set_option maxHeartbeats 1700000 in
private theorem equalLevi_piece_summand {I₁ J₁ : StandardIndex F G fam.i fam.ν}
    {n : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J₁ n)
    (hs : I₁ = I) (ht : J₁ = J) {K : Subgroup (AdelicGroupPoints F G)}
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (hKI : IsIwasawaCompact (fam.p I) K) (hKJ : IsIwasawaCompact (fam.p J) K)
    {φ : Fun} (hc : Continuous φ) (hφ : IsLeftInvariantUnder F G (Γ I) φ)
    (heq : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ) :
    ∃ (c : fam.M J ⟶ fam.M I) (π : fam.P J ⟶ fam.M J),
      fam.l J ≫ π = 𝟙 (fam.M J) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c ∧
      ∀ lam : ComplexCharacterParameter F (fam.P I),
        pc.target.relativeEisensteinSeries
          (hK₁.intertwiningIntegral (fam.iU I₁) (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J)
            n.val (subgroupConstantTerm F (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I) φ)
            (parameterRestrict pc.source.inclusion lam)) =
          hKJ.parameterTwist (hKI.intertwiningOperator hKJ (fam.iU I) (fam.l I) (fam.iU J)
            c π n.val φ lam) (weylParameter (fam.l I) c π lam) := by
  subst I₁
  subst J₁
  have hp : pc.source.inclusion ≫ fam.p I = fam.p I := pc.source.inclusion_comp
  have hinc : pc.source.inclusion = 𝟙 (fam.P I) := by
    apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
    simpa only [Category.id_comp] using hp
  have hq : pc.target.inclusion ≫ fam.p J = fam.p J := pc.target.inclusion_comp
  have hU : fam.iU I ≫ pc.source.inclusion ≫ fam.p I = fam.iU I ≫ fam.p I := by rw [hp]
  have hV : fam.iU J ≫ pc.target.inclusion ≫ fam.p J = fam.iU J ≫ fam.p J := by rw [hq]
  let : IsClosedImmersion (fam.iU I ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left := by
    rw [hU]
    infer_instance
  let : IsClosedImmersion (fam.iU J ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left := by
    rw [hV]
    infer_instance
  have hCT : subgroupConstantTerm F (fam.iU I ≫ pc.source.inclusion ≫ fam.p I) φ = φ :=
    (subgroupConstantTerm_congr_hom hU φ).trans
      (fam.constantTerm_eq_self_of_unipotent_invariant I fun x hx => hφ x (Subgroup.mem_sup_left hx))
  refine ⟨pc.conjugation, pc.target.projection, pc.target.section_projection, pc.weylLevi, fun lam => ?_⟩
  have hparam : parameterRestrict pc.source.inclusion lam = lam := by
    rw [hinc, parameterRestrict_id]
    rfl
  rw [hCT, hparam, (intertwining_congr_hom hp hV hK₁ hKI (fam.iU I) n.val φ lam).1]
  let W := hKI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ fam.p J) n.val φ lam
  have hInv : IsLeftInvariantUnder F G (Γ J) W :=
    (fam.intertwiningIntegral_splitCharacter pc.weylLevi _ pc.target.section_projection
      hKI hKJ hc hφ heq lam).1
  have hRat : IsLeftInvariantUnder F G (rationalImage F (pc.target.inclusion ≫ fam.p J)) W := by
    rw [hq]
    exact fun x hx => hInv x
      (rationalImage_le_parabolicQuotientSubgroup _ _ _ (fam.isCompatible J).levi
        (fam.isUnipotentRadical J) hx)
  funext g
  change (∑' c : pc.target.RelativeCosets, W ((c.out : AdelicGroupPoints F G) * g)) = _
  rw [fam.fullPiece_series pc.target rfl W hRat g]
  exact congrFun (fam.intertwiningIntegral_eq_parameterTwist hKI hKJ pc.conjugation
    pc.target.projection n.val φ lam) g

/-- With both intersections full, the entire Bruhat summand is the twist of the actual
normalized adelic intertwining operator. -/
def EqualLeviBruhatSummandStatement {K : Subgroup (AdelicGroupPoints F G)}
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKI : IsIwasawaCompact (fam.p I) K) (hKJ : IsIwasawaCompact (fam.p J) K) : Prop :=
  ∀ w : b.EqualLeviIndex, ∀ φ : Fun, Continuous φ → IsLeftInvariantUnder F G (Γ I) φ →
    IsSplitComponentEquivariant (fam.p I) (fam.l I) φ →
    ∃ (c : fam.M J ⟶ fam.M I) (π : fam.P J ⟶ fam.M J),
      fam.l J ≫ π = 𝟙 (fam.M J) ∧
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (b.lift w.val.val).val c ∧
      ∀ lam : ComplexCharacterParameter F (fam.P I),
        b.summand hKmin w.val.val φ lam =
          hKJ.parameterTwist (hKI.intertwiningOperator hKJ (fam.iU I) (fam.l I) (fam.iU J)
            c π (b.lift w.val.val).val φ lam) (weylParameter (fam.l I) c π lam)

theorem equalLeviBruhatSummand {K : Subgroup (AdelicGroupPoints F G)}
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKI : IsIwasawaCompact (fam.p I) K) (hKJ : IsIwasawaCompact (fam.p J) K) :
    b.EqualLeviBruhatSummandStatement hKmin hKI hKJ := by
  intro w φ hc hφ heq
  exact equalLevi_piece_summand (b.piece w.val.val) w.val.property w.property
    (b.sourceIwasawa hKmin w.val.val) hKI hKJ hc hφ heq

/-- With the identity rational lift, the identity summand is the twist of the original
inducing form at the original parameter. -/
theorem identitySummand_eq_twist (b : StandardBruhatConstantTermData fam I I)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKI : IsIwasawaCompact (fam.p I) K)
    (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
    {φ : Fun} (hc : Continuous φ) (hφ : IsLeftInvariantUnder F G (Γ I) φ)
    (heq : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    b.withIdentityLift.summand hKmin b.withIdentityLift.identityIndex.val.val φ lam =
      hKI.parameterTwist φ lam := by
  let b₁ := b.withIdentityLift
  let w := b₁.identityIndex
  obtain ⟨c, π, hπ, hConj, he⟩ := b₁.equalLeviBruhatSummand hKmin hKI hKI w φ hc hφ heq
  have hLift : (b₁.lift w.val.val).val = 1 :=
    congrArg Subtype.val (b.withIdentityLift_lift_of_eq_one w.val.val rfl)
  have hConjId : c = 𝟙 (fam.M I) := by
    apply ((fam.isCompatible I).levi.isClosedSubgroup.isRepresentedBy_range).hom_ext
    apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
    have hh := hConj.comp_eq
    rw [hLift, ← G.innerIso_inv_hom, inv_one, G.innerIso_one_hom, Category.comp_id] at hh
    simpa only [Category.assoc, Category.id_comp] using hh
  change b₁.summand hKmin w.val.val φ lam = _
  rw [he lam, hLift, hConjId, weylParameter_one_self r π hπ, LinearMap.id_apply]
  congr 1
  funext g
  exact hKI.intertwiningOperator_one_self (fam.iU I) r π hπ (fam.isUnipotentRadical I) φ
    (fun x hx => hφ x (Subgroup.mem_sup_left hx)) lam g

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationStatement
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Filtration.ExactFunctorIrreducibility
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof

/-! # The empty multisegment for a Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle IsIrreducibleHead)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Empty

variable {F : Type u} [Field F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "σ" => (CentralTwoCocycle.pointwiseMul (K 0) (determinantTwist H c))
local notation "G" => (NormalizedTwoCocycle.Extension σ)
local notation "Character" => (Subgroup.center G →* ℂˣ)

private theorem coeff_surjective : Function.Surjective (inl σ) := fun g =>
  ⟨g.left, NormalizedTwoCocycle.Extension.ext rfl (Subsingleton.elim _ _)⟩

private def coeffEquiv : rootsOfUnity n F ≃* G :=
  MulEquiv.ofBijective (inl σ) ⟨inl_injective σ, coeff_surjective K H c⟩

private def toCenter : G →* Subgroup.center G :=
  (MonoidHom.id G).codRestrict _ (fun g => by
    obtain ⟨a, rfl⟩ := coeff_surjective K H c g
    exact CentralTwoCocycle.inl_mem_center σ a)

private def coeffCharacter : Character :=
  ε.val.comp ((coeffEquiv K H c).symm.toMonoidHom.comp (Subgroup.center G).subtype)

private theorem coeffCharacter_inl (a : rootsOfUnity n F) :
    coeffCharacter K H c ε ⟨inl σ a, CentralTwoCocycle.inl_mem_center σ a⟩ = ε.val a :=
  congrArg ε.val ((coeffEquiv K H c).symm_apply_apply a)

private abbrev ZeroGenuineAt (T : TopologicalSpace G) := KPGenuineSmoothRep.{u, u} σ T ε

section Representations

local notation "Rep" => (ZeroGenuineAt K H c ε inferInstance)

private theorem hasCoeffCharacter [TopologicalSpace G] (X : Rep) :
    HasScalarCharacter X.obj.representation (Subgroup.center G).subtype (coeffCharacter K H c ε) := by
  intro z v
  obtain ⟨a, ha⟩ := coeff_surjective K H c z.val
  have hz : z = ⟨inl σ a, CentralTwoCocycle.inl_mem_center σ a⟩ := Subtype.ext ha.symm
  rw [hz, coeffCharacter_inl]
  exact X.property a v

private theorem char_eq [TopologicalSpace G] (X : Rep) [Nontrivial X.obj] (ω : Character)
    (hω : HasScalarCharacter X.obj.representation (Subgroup.center G).subtype ω) :
    ω = coeffCharacter K H c ε := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj)
  apply MonoidHom.ext
  intro z
  apply Units.ext
  exact smul_left_injective ℂ hv ((hω z v).symm.trans (hasCoeffCharacter K H c ε X z v))

private theorem rank_one_of_irreducible [TopologicalSpace G] (X : Rep) (hX : X.obj.IsIrreducible) :
    Module.rank ℂ X.obj = 1 := by
  let : X.obj.IsIrreducible := hX
  let : Nontrivial X.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj)
  let S : Subrepresentation X.obj.representation :=
    ⟨ℂ ∙ v, fun g w hw => by
      obtain ⟨a, rfl⟩ := coeff_surjective K H c g
      rw [X.property a w]
      exact (ℂ ∙ v).smul_mem _ hw⟩
  have hvS : v ∈ S.toSubmodule := Submodule.mem_span_singleton_self v
  have hS : S ≠ ⊥ := by
    intro h
    rw [h] at hvS
    exact hv hvS
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS
  refine rank_eq_one_iff.mpr ⟨v, hv, fun w => ?_⟩
  apply Submodule.mem_span_singleton.mp
  change w ∈ S.toSubmodule
  rw [htop]
  trivial

private theorem irreducible_of_rank_one [TopologicalSpace G] (X : Rep) (hX : Module.rank ℂ X.obj = 1) :
    X.obj.IsIrreducible :=
  ExactFunctorIrreducibility.isIrreducible_of_finrank_eq_one _ (Module.rank_eq_one_iff_finrank_eq_one.mp hX)

private theorem iso_of_rank_one [TopologicalSpace G] (X Y : Rep)
    (hX : Module.rank ℂ X.obj = 1) (hY : Module.rank ℂ Y.obj = 1) :
    Nonempty (X ≅ Y) := by
  obtain ⟨eX⟩ := Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hX
  obtain ⟨eY⟩ := Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hY
  let e := eX.symm.trans eY
  have he : X.obj.representation.Equiv Y.obj.representation := by
    refine Representation.Equiv.mk e (fun g => ?_)
    obtain ⟨a, rfl⟩ := coeff_surjective K H c g
    ext v
    change e (X.obj.representation (inl σ a) v) = Y.obj.representation (inl σ a) (e v)
    rw [X.property a v, Y.property a (e v), map_smul]
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso he)⟩

private theorem self_socle [TopologicalSpace G] (X : Rep) (hX : X.obj.IsIrreducible) :
    IsIrreducibleSocle X.obj.representation X.obj.representation := by
  refine ⟨hX, Representation.IntertwiningMap.id _, Function.injective_id, ?_⟩
  intro W _ _ π hπ j hj
  let : X.obj.IsIrreducible := hX
  let : π.IsIrreducible := hπ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  have hj0 : j ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (hj (by rw [he]; rfl))
  exact (LinearMap.range_eq_top.mpr
    ((Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj0)).trans
      (LinearMap.range_eq_top.mpr Function.surjective_id).symm

private theorem self_multiplicity [TopologicalSpace G] (X : Rep) (hX : X.obj.IsIrreducible) :
    HasJordanHolderMultiplicity X.obj.obj X.obj.obj 1 := by
  apply (IrreducibleMultiplicityProof.multiplicity ℂ G X.obj.obj X.obj.obj hX 1).2
  exact Or.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩

end Representations

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

private abbrev ZeroOrder := KPMultisegmentOrdering.{u, u} hn hA K H c D ε 0
local notation "Genuine" => (ZeroGenuineAt K H c ε (LocalSplitData.topology (D 0)))
local notation "Order" => (ZeroOrder K H c ε hn hA D)

private theorem rankZero_discrete : @DiscreteTopology G (D 0).topology := by
  let : TopologicalSpace G := (D 0).topology
  let : IsTopologicalGroup G := (D 0).isTopologicalGroup
  apply discreteTopology_of_isOpen_singleton_one
  have hRange : Set.range (D 0).lift = ({1} : Set G) := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t 1, map_one]
      exact Set.mem_singleton 1
    · intro hg
      obtain rfl : g = 1 := Set.mem_singleton_iff.mp hg
      exact ⟨1, map_one _⟩
  rw [← hRange]
  exact (D 0).isOpenEmbedding_lift.isOpen_range

/-- The smooth genuine line obtained from the coefficient character in rank zero. -/
def kpRankZeroGenuineLine : Genuine := by
  letI : TopologicalSpace G := (D 0).topology
  let ρ := universeLiftRepresentation.{u}
    (characterRepresentation ((coeffCharacter K H c ε).comp (toCenter K H c)))
  letI : DiscreteTopology G := rankZero_discrete K H c D
  have hs : IsSmooth ρ := by
    intro v
    refine ⟨⟨⊥, isOpen_discrete _⟩, ?_⟩
    intro g
    have hg : (g : G) = 1 := g.property
    change ρ (g : G) v = v
    rw [hg, map_one]
    rfl
  refine ⟨SmoothRep.of ρ hs, fun a v => ?_⟩
  apply ULift.ext
  change ((coeffCharacter K H c ε ⟨inl σ a, CentralTwoCocycle.inl_mem_center σ a⟩ : ℂˣ) :
    ℂ) • v.down = (ε.val a : ℂ) • v.down
  rw [coeffCharacter_inl]

private theorem line_rank :
    letI : TopologicalSpace G := (D 0).topology
    Module.rank ℂ (kpRankZeroGenuineLine K H c ε D).obj = 1 :=
  Module.nonempty_linearEquiv_iff_rank_eq_one.mp ⟨ULift.moduleEquiv.symm⟩

private theorem empty_length (d : Order) : d.length = 0 := by
  by_contra h
  let i : Fin d.length := ⟨0, Nat.pos_of_ne_zero h⟩
  have hle : (d.segments i).val.degree ≤ ∑ j, (d.segments j).val.degree :=
    Finset.single_le_sum (f := fun j => (d.segments j).val.degree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [d.degree_sum] at hle
  exact (Nat.not_lt_zero _) (lt_of_lt_of_le (d.segments i).val.degree_pos hle)

private def emptyOrder : Order where
  length := 0
  segments := Fin.elim0
  degree_sum := Finset.sum_empty

private theorem empty_ordered (d : Order) : d.IsPrecedenceOrdered := by
  intro i
  have hi := lt_of_lt_of_le i.isLt (empty_length K H c ε hn hA D d).le
  exact (Nat.not_lt_zero _ hi).elim

private theorem empty_multiset (d : Order) : d.multisegment = 0 := by
  unfold KPMultisegmentOrdering.multisegment
  cases d
  rename_i length segments degree_sum
  have h : length = 0 := empty_length K H c ε hn hA D ⟨length, segments, degree_sum⟩
  subst length
  rfl

private theorem empty_weak (d d' : Order) :
    d.multisegment.IsWeaklyEquivalent d'.multisegment := by
  unfold KPMultisegment.IsWeaklyEquivalent
  rw [empty_multiset K H c ε hn hA D d, empty_multiset K H c ε hn hA D d']
  exact Multiset.Rel.zero

private theorem compatible_iff (d : Order) (ω : Character) :
    d.IsCompatible ω ↔ ω = coeffCharacter K H c ε := by
  constructor
  · intro h
    rcases h with ⟨hp, _⟩ | ⟨_, h⟩
    · exact (Nat.not_lt_zero _ (empty_length K H c ε hn hA D d ▸ hp)).elim
    · apply MonoidHom.ext
      intro z
      obtain ⟨a, ha⟩ := coeff_surjective K H c z.val
      have hz : z = ⟨inl σ a, CentralTwoCocycle.inl_mem_center σ a⟩ := Subtype.ext ha.symm
      rw [hz, coeffCharacter_inl, h]
  · rintro rfl
    exact Or.inr ⟨empty_length K H c ε hn hA D d, coeffCharacter_inl K H c ε⟩

private theorem rank_zero_product_iff (d : Order) (ω : Character) (X : Genuine) :
    letI : TopologicalSpace G := (D 0).topology
    (d.IsSocleProduct ω X ↔ Module.rank ℂ X.obj = 1 ∧
      HasScalarCharacter X.obj.representation (Subgroup.center G).subtype ω) ∧
    (d.IsCosocleProduct ω X ↔ Module.rank ℂ X.obj = 1 ∧
      HasScalarCharacter X.obj.representation (Subgroup.center G).subtype ω) := by
  let : TopologicalSpace G := (D 0).topology
  have h : d.length = 0 := empty_length K H c ε hn hA D d
  constructor
  · change ((∃ hp : 0 < d.length, _) ∨ d.length = 0 ∧ _) ↔ _
    simp [h]
  · change ((∃ hp : 0 < d.length, _) ∨ d.length = 0 ∧ _) ↔ _
    simp [h]

/-- Every clause of the multisegment classification in rank zero. -/
theorem kpMultisegmentClassificationAtRank_zero :
    KPMultisegmentClassificationAtRank hn hA K H c D ε 0 := by
  let : TopologicalSpace G := (D 0).topology
  let ω₀ := coeffCharacter K H c ε
  let X₀ := kpRankZeroGenuineLine K H c ε D
  let C (X : Genuine) (ω : Character) :=
    HasScalarCharacter X.obj.representation (Subgroup.center G).subtype ω
  let Z (d : Order) := d.IsZelevinskySocle
  let L (d : Order) := d.IsLanglandsHead
  have hC (X : Genuine) : C X ω₀ := hasCoeffCharacter K H c ε X
  have hcompat (d : Order) (ω : Character) : d.IsCompatible ω ↔ ω = ω₀ :=
    compatible_iff K H c ε hn hA D d ω
  have hprod (d : Order) (ω : Character) (X : Genuine) :=
    rank_zero_product_iff K H c ε hn hA D d ω X
  have hω_of_prod (X : Genuine) (ω : Character) (h : Module.rank ℂ X.obj = 1 ∧ C X ω) :
      ω = ω₀ := by
    obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq_one.mpr h.1
    let : Nontrivial X.obj := e.injective.nontrivial
    exact char_eq K H c ε X ω h.2
  have hZ (d : Order) (ω : Character) (X : Genuine) (h : Z d ω X) :
      X.obj.IsIrreducible ∧ ω = ω₀ := by
    obtain ⟨_, P, hP, hX⟩ := h
    exact ⟨hX.1, hω_of_prod P ω ((hprod d ω P).1.mp hP)⟩
  have hL (d : Order) (ω : Character) (X : Genuine) (h : L d ω X) :
      X.obj.IsIrreducible ∧ ω = ω₀ := by
    obtain ⟨_, P, hP, hX⟩ := h
    exact ⟨hX.1, hω_of_prod P ω ((hprod d ω P).2.mp hP)⟩
  have common (R : Order → Character → Genuine → Prop)
      (hR : ∀ d ω X, R d ω X → X.obj.IsIrreducible ∧ ω = ω₀)
      (d d' : Order) (ω ω' : Character) (X X' : Genuine) (h : R d ω X) (h' : R d' ω' X') :
      (Nonempty (X ≅ X') ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment ∧ ω = ω') ∧
      (IsKPWeaklyEquivalent (inl σ) (projection σ) (D 0).continuous_projection
        (projection_inl σ) n hn ε X X' ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment) := by
    obtain ⟨hX, hω⟩ := hR d ω X h
    obtain ⟨hX', hω'⟩ := hR d' ω' X' h'
    have hw := empty_weak K H c ε hn hA D d d'
    obtain ⟨e⟩ := iso_of_rank_one K H c ε X X'
      (rank_one_of_irreducible K H c ε X hX) (rank_one_of_irreducible K H c ε X' hX')
    exact ⟨⟨fun _ => ⟨hw, hω.trans hω'.symm⟩, fun _ => ⟨e⟩⟩,
      ⟨fun _ => hw, fun _ => isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ e⟩⟩
  unfold KPMultisegmentClassificationAtRank
  refine ⟨fun d => ⟨ω₀, (hcompat d ω₀).mpr rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d d' ω _
    exact (hcompat d ω).trans (hcompat d' ω).symm
  · intro d ω _ hω
    rcases (hcompat d ω).mp hω with rfl
    have h : Module.rank ℂ X₀.obj = 1 ∧ C X₀ ω₀ := ⟨line_rank K H c ε D, hC X₀⟩
    exact ⟨⟨X₀, (hprod d ω₀ X₀).1.mpr h⟩, ⟨X₀, (hprod d ω₀ X₀).2.mpr h⟩⟩
  · intro d d' ω _ _ _
    constructor
    · intro P P' hP hP'
      exact iso_of_rank_one K H c ε P P'
        ((hprod d ω P).1.mp hP).1 ((hprod d' ω P').1.mp hP').1
    · intro Q Q' hQ hQ'
      exact iso_of_rank_one K H c ε Q Q'
        ((hprod d ω Q).2.mp hQ).1 ((hprod d' ω Q').2.mp hQ').1
  · intro d ω _
    constructor
    · intro P hP
      obtain ⟨hr, hχ⟩ := (hprod d ω P).1.mp hP
      have hirr := irreducible_of_rank_one K H c ε P hr
      exact ⟨P, self_socle K H c ε P hirr, self_multiplicity K H c ε P hirr, hχ⟩
    · intro Q hQ
      obtain ⟨hr, hχ⟩ := (hprod d ω Q).2.mp hQ
      have hirr := irreducible_of_rank_one K H c ε Q hr
      exact ⟨Q, Classification.isIrreducibleHead_self _ hirr,
        self_multiplicity K H c ε Q hirr, hχ⟩
  · exact fun X _ => ⟨ω₀, hC X⟩
  · refine ⟨common Z hZ, ?_⟩
    intro X ω hX hχ
    let : X.obj.IsIrreducible := hX
    let : Nontrivial X.obj :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.obj.representation.asModule
    let d := emptyOrder K H c ε hn hA D
    have hP := (hprod d ω X).1.mpr ⟨rank_one_of_irreducible K H c ε X hX, hχ⟩
    exact ⟨d, (hcompat d ω).mpr (char_eq K H c ε X ω hχ),
      empty_ordered K H c ε hn hA D d, X, hP, self_socle K H c ε X hX⟩
  · refine ⟨common L hL, ?_⟩
    intro X ω hX hχ
    let : X.obj.IsIrreducible := hX
    let : Nontrivial X.obj :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.obj.representation.asModule
    let d := emptyOrder K H c ε hn hA D
    have hP := (hprod d ω X).2.mpr ⟨rank_one_of_irreducible K H c ε X hX, hχ⟩
    exact ⟨d, (hcompat d ω).mpr (char_eq K H c ε X ω hχ),
      empty_ordered K H c ε hn hA D d, X, hP, Classification.isIrreducibleHead_self _ hX⟩

end Empty

end Langlands.KazhdanPatterson

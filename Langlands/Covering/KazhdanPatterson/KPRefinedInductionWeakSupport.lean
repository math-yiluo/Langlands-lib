import Langlands.Covering.KazhdanPatterson.KPRelativeJacquetTensorSubquotient
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorFactorCuspidality
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity

/-! # Weak cuspidal supports of the factors of a metaplectic tensor product

Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor product on the covered Levi of a block shape
`B`, and let `τ` embed in the normalized relative induction of an irreducible quasicuspidal
representation `X` of the covered Levi of a refinement of `B`. Then `X` is a metaplectic tensor
product of a family `α`, and for every block `i` the classes of the members of `α` inside block
`i` form a weak cuspidal support of `πᵢ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open ClosedSemidirect (trivialRadicalCharacter)

universe u

attribute [local instance] trivialCoefficientAction

section OneCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Bernstein–Zelevinsky 2.4 (b) on a covered block Levi: an irreducible quasicuspidal
subquotient of a representation of finite length is a quotient of it. -/
theorem exists_surjective_of_quasicuspidal_subquotient (C : BlockShape r) :
    letI := D.topology
    ∀ X A : SmoothRep.{0, u, u} ℂ (leviPreimage C σ),
      X.HasFiniteLength → A.IsIrreducible →
      IsKPLeviQuasicuspidal σ D hn C A.representation →
      SmoothRep.IsSubquotient A X → ∃ f : X ⟶ A, Function.Surjective (SmoothRep.hom f) := by
  obtain ⟨I, rfl⟩ : ∃ I, kpRootShape r I = C := ⟨_, kpRootShape_leviRootSubsetEquiv r C⟩
  intro X A hX hA hQ hsub
  exact (kpLeviCuspidalSplitting F r n σ D hn).2 I X A hX hA
    (isKPStandardCuspidal_of_isKPLeviQuasicuspidal σ D hn I A hQ) hsub

/-- Frobenius reciprocity on a cover: a nonzero map from the normalized Jacquet module of an
irreducible genuine representation `π` to `Z` embeds `π` in the normalized induction of `Z`. -/
theorem isSubrepresentation_kpNormalizedInduction_of_jacquet_hom
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (C : BlockShape r)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology; π.obj.IsIrreducible)
    (Z : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C)
    (q : letI := D.topology; ((kpNormalizedJacquet σ D hn ε C).obj π).obj ⟶ Z.obj)
    (hq : letI := D.topology; SmoothRep.hom q ≠ 0) :
    letI := D.topology
    π.obj.IsSubrepresentation ((kpNormalizedInduction σ D hn ε C).obj Z).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let e := kpNormalizedFrobenius σ D hn C ε π Z
  let f := e.symm (SmoothRep.hom q)
  have hf : f ≠ 0 := fun h => hq (e.symm.injective (h.trans (map_zero e.symm).symm))
  have : π.obj.representation.IsIrreducible := hπ
  exact ⟨SmoothRep.ofHom f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

end OneCover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

/-- A property of genuine representations of the members of the cover family transfers along
an equality of ranks and a heterogeneous equality of representations. -/
theorem kpFamilyRep_property_of_heq (P : ∀ s, KPFamilyRep K H c ε D s → Prop) {s t : ℕ}
    (h : s = t) {x : KPFamilyRep K H c ε D s} {y : KPFamilyRep K H c ε D t} (hxy : HEq x y)
    (hx : P s x) : P t y := by
  subst h
  obtain rfl := eq_of_heq hxy
  exact hx

/-- Transporting a genuine representation of a member of the cover family along an equality
of ranks gives a heterogeneously equal representation. -/
theorem heq_eqRec_kpFamilyRep {s t : ℕ} (h : s = t) (x : KPFamilyRep K H c ε D s) :
    HEq (h ▸ x : KPFamilyRep K H c ε D t) x := by
  subst h
  rfl

/-- The member of a flattened family in the inner coordinates `(i, j)` is the member at the
flattened index, up to the equality of ranks. -/
theorem nestedRankRep_heq
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (i : Fin B.length) (j : Fin (S i).length) :
    HEq (nestedRankRep B S K H c ε D α i j) (α (B.flattenBlockEquiv S ⟨i, j⟩)) := by
  unfold nestedRankRep
  exact heq_eqRec_kpFamilyRep K H c ε D _ _

/-- Irreducibility of a flattened family passes to its members in the inner coordinates. -/
theorem isIrreducible_nestedRankRep
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology; (α k).obj.IsIrreducible)
    (i : Fin B.length) (j : Fin (S i).length) :
    letI := (D ((S i).size j)).topology
    (nestedRankRep B S K H c ε D α i j).obj.IsIrreducible :=
  kpFamilyRep_property_of_heq K H c ε D
    (fun s x => letI := (D s).topology; x.obj.IsIrreducible)
    (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) (nestedRankRep_heq B S K H c ε D α i j).symm
    (hα _)

/-- Quasicuspidality of a flattened family passes to its members in the inner coordinates. -/
theorem isKPQuasicuspidal_nestedRankRep
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology
      IsKPQuasicuspidal ((K ((B.flatten S).size k)).pointwiseMul (determinantTwist H c))
        (D ((B.flatten S).size k)) hn (α k).obj.representation)
    (i : Fin B.length) (j : Fin (S i).length) :
    letI := (D ((S i).size j)).topology
    IsKPQuasicuspidal ((K ((S i).size j)).pointwiseMul (determinantTwist H c))
      (D ((S i).size j)) hn (nestedRankRep B S K H c ε D α i j).obj.representation :=
  kpFamilyRep_property_of_heq K H c ε D
    (fun s x => letI := (D s).topology
      IsKPQuasicuspidal ((K s).pointwiseMul (determinantTwist H c)) (D s) hn
        x.obj.representation)
    (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) (nestedRankRep_heq B S K H c ε D α i j).symm
    (hα _)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Dᵢ" => fun i => D (B.size i)

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)

local notation "Yᵢ" => fun i =>
  ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj

set_option maxHeartbeats 4000000 in
/-- **Factor data of a metaplectic tensor product embedded in a refined induction.**
Under the hypotheses of `isKPWeakCuspidalSupport_of_refinedCoveredInduction`, `X` is a
metaplectic tensor product of a family `α` of irreducible genuine representations, and for every
block `i` the factor `πᵢ` embeds into the normalized induction along `S i` of an irreducible
quasicuspidal metaplectic tensor product of the members of `α` in the subblocks of `i`. -/
theorem exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((S i).leviEmbedding F))
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((B.flatten S).leviEmbedding F))
    (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hY : ∀ i, letI := (D (B.size i)).topology; ((Yᵢ) i).HasFiniteLength)
    (hadm : ∀ i, letI := (D (B.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ ((Mᵢ) i), Z.IsIrreducible → Z.IsAdmissible)
    (X : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε C)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXa : letI := (D r).topology; X.obj.IsAdmissible)
    (hXc : letI := (D r).topology; IsKPLeviQuasicuspidal σ (D r) hn C X.obj.representation)
    (ι : letI := (D r).topology
      τ.obj ⟶ (refinedCoveredInductionFunctor B S σ (D r) hn).obj X.obj)
    (hι : ι ≠ 0) :
    ∃ (α : ∀ k : Fin (C).length, KPFamilyRep K H c ε D ((C).size k))
      (_hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
      (ω₀ : Subgroup.center (σ).Extension →* ℂˣ),
      IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
        (fun k => D ((C).size k)) hC α ω₀ X ∧
      ∀ i, ∃ (ωᵢ : Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
        (Zᵢ : KPGenuineLeviSmoothRep.{u, u} ((G) (B.size i)) (D (B.size i)).topology ε (S i)),
        IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε ((η) i) H c
          (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (nestedRankRep B S K H c ε D α i) ωᵢ Zᵢ ∧
        (letI := (D (B.size i)).topology;
          IsKPLeviQuasicuspidal ((G) (B.size i)) (D (B.size i)) hn (S i) Zᵢ.obj.representation) ∧
        (letI := (D (B.size i)).topology;
          (π i).obj.IsSubrepresentation
            ((kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj Zᵢ).obj) := by
  classical
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instZero := refinedCoveredInduction_preservesZeroMorphisms B S σ (D r) hn
  let adj := refinedCoveredFirstAdjunction B S σ (D r) hn
  let φ := (adj.homEquiv τ.obj X.obj).symm ι
  have hφ : φ ≠ 0 := by
    intro h
    apply hι
    have hι' : ι = adj.homEquiv τ.obj X.obj φ :=
      ((adj.homEquiv τ.obj X.obj).apply_symm_apply ι).symm
    rw [hι', h, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  obtain ⟨α, ω₀, Z, ωᵢ, hα, hXmtp, hZ⟩ :=
    exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient B S K hn H c ε D
      m hB π τ mᵢ m₀ hS hC hm hmᵢ hm₀ ω hτ hY hadm X hX hXa φ hφ
  have hαq : ∀ k, letI := (D ((C).size k)).topology
      IsKPQuasicuspidal ((K ((C).size k)).pointwiseMul (determinantTwist H c))
        (D ((C).size k)) hn (α k).obj.representation := fun k =>
    isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn C σ (D r) η₀ H c m₀
      (fun k => D ((C).size k)) ε hA hC α ω₀ X hXmtp hXc k (hα k)
  refine ⟨α, hα, ω₀, hXmtp, fun i => ?_⟩
  obtain ⟨hZsub, hZmtp⟩ := hZ i
  let instᵢ : TopologicalSpace ((G) (B.size i)).Extension := (D (B.size i)).topology
  have hZc := kpMetaplecticTensor_quasicuspidal hn (S i) ((G) (B.size i)) (D (B.size i)) ((η) i)
    H c (mᵢ i) (fun j => D ((S i).size j)) ε hA (hS i) (nestedRankRep B S K H c ε D α i) (ωᵢ i)
    (Z i) hZmtp (isKPQuasicuspidal_nestedRankRep B S K hn H c ε D α hαq i)
  have hZirr : (Z i).obj.IsIrreducible := hZmtp.1
  obtain ⟨q, hq⟩ := exists_surjective_of_quasicuspidal_subquotient ((G) (B.size i)) (D (B.size i))
    hn (S i) ((Yᵢ) i) (Z i).obj (hY i) hZirr hZc hZsub
  have hq0 : SmoothRep.hom q ≠ 0 := by
    obtain ⟨t, ht⟩ := FiniteIndexRestriction.exists_ne_zero (Z i).obj.representation hZirr
    obtain ⟨y, hy⟩ := hq t
    intro h
    apply ht
    rw [← hy, h]
    rfl
  exact ⟨ωᵢ i, Z i, hZmtp, hZc,
    isSubrepresentation_kpNormalizedInduction_of_jacquet_hom ((G) (B.size i)) (D (B.size i)) hn ε
      (S i) (π i) (hπ i) (Z i) q hq0⟩


set_option maxHeartbeats 4000000 in
/-- **Weak cuspidal supports of the factors of a metaplectic tensor product.**
Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor product of irreducible genuine
representations on the covered Levi of `B`, and assume that the normalized Jacquet module of
every `πᵢ` along `S i` has finite length and that irreducible smooth representations of the
covered Levis of the `S i` are admissible. If `τ` has a nonzero map to the normalized relative
induction of an irreducible admissible quasicuspidal genuine representation `X` of the covered
Levi of the flattening `C`, then `X` is a metaplectic tensor product of a family `α` of
irreducible genuine representations, and for every block `i` the multiset of the classes of the
members of `α` in the subblocks of `i` is a weak cuspidal support of `πᵢ`. -/
theorem isKPWeakCuspidalSupport_of_refinedCoveredInduction
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((S i).leviEmbedding F))
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((B.flatten S).leviEmbedding F))
    (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hY : ∀ i, letI := (D (B.size i)).topology; ((Yᵢ) i).HasFiniteLength)
    (hadm : ∀ i, letI := (D (B.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ ((Mᵢ) i), Z.IsIrreducible → Z.IsAdmissible)
    (X : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε C)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXa : letI := (D r).topology; X.obj.IsAdmissible)
    (hXc : letI := (D r).topology; IsKPLeviQuasicuspidal σ (D r) hn C X.obj.representation)
    (ι : letI := (D r).topology
      τ.obj ⟶ (refinedCoveredInductionFunctor B S σ (D r) hn).obj X.obj)
    (hι : ι ≠ 0) :
    ∃ (α : ∀ k : Fin (C).length, KPFamilyRep K H c ε D ((C).size k))
      (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
      (ω₀ : Subgroup.center (σ).Extension →* ℂˣ),
      IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
        (fun k => D ((C).size k)) hC α ω₀ X ∧
      ∀ i, IsKPWeakCuspidalSupport hn hA K H c D ε (π i)
        (Multiset.map (fun j => kpWeakClassOf hn K H c D ε (nestedRankRep B S K H c ε D α i j)
          (isIrreducible_nestedRankRep B S K H c ε D α hα i j)) Finset.univ.val) := by
  obtain ⟨α, hα, ω₀, hX', hdata⟩ :=
    exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction B S K hn H c ε D m hB π τ
      mᵢ m₀ hS hC hm hmᵢ hm₀ ω hτ hπ hY hadm X hX hXa hXc ι hι
  refine ⟨α, hα, ω₀, hX', fun i => ?_⟩
  obtain ⟨ωᵢ, Zᵢ, hZ, hZc, hsub⟩ := hdata i
  exact ⟨S i, hS i, mᵢ i, ωᵢ, nestedRankRep B S K H c ε D α i,
    isIrreducible_nestedRankRep B S K H c ε D α hα i, Zᵢ, hZ, hZc, hsub, rfl⟩

end Family

end Langlands.KazhdanPatterson

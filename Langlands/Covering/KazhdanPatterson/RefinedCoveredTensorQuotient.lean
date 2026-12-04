import Langlands.Covering.KazhdanPatterson.RefinedJacquetPowerTensorMap

/-! # Irreducible fine tensor quotients of covered relative Jacquet modules -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Uᵢ" => fun i => (blockRadicalSection n hn hA (S i) ((G) (B.size i))).val.range
local notation "Nᵢ" => fun i => coveredLeviPowerSubgroup (S i) n ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "U" => blockCoverRefinedRadical B S n hn hA κ H c
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage C σ).subgroupOf (leviPreimage B σ)
local notation "N₀" => coveredLeviPowerSubgroup C n σ

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "Dᵢ" => fun i => D (B.size i)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "E₀" => coveredLeviBlockPowerTensor C n σ hn (D r) ε
  η₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "Eᵢ" => fun i => coveredLeviBlockPowerTensor (S i) n ((G) (B.size i)) hn
  (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i)
local notation "E" => coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA Dᵢ hB π
local notation "τ₀" => (coveredLeviPowerRestriction B n σ (D r) ε).obj τ

variable
  (hL : (leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) ≤
    Subgroup.normalizer (refinedCoveredRadical B S n hn (fun a : rootsOfUnity n F => Subtype.ext a.property)
      ((K r).pointwiseMul (determinantTwist H c))))
  (χ : (leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) →* ℂˣ)
  (χᵢ : ∀ i, leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)) →* ℂˣ)

local notation "Jᵢ" => fun i => Jacquet.characterTwistedAction (π i).obj.representation
  (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χᵢ i)
local notation "J" => Jacquet.characterTwistedAction τ.obj.representation R L hL χ
local notation "p" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "p₀" => flattenedPowerLeviProjection B S K H c m₀ hC
local notation "γ" => (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).symm.toMonoidHom

variable
  (hχ : ∀ x : (blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c).subgroupOf
      (Subgroup.pi Set.univ
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))),
    χ (refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
        (fun i => K (B.size i)) H c m hB x) =
      FiniteTensor.productCharacter
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))) χᵢ x.val)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
  (hm₀ : ∀ g, m₀.cochain g = 1)
  (f : letI := (D r).topology
    (coveredLeviBlockPowerTensor B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
      (fun i => K (B.size i)) H c m (fun a : rootsOfUnity n F => Subtype.ext a.property)
      (fun i => D (B.size i)) hB π).obj ⟶
    ((coveredLeviPowerRestriction B n ((K r).pointwiseMul (determinantTwist H c)) (D r) ε).obj τ).obj)
  (fᵢ : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    IntertwiningMap
      (coveredLeviBlockPowerTensor (S i) n ((K (B.size i)).pointwiseMul (determinantTwist H c)) hn
        (D (B.size i)) ε (fun j => K ((S i).size j)) H c (mᵢ i)
        (fun a : rootsOfUnity n F => Subtype.ext a.property) (fun j => D ((S i).size j)) (hS i)
        (nestedRankRep B S K H c ε D α i)).obj.representation
      ((Jacquet.characterTwistedAction (π i).obj.representation
          (blockRadicalSection n hn (fun a : rootsOfUnity n F => Subtype.ext a.property) (S i)
            ((K (B.size i)).pointwiseMul (determinantTwist H c))).val.range
          (leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
          (innerLevi_le_normalizer B S hn (fun i => K (B.size i)) H c (fun i => D (B.size i)) i)
          (χᵢ i)).comp
        (coveredLeviPowerSubgroup (S i) n
          ((K (B.size i)).pointwiseMul (determinantTwist H c))).subtype))

local notation "A" => FiniteTensor.external (fun i => (π i).obj.representation)
local notation "Jprod" => Jacquet.characterTwistedAction A U M
  (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ))
  (FiniteTensor.productCharacter Mᵢ χᵢ)

set_option maxHeartbeats 850000 in
include hχ hm hmᵢ hm₀ in
/-- If the relative Jacquet module is finitely generated, it has an
irreducible quotient receiving a nonzero map from the flat power tensor. -/
theorem exists_irreducible_refinedJacquetQuotient
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : letI := (D r).topology; τ.obj.IsIrreducible)
    (hf : letI := (D r).topology; ∃ v, SmoothRep.hom f v ≠ 0)
    (hᵢ : ∀ i, letI := (D (B.size i)).topology; ∃ v, fᵢ i v ≠ 0)
    (hJac : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      ∀ i, (Jᵢ i).IsIrreducible)
    (hχall : ∀ w : M, χ (fineBlockCoverLift B S σ κ H c m w) = FiniteTensor.productCharacter Mᵢ χᵢ w)
    (hfinite : letI := (D r).topology; Module.Finite (MonoidAlgebra ℂ L) (J).asModule) :
    letI := (D r).topology
    ∃ V : Subrepresentation J, V.quotient.IsIrreducible ∧
      ∃ (g : IntertwiningMap (E₀).obj.representation (V.quotient.comp ((γ).comp (N₀).subtype)))
        (v : (E₀).obj), g v ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let instFin := hfinite
  have hsource := isIrreducible_innerJacquetTensor B S hn ε κ H c Dᵢ π χᵢ hπ hJac
  refine (FiniteIndexRestriction.exists_ne_zero (Jprod) hsource).elim fun x hx => ?_
  let instNt : Nontrivial (Jacquet.Coinvariants A U) := nontrivial_of_ne x 0 hx
  let t := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have ht := blockTensorRelativeCoinvariantMap_ne_zero B S σ (D r) hn ε κ H c m Dᵢ hB π τ
    hπ hτ f hf (inferInstance : Nontrivial (Jacquet.Coinvariants A U))
  refine (not_forall.mp fun h => ht (LinearMap.ext h)).elim fun v hv => ?_
  let instNt₂ : Nontrivial (Jacquet.Coinvariants τ.obj.representation R) := nontrivial_of_ne (t v) 0 hv
  have hspan := span_blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ hτ f hf hL χ
  refine (Clifford.exists_irreducible_quotient_of_spanning_image t hspan).elim fun V hV => ?_
  refine hV.2.elim fun w hw => ?_
  let q := Clifford.quotientIntertwining V
  have hq : q ≠ 0 := fun he => hw (congrArg (fun u => u (t w)) he)
  exact ⟨V, hV.1, exists_refinedJacquetPowerTensorMap_ne_zero B S K hn H c ε D m mᵢ m₀
    hB hS hC π τ α hL χ χᵢ hχ hm hmᵢ hm₀ f fᵢ hτ hf hᵢ hsource hχall V.quotient q hq⟩

section GenuineQuotient

local notation "d₀" => refinedCoveredDecomposition B S σ (D r) hn
local notation "χ₀" => refinedCoveredJacquetCharacter B S σ (D r) hn
local notation "χB" => fun i => kpBlockJacquetCharacter (S i) ((G) (B.size i)) (D (B.size i)) hn
local notation "J₀" => Jacquet.characterTwistedAction τ.obj.representation R L (d₀).levi_le_normalizer χ₀
local notation "T" => kpParabolicTriple σ (D r) hn C

set_option maxHeartbeats 1300000 in
include hm hmᵢ hm₀ in
/-- If each inner normalized Jacquet module realizes the tensor of its
prescribed fine factors, the relative normalized Jacquet module of a
coarse tensor has an irreducible quotient realizing the flattened fine
tensor. Its ambient central character is the character of the coarse tensor. -/
theorem exists_refinedCoveredJacquet_tensor_quotient
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (ωᵢ : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i))
      hn (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (αᵢ i) (ωᵢ i) ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i))) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    CompactSpace (Induction.LeftQuotient ((T).P.subgroupOf (leviPreimage B σ))) →
    ∃ V : Subrepresentation J₀, IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε
      η₀ H c m₀ hA (fun k => D ((C).size k)) hC α ω
        (refinedCoveredJacquetGenuineQuotient B S σ (D r) hn ε τ V) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  intro hcompact
  obtain ⟨hτirr, hω, f₀, v₀, hv₀⟩ := hτ
  let inner (i : Fin B.length) := (kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)
  let g (i : Fin B.length) := kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i))
    (D (B.size i)) hn ε (π i)
  have hrep (i : Fin B.length) : (inner i).obj.IsIrreducible := (hInner i).1
  have hJac (i : Fin B.length) : (Jacquet.characterTwistedAction (π i).obj.representation
      (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χB i)).IsIrreducible :=
    Clifford.isIrreducible_of_equiv (g i) (hrep i)
  choose f₁ v₁ hv₁ using fun i => (hInner i).2.2
  let gI (i : Fin B.length) : IntertwiningMap ((inner i).obj.representation.comp (Nᵢ i).subtype)
      ((Jacquet.characterTwistedAction (π i).obj.representation
        (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χB i)).comp (Nᵢ i).subtype) :=
    ⟨(g i).toLinearEquiv.toLinearMap, fun z => (g i).isIntertwining' z.val⟩
  let f₂ i : IntertwiningMap (Eᵢ i).obj.representation ((Jacquet.characterTwistedAction (π i).obj.representation
      (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χB i)).comp (Nᵢ i).subtype) :=
    (gI i).comp (SmoothRep.hom (f₁ i))
  have hf₂ (i : Fin B.length) : ∃ v, f₂ i v ≠ 0 := by
    refine ⟨v₁ i, ?_⟩
    intro h
    apply hv₁ i
    exact (g i).injective (h.trans (map_zero _).symm)
  have hχall (w : M) : χ₀ (fineBlockCoverLift B S σ κ H c m w) = FiniteTensor.productCharacter Mᵢ χB w := by
    exact refinedCoveredInverseHalfCharacter_blockCoverLift B S σ (D r) hn κ H c m Dᵢ hB
      w.val (fun i => w.property i (Set.mem_univ _))
  have hχ₀ (w : Q) : χ₀ (p w) = FiniteTensor.productCharacter Mᵢ χB w.val :=
    hχall w.val
  have hfinite := refinedCoveredJacquet_finite_asModule B S σ (D r) hn τ.obj hτirr hcompact
  obtain ⟨V, hVi, fFlat, v, hv⟩ := exists_irreducible_refinedJacquetQuotient B S K hn H c ε D
    m mᵢ m₀ hB hS hC π τ α (d₀).levi_le_normalizer χ₀ χB hχ₀ hm hmᵢ hm₀ f₀ f₂
    hπ hτirr ⟨v₀, hv₀⟩ hf₂ hJac hχall hfinite
  exact ⟨V, CuspidalSupport.isIrreducible_comp_of_surjective V.quotient _
    (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).symm.surjective (hρ := hVi),
    fun z => refinedCoveredJacquetGenuineQuotient_center_smul B S σ (D r) hn ε τ V z (ω z : ℂ) (hω z),
    SmoothRep.ofHom fFlat, v, hv⟩

set_option maxHeartbeats 1300000 in
include hm hmᵢ hm₀ in
/-- First adjunction embeds the coarse tensor into normalized relative
induction of a fine tensor with the prescribed ordered factors. -/
theorem exists_refinedCoveredInduction_embedding
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (ωᵢ : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i))
      hn (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (αᵢ i) (ωᵢ i) ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i))) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    CompactSpace (Induction.LeftQuotient ((T).P.subgroupOf (leviPreimage B σ))) →
    ∀ (Ind : SmoothRep.{0, u, u} ℂ (leviPreimage C σ) ⥤ SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
      [Ind.PreservesZeroMorphisms], (refinedCoveredFineJacquetFunctor B S σ (D r) hn ⊣ Ind) →
    ∃ (X : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε C)
      (f : τ.obj ⟶ Ind.obj X.obj),
      IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε
        η₀ H c m₀ hA (fun k => D ((C).size k)) hC α ω X ∧
      Function.Injective (SmoothRep.hom f) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  intro hcompact Ind hInd adj
  obtain ⟨V, hV⟩ := exists_refinedCoveredJacquet_tensor_quotient B S K hn H c ε D m mᵢ m₀
    hB hS hC π τ α hm hmᵢ hm₀ ω hπ hτ ωᵢ hInner hcompact
  let X := refinedCoveredJacquetGenuineQuotient B S σ (D r) hn ε τ V
  let q := refinedCoveredJacquetGenuineQuotientHom B S σ (D r) hn ε τ V
  let f := adj.homEquiv τ.obj X.obj q
  have hq : q ≠ 0 := fun h =>
    (FiniteIndexRestriction.exists_ne_zero X.obj.representation hV.1).elim fun x hx =>
      (refinedCoveredJacquetGenuineQuotientHom_surjective B S σ (D r) hn ε τ V x).elim fun v hv =>
        hx (hv.symm.trans ((congrArg (fun u => SmoothRep.hom u v) h).trans rfl))
  have hf : SmoothRep.hom f ≠ 0 := by
    intro h
    apply hq
    have hf' : f = 0 := congrArg (fun u => SmoothRep.ofHom u) h
    apply (adj.homEquiv τ.obj X.obj).injective
    rw [show adj.homEquiv τ.obj X.obj q = f from rfl, hf',
      Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  let instIrr : τ.obj.representation.IsIrreducible := hτ.1
  exact ⟨X, f, hV, (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom f)).resolve_right hf⟩

set_option maxHeartbeats 1300000 in
include hm hmᵢ hm₀ in
/-- The coarse tensor embeds in the actual normalized relative induction
of a genuine tensor of the fine factors. -/
theorem exists_refinedCoveredInduction_tensor_embedding
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (ωᵢ : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i))
      hn (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (αᵢ i) (ωᵢ i) ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i))) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    ∃ (X : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε C)
      (f : τ.obj ⟶ (refinedCoveredInductionFunctor B S σ (D r) hn).obj X.obj),
      IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε
        η₀ H c m₀ hA (fun k => D ((C).size k)) hC α ω X ∧
      Function.Injective (SmoothRep.hom f) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instZero := refinedCoveredInduction_preservesZeroMorphisms B S σ (D r) hn
  exact exists_refinedCoveredInduction_embedding B S K hn H c ε D m mᵢ m₀
    hB hS hC π τ α hm hmᵢ hm₀ ω hπ hτ ωᵢ hInner
    (refinedCoveredParabolicGeometry B S σ (D r) hn).1
    (refinedCoveredInductionFunctor B S σ (D r) hn) (refinedCoveredFirstAdjunction B S σ (D r) hn)

end GenuineQuotient

end Langlands.KazhdanPatterson

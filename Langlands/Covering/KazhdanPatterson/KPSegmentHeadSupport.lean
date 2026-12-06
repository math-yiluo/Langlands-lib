import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Covering.KazhdanPatterson.KPWeakSupportTwistInvariance
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentNondivisibleJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitCompatibility
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform
import Langlands.Covering.KazhdanPatterson.KPProductWeakSupport
import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof

/-! # The first block of a Jacquet module of `Z(Δ)_ω` contains the beginning of `Δ`

Let `Δ = [a, b]_ρ` be a cuspidal segment and `Z = Z(Δ)_ω`. Along a two-block composition
`(b', t')` of `deg Δ`, every irreducible subquotient of the normalized Jacquet module of `Z` that
is a metaplectic tensor product `(σ₁ ⊗ σ₂)_{ω'}` has the weak class of `ρν_ρ^a` in every weak
cuspidal support of `σ₁`. By Kaplan, Lapid and Zou, Proposition 7.2, the Jacquet module is zero
when the base rank does not divide `b'`, and it is the irreducible
`(Z([a, a + q - 1]_ρ) ⊗ Z([a + q, b]_ρ))_ω` when `b' = q · rank`; so `σ₁` is weakly equivalent to
`Z([a, a + q - 1]_ρ)`, whose weak cuspidal support is the multiset of the classes of its members.

Here `ν` is the absolute value of the determinant and `ν_ρ = ν ^ s_ρ` is the segment step, with
`s_ρ` the reducibility exponent of `ρ` (Kaplan–Lapid–Zou, Proposition 6.10 (2)); the first member
`ρν_ρ^a` is `Δ.val.member 0`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u uG uV

/-- A smooth representation with an irreducible subquotient is not zero. -/
theorem not_subsingleton_of_isSubquotient_of_isIrreducible {Γ : Type uG} [Group Γ]
    [TopologicalSpace Γ] {X Y : SmoothRep.{0, uG, uV} ℂ Γ} (hX : X.IsIrreducible)
    (hXY : SmoothRep.IsSubquotient X Y) : ¬ Subsingleton Y := by
  intro hY
  let := hX
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) X.representation.asModule
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hXY
  have hC : Subsingleton C := hi.subsingleton
  obtain ⟨d, hd⟩ := exists_ne (0 : X)
  obtain ⟨x, rfl⟩ := hq d
  rw [Subsingleton.elim x 0] at hd
  exact hd (SmoothRep.hom q).toLinearMap.map_zero

section HeadSupportFor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- For every cuspidal segment `Δ = [a, b]_ρ`, every `Z = Z(Δ)_ω`, every two-block composition
`(b', t')` of `deg Δ` and every subquotient `σ` of the normalized Jacquet module of `Z` along
`(b', t')` that is a metaplectic tensor product `(σ₁ ⊗ σ₂)_{ω'}` of irreducible `σ₁` and `σ₂`,
the weak class of the first member `ρν_ρ^a` lies in every weak cuspidal support of `σ₁`. -/
def KPSegmentHeadSupportFor : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε),
    IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z →
    ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = Δ.val.degree)
      (σ : KPGenuineLeviSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
        (D Δ.val.degree).topology ε (BlockShape.ofPair b t hb ht h))
      (σ₁ : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε)
      (σ₂ : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε)
      (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
          (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c)
        ((K Δ.val.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
      (ω' : Subgroup.center ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ),
    (letI := (D b).topology; σ₁.obj.IsIrreducible) →
    (letI := (D t).topology; σ₂.obj.IsIrreducible) →
    (letI := (D Δ.val.degree).topology;
      σ.obj.IsSubquotient
        ((kpNormalizedJacquet ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
          (D Δ.val.degree) hn ε (BlockShape.ofPair b t hb ht h)).obj Z).obj) →
    IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n
      ((K Δ.val.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.val.degree) ε
      (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m hA
      (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u}
          ((K k).pointwiseMul (determinantTwist H c)) (D k).topology ε) hb ht h σ₁ σ₂) ω' σ →
    ∀ S : Multiset (KPWeakClass hn K H c D ε),
      IsKPWeakCuspidalSupport hn hA K H c D ε σ₁ S →
      kpWeakClassOf hn K H c D ε (Δ.val.member 0)
        (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) ∈ S

end HeadSupportFor

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

omit [NeZero n] in
/-- Every weak cuspidal support of a representation `Z(Δ)_ω` is the multiset of the weak classes
of the members of `Δ`. -/
theorem IsKPSegmentSocle.isKPWeakCuspidalSupport_eq (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε Z S) :
    S = Multiset.map (fun l => kpWeakClassOf hn K H c D ε (Δ.val.factors l)
      (KPSegment.member_isIrreducible Δ.val l Δ.property.1.1)) Finset.univ.val := by
  let := (D Δ.val.degree).topology
  have hsoc := hZ.choose_spec.choose_spec.2
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D Δ.val.degree) hn
    ε Δ.val.shape Δ.val.length_pos _ H c hZ.choose hA _ _
    (KPCuspidalSegment.factors_quasicuspidal Δ) ω hZ.choose_spec.choose
    hZ.choose_spec.choose_spec.1
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac Δ.val.rank_pos Δ.val.shape
    Δ.val.length_pos (fun _ => rfl) Z hsoc.1 hZ.choose ω Δ.val.factors
    (fun l => KPSegment.member_isIrreducible Δ.val l Δ.property.1.1) hZ.choose_spec.choose
    hZ.choose_spec.choose_spec.1 hcusp (SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc)
    hS

omit [NeZero n] in
/-- The weak class of the first member `ρν_ρ^a` of a cuspidal segment `Δ = [a, b]_ρ` lies in every
weak cuspidal support of a representation `Z(Δ)_ω`. -/
theorem IsKPSegmentSocle.member_zero_mem (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε Z S) :
    kpWeakClassOf hn K H c D ε (Δ.val.member 0)
      (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) ∈ S := by
  rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ hZ hS]
  exact Multiset.mem_map.mpr ⟨⟨0, Δ.val.length_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

omit [NeZero n] in
/-- The weak class of the first member `ρν_ρ^a` of a cuspidal segment `Δ = [a, b]_ρ` lies in every
weak cuspidal support of a representation `Z([a, a + q - 1]_ρ)_{ω₁}`, `0 < q`. -/
theorem IsKPSegmentSocle.member_zero_mem_initial (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : 0 < q)
    {ω₁ : Subgroup.center (𝒢 (q * Δ.val.rank)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} (𝒢 (q * Δ.val.rank)) (D (q * Δ.val.rank)).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial q hq) ω₁ Z₁)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε Z₁ S) :
    kpWeakClassOf hn K H c D ε (Δ.val.member 0)
      (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) ∈ S := by
  have hmem := IsKPSegmentSocle.member_zero_mem hfac ⟨Δ.val.initial q hq, Δ.property⟩ hZ₁ hS
  have key : kpWeakClassOf hn K H c D ε ((Δ.val.initial q hq).member 0)
      (KPSegment.member_isIrreducible (Δ.val.initial q hq) 0 Δ.property.1.1) =
      kpWeakClassOf hn K H c D ε (Δ.val.member 0)
        (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) := rfl
  exact key ▸ hmem

omit [NeZero n] in
/-- An irreducible subquotient `σ` of an irreducible metaplectic tensor product `J` is isomorphic
to `J`, so every metaplectic tensor product presentation of `σ` is one of `J`. -/
theorem isGenuineMetaplecticTensorProduct_of_isSubquotient {N : ℕ} {B : BlockShape N}
    {hB : 0 < B.length}
    {m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun l => K (B.size l)) H c)
      (𝒢 N) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)}
    {π π' : ∀ l : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size l)) (D (B.size l)).topology ε}
    {ω ω' : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    {J σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 N) (D N).topology ε B}
    (hσ : IsGenuineMetaplecticTensorProduct B n (𝒢 N) hn (D N) ε (fun l => K (B.size l)) H c m'
      hA (fun l => D (B.size l)) hB π' ω' σ)
    (hJ : IsGenuineMetaplecticTensorProduct B n (𝒢 N) hn (D N) ε (fun l => K (B.size l)) H c m
      hA (fun l => D (B.size l)) hB π ω J)
    (hsub : letI := (D N).topology; σ.obj.IsSubquotient J.obj) :
    IsGenuineMetaplecticTensorProduct B n (𝒢 N) hn (D N) ε (fun l => K (B.size l)) H c m'
      hA (fun l => D (B.size l)) hB π' ω' J := by
  let : TopologicalSpace (𝒢 N).Extension := (D N).topology
  obtain ⟨e⟩ := Langlands.CuspidalSupport.NormalHecke.nonempty_iso_of_isSubquotient hJ.1 hσ.1 hsub
  exact IsGenuineMetaplecticTensorProduct.of_iso (i := ObjectProperty.isoMk _ e) (h := hσ)

omit [NeZero n] in
/-- If an irreducible metaplectic tensor product `(σ₁ ⊗ σ₂)_{ω'}` along a two-block shape is a
subquotient of an irreducible metaplectic tensor product `(π₁ ⊗ π₂)_ω` along the same shape, of
irreducible representations, then `σ₁` is weakly equivalent to `π₁`. -/
theorem isKPWeaklyEquivalent_fst_of_isSubquotient (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {N b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = N)
    {J σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 N) (D N).topology ε (BlockShape.ofPair b t hb ht h)}
    {m m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
        (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c)
      (𝒢 N) (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair b t hb ht h).leviEmbedding F)}
    {ω ω' : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    {π₁ σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε}
    {π₂ σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε}
    (hπ₁ : letI := (D b).topology; π₁.obj.IsIrreducible)
    (hπ₂ : letI := (D t).topology; π₂.obj.IsIrreducible)
    (hσ₁ : letI := (D b).topology; σ₁.obj.IsIrreducible)
    (hσ₂ : letI := (D t).topology; σ₂.obj.IsIrreducible)
    (hJ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 N) hn (D N) ε
      (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m hA
      (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h π₁ π₂) ω J)
    (hσ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 N) hn (D N) ε
      (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m' hA
      (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂) ω' σ)
    (hsub : letI := (D N).topology; σ.obj.IsSubquotient J.obj) :
    letI := (D b).topology
    IsKPWeaklyEquivalent (inl (𝒢 b)) (projection (𝒢 b)) (D b).continuous_projection
      (projection_inl (𝒢 b)) n hn ε σ₁ π₁ := by
  have hcl := hfac _ Nat.zero_lt_two m' m _ _
    (blockPairFamily_isIrreducible hb ht h σ₁ σ₂ hσ₁ hσ₂)
    (blockPairFamily_isIrreducible hb ht h π₁ π₂ hπ₁ hπ₂) ω' ω J
    (isGenuineMetaplecticTensorProduct_of_isSubquotient hσ hJ hsub) hJ (0 : Fin 2)
  unfold kpWeakClassOf KPWeakClass at hcl
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp hcl).2)

omit [NeZero n] in
/-- Let `Δ = [a, b]_ρ` be a cuspidal segment, `0 < q`, and let `J` be a metaplectic tensor product
`(Z₁ ⊗ Z₂)_ω` along `(q · rank, t)` of a representation `Z₁ = Z([a, a + q - 1]_ρ)_{ω₁}` and an
irreducible `Z₂`. If an irreducible subquotient `σ` of `J` is a metaplectic tensor product
`(σ₁ ⊗ σ₂)_{ω'}` of irreducible representations, then the weak class of `ρν_ρ^a` lies in every weak
cuspidal support of `σ₁`. -/
theorem IsKPSegmentSocle.mem_isKPWeakCuspidalSupport_of_tensor
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {q t : ℕ} (hq : 0 < q) (hb : 0 < q * Δ.val.rank) (ht : 0 < t)
    (h : q * Δ.val.rank + t = Δ.val.degree)
    {ω₁ : Subgroup.center (𝒢 (q * Δ.val.rank)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} (𝒢 (q * Δ.val.rank)) (D (q * Δ.val.rank)).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial q hq) ω₁ Z₁)
    {Z₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε}
    (hZ₂ : letI := (D t).topology; Z₂.obj.IsIrreducible)
    {J σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε
      (BlockShape.ofPair (q * Δ.val.rank) t hb ht h)}
    {m m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair (q * Δ.val.rank) t hb ht h)
        (fun l => K ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).size l)) H c)
      (𝒢 Δ.val.degree) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).leviEmbedding F)}
    {ω ω' : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    (hJ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair (q * Δ.val.rank) t hb ht h) n
      (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
      (fun l => K ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).size l)) H c m hA
      (fun l => D ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h Z₁ Z₂) ω J)
    {σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 (q * Δ.val.rank)) (D (q * Δ.val.rank)).topology ε}
    {σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε}
    (hσ₁ : letI := (D (q * Δ.val.rank)).topology; σ₁.obj.IsIrreducible)
    (hσ₂ : letI := (D t).topology; σ₂.obj.IsIrreducible)
    (hsub : letI := (D Δ.val.degree).topology; σ.obj.IsSubquotient J.obj)
    (hσ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair (q * Δ.val.rank) t hb ht h) n
      (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
      (fun l => K ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).size l)) H c m' hA
      (fun l => D ((BlockShape.ofPair (q * Δ.val.rank) t hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂) ω' σ)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε σ₁ S) :
    kpWeakClassOf hn K H c D ε (Δ.val.member 0)
      (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) ∈ S := by
  exact IsKPSegmentSocle.member_zero_mem_initial hfac Δ hq hZ₁
    (IsKPWeakCuspidalSupport.of_isKPWeaklyEquivalent
      (isKPWeaklyEquivalent_fst_of_isSubquotient hfac hb ht h hZ₁.choose_spec.choose_spec.2.1 hZ₂
        hσ₁ hσ₂ hJ hσ hsub) hS)

/-- A property of the two-block compositions `(b, t)` of `N = l · r` holds for all of them if it
holds for the compositions `(q · r, (l - q) · r)` with `0 < q < l` and for those with `r ∤ b`. -/
theorem forall_pair_cases_of_dvd {N r l : ℕ} (hN : N = l * r)
    {P : ∀ b t : ℕ, 0 < b → 0 < t → b + t = N → Prop}
    (hdvd : ∀ q : ℕ, 0 < q → q < l → ∀ (hb : 0 < q * r) (ht : 0 < (l - q) * r)
      (h : q * r + (l - q) * r = N), P (q * r) ((l - q) * r) hb ht h)
    (hnd : ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = N), ¬ r ∣ b → P b t hb ht h) :
    ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = N), P b t hb ht h := by
  intro b t hb ht h
  by_cases hd : r ∣ b
  · obtain ⟨q, hqb⟩ := hd
    obtain rfl : b = q * r := hqb.trans (Nat.mul_comm _ _)
    have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hb
    have h' : q * r + t = l * r := h.trans hN
    have hqm : q < l := by
      by_contra hc
      have := Nat.mul_le_mul_right r (Nat.le_of_not_lt hc)
      omega
    obtain rfl : t = (l - q) * r := by
      rw [Nat.sub_mul]
      omega
    exact hdvd q hq hqm hb ht h
  · exact hnd b t hb ht h hd

omit [NeZero n] in
/-- Along a two-block composition `(b, t)` of `deg Δ` whose first block size `b` is not a
multiple of the base rank of `Δ`, the normalized Jacquet module of `Z(Δ)_ω` has no irreducible
subquotient. -/
theorem IsKPSegmentSocle.not_isSubquotient_kpNormalizedJacquet_of_not_dvd
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = Δ.val.degree) (hdvd : ¬ Δ.val.rank ∣ b)
    {σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε
      (BlockShape.ofPair b t hb ht h)}
    (hσ : letI := (D Δ.val.degree).topology; σ.obj.IsIrreducible)
    (hsub : letI := (D Δ.val.degree).topology;
      σ.obj.IsSubquotient
        ((kpNormalizedJacquet (𝒢 Δ.val.degree) (D Δ.val.degree) hn ε
          (BlockShape.ofPair b t hb ht h)).obj Z).obj) : False := by
  let : TopologicalSpace (𝒢 Δ.val.degree).Extension := (D Δ.val.degree).topology
  have hsoc := hZ.choose_spec.choose_spec.2
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D Δ.val.degree) hn
    ε Δ.val.shape Δ.val.length_pos _ H c hZ.choose hA _ _
    (KPCuspidalSegment.factors_quasicuspidal Δ) ω hZ.choose_spec.choose
    hZ.choose_spec.choose_spec.1
  obtain ⟨f, hf⟩ := SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc
  have hJ := kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd (𝒢 Δ.val.degree)
    (D Δ.val.degree) hn Δ.val.shape (BlockShape.ofPair b t hb ht h) (fun _ => dvd_refl _)
    ⟨(0 : Fin 2), hdvd⟩ ε hZ.choose_spec.choose Z hcusp
    (SmoothRep.isSubquotient_iff_exists.mpr ⟨Z.obj, f, 𝟙 Z.obj, hf, Function.surjective_id⟩)
  exact not_subsingleton_of_isSubquotient_of_isIrreducible hσ hsub hJ

/-- The case `b = q · rank` of `KPProductCalculus.kpSegmentHeadSupportFor`: for `0 < q < length`
and the composition `(q · rank, (length - q) · rank)` of `deg Δ`, the weak class of `ρν_ρ^a` lies
in every weak cuspidal support of the first factor `σ₁` of an irreducible subquotient
`(σ₁ ⊗ σ₂)_{ω'}` of the normalized Jacquet module of `Z(Δ)_ω`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_of_dvd
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    {q : ℕ} (hq : 0 < q) (hqm : q < Δ.val.length)
    {ω₁ : Subgroup.center (𝒢 (q * Δ.val.rank)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} (𝒢 (q * Δ.val.rank)) (D (q * Δ.val.rank)).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial q hq) ω₁ Z₁)
    {ω₂ : Subgroup.center (𝒢 ((Δ.val.length - q) * Δ.val.rank)).Extension →* ℂˣ}
    {Z₂ : KPGenuineSmoothRep.{u, u} (𝒢 ((Δ.val.length - q) * Δ.val.rank))
      (D ((Δ.val.length - q) * Δ.val.rank)).topology ε}
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.terminal q hqm) ω₂ Z₂)
    (hb : 0 < q * Δ.val.rank)
    (ht : 0 < (Δ.val.length - q) * Δ.val.rank)
    (h : q * Δ.val.rank + (Δ.val.length - q) * Δ.val.rank = Δ.val.degree)
    {σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε
      (BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank) hb ht h)}
    {σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 (q * Δ.val.rank)) (D (q * Δ.val.rank)).topology ε}
    {σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 ((Δ.val.length - q) * Δ.val.rank))
      (D ((Δ.val.length - q) * Δ.val.rank)).topology ε}
    {m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle
        (BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank) hb ht h)
        (fun l => K ((BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank)
          hb ht h).size l)) H c)
      (𝒢 Δ.val.degree) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank) hb ht
        h).leviEmbedding F)}
    {ω' : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    (hσ₁ : letI := (D (q * Δ.val.rank)).topology; σ₁.obj.IsIrreducible)
    (hσ₂ : letI := (D ((Δ.val.length - q) * Δ.val.rank)).topology; σ₂.obj.IsIrreducible)
    (hsub : letI := (D Δ.val.degree).topology;
      σ.obj.IsSubquotient
        ((kpNormalizedJacquet (𝒢 Δ.val.degree) (D Δ.val.degree) hn ε
          (BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank) hb ht
            h)).obj Z).obj)
    (hσ : IsGenuineMetaplecticTensorProduct
      (BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank) hb ht h) n
      (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
      (fun l => K ((BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank)
        hb ht h).size l)) H c m hA
      (fun l => D ((BlockShape.ofPair (q * Δ.val.rank) ((Δ.val.length - q) * Δ.val.rank)
        hb ht h).size l)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂) ω' σ)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε σ₁ S) :
    kpWeakClassOf hn K H c D ε (Δ.val.member 0)
      (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1) ∈ S := by
  have hT := Δ.val.split_jacquet_tensor hn hA K H c ε D q (Δ.val.length - q) hq
    (Nat.sub_pos_of_lt hqm) (Nat.add_sub_cancel' hqm.le) Δ.val.start (Δ.val.start + q) rfl rfl
    (fun hs B => hcalc.mapData _ hs B) hcalc.skew hcalc.radical hcalc.torus Δ.property.1.1
    Δ.property.1.2 Δ.val.exponent Δ.property.2 (Or.inl rfl) ω Z hZ ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ m
  exact IsKPSegmentSocle.mem_isKPWeakCuspidalSupport_of_tensor hfac Δ hq hb ht h hZ₁
    hZ₂.choose_spec.choose_spec.2.1 hT hσ₁ hσ₂ hsub hσ hS

/-- `KPSegmentHeadSupportFor` holds for a family with the product calculus, the factor recovery
of metaplectic tensor products and representations `Z(Δ)_ω` for all cuspidal segments. -/
theorem KPProductCalculus.kpSegmentHeadSupportFor (hcalc : KPProductCalculus hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hex : ∀ Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      ∃ (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ)
        (Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε),
        IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    KPSegmentHeadSupportFor hn hA K H c D ε := by
  intro Δ ω Z hZ
  refine forall_pair_cases_of_dvd (N := Δ.val.degree) (r := Δ.val.rank) (l := Δ.val.length) rfl
    ?_ ?_
  · intro q hq hqm hb ht h σ σ₁ σ₂ m ω' hσ₁ hσ₂ hsub hσ S hS
    have e₁ := hex ⟨Δ.val.initial q hq, Δ.property⟩
    have e₂ := hex ⟨Δ.val.terminal q hqm, Δ.property⟩
    exact hcalc.mem_isKPWeakCuspidalSupport_of_dvd hfac Δ hZ hq hqm e₁.choose_spec.choose_spec
      e₂.choose_spec.choose_spec hb ht h hσ₁ hσ₂ hsub hσ hS
  · intro b t hb ht h hdvd σ σ₁ σ₂ m ω' hσ₁ hσ₂ hsub hσ S hS
    exact (IsKPSegmentSocle.not_isSubquotient_kpNormalizedJacquet_of_not_dvd Δ hZ hb ht h hdvd
      hσ.1 hsub).elim

end Calculus

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- `KPSegmentHeadSupportFor` holds for the Kazhdan–Patterson covers. -/
theorem kpSegmentHeadSupportFor :
    KPSegmentHeadSupportFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε :=
  (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D
    ε).kpSegmentHeadSupportFor (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    fun Δ => (KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
      kpSegmentSocleHead Δ).imp fun _ hω => hω.imp fun _ hZL => hZL.elim fun _ h => h.1

end Family

end Langlands.KazhdanPatterson

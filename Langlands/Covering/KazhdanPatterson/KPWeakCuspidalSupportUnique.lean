import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform
import Langlands.Covering.KazhdanPatterson.KPConjugateFactorClasses
import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof
import Langlands.Covering.KazhdanPatterson.KPProductWeakSupport

/-! # Uniqueness of the weak cuspidal support

Let `π` be an irreducible genuine representation of the cover of `GL_r(F)` that embeds into the
normalized induction of an irreducible quasicuspidal metaplectic tensor product
`(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` along a block shape `B` of `r`, with blocks of any sizes. Then every weak
cuspidal support of `π` equals the multiset `[ρ₁] + ⋯ + [ρₖ]` of weak equivalence classes
(`IsKPWeakCuspidalSupport.eq_of_datum`). In particular an irreducible representation has at most
one weak cuspidal support (`IsKPWeakCuspidalSupport.unique`).

This is the uniqueness of the weak cuspidal support `WCusp(π)` of Kaplan, Lapid and Zou, §5.4,
which follows from the uniqueness of the cuspidal pair up to association (their Proposition 5.6,
`kpCuspidalSupport`) and from the description of the Weyl conjugates of a metaplectic tensor
product (their Proposition 4.13, in the form `kpWeakClassOf_eq_of_conjugate`): the factors of a
conjugate are the permuted factors up to weak equivalence. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open CuspidalSupport
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The multiset `[ρ₁] + ⋯ + [ρₖ]` of the weak equivalence classes of a family of irreducible
genuine representations `ρᵢ` over the blocks of a block shape `B`. -/
def kpWeakClassMultiset {r : ℕ} (B : BlockShape r)
    (ρs : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hρs : ∀ i, letI := (D (B.size i)).topology; (ρs i).obj.IsIrreducible) :
    Multiset (KPWeakClass hn K H c D ε) :=
  Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val

/-- If an irreducible `π` embeds into the normalized induction along a block shape `B` of an
irreducible quasicuspidal metaplectic tensor product `(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω`, then `[ρ₁] + ⋯ + [ρₖ]` is
a weak cuspidal support of `π`. -/
theorem isKPWeakCuspidalSupport_of_datum {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (ρs : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hρs : ∀ i, letI := (D (B.size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hρ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB ρs ω ρ)
    (hcusp : letI := (D r).topology
      IsKPLeviQuasicuspidal (𝒢 r) (D r) hn B ρ.obj.representation)
    (hsub : letI := (D r).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj ρ).obj) :
    IsKPWeakCuspidalSupport hn hA K H c D ε π (kpWeakClassMultiset hn K H c D ε B ρs hρs) :=
  ⟨B, hB, m, ω, ρs, hρs, ρ, hρ, hcusp, hsub, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Uniqueness of the weak cuspidal support: if an irreducible `π` embeds into the normalized
induction along a block shape `B` of an irreducible quasicuspidal metaplectic tensor product
`(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω`, then every weak cuspidal support of `π` equals `[ρ₁] + ⋯ + [ρₖ]`. -/
theorem IsKPWeakCuspidalSupport.eq_of_datum {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hπ : letI := (D r).topology; π.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (ρs : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hρs : ∀ i, letI := (D (B.size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hρ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB ρs ω ρ)
    (hcusp : letI := (D r).topology
      IsKPLeviQuasicuspidal (𝒢 r) (D r) hn B ρ.obj.representation)
    (hsub : letI := (D r).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj ρ).obj)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε π S) :
    S = kpWeakClassMultiset hn K H c D ε B ρs hρs := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨C, hC, m'', ω'', ρs'', hρs'', ρ'', hρ'', hcusp'', hsub'', rfl⟩ := hS
  -- the two cuspidal data of `π` are associated
  have hcommon : ∃ τ : SmoothRep.{0, u, u} ℂ (𝒢 r).Extension,
      τ.IsIrreducible ∧
        SmoothRep.IsSubquotient τ ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj ρ).obj ∧
        SmoothRep.IsSubquotient τ ((kpNormalizedInduction (𝒢 r) (D r) hn ε C).obj ρ'').obj :=
    ⟨π.obj, hπ, SmoothRep.IsSubrepresentation.isSubquotient hsub,
      SmoothRep.IsSubrepresentation.isSubquotient hsub''⟩
  have hassoc : KPCuspidalDataAssociated (𝒢 r) (D r) B C ρ.obj ρ''.obj :=
    (((kpCuspidalSupport F r n (𝒢 r) (D r) hn ε).2 _ C ρ ρ'' hρ.1 hcusp
      hρ''.1 hcusp'').out 3 1).mp hcommon
  obtain ⟨w, g, hw, hgL, ⟨E⟩⟩ := hassoc
  -- the permutation `w` conjugates the standard Levi of `B` onto that of `C`
  have hconj : ConjugatesLevi (F := F) B C w := by
    unfold ConjugatesLevi
    ext x
    rw [Subgroup.mem_map_equiv]
    change (permutation r F w)⁻¹ * x * permutation r F w ∈ B.leviSubgroup F ↔
      x ∈ C.leviSubgroup F
    obtain ⟨y, rfl⟩ := projection_surjective (𝒢 r) x
    have hy := hgL y
    change projection (𝒢 r) y ∈ C.leviSubgroup F ↔
      projection (𝒢 r) (g⁻¹ * y * g) ∈ B.leviSubgroup F at hy
    rw [map_mul, map_mul, map_inv, hw] at hy
    exact hy.symm
  -- the factors of the two data agree along the block map of `w`
  have hcl := kpWeakClassOf_eq_of_conjugate hn K H c D ε hA B C m m'' hB hC hconj g hw hgL ρs
    ρs'' hρs hρs'' ω ω'' ρ ρ'' hρ hρ'' E
  let e : Fin B.length ≃ Fin C.length :=
    Equiv.ofBijective _ (TotalConjugatingCount.blockMap_bijective hconj)
  calc Multiset.map (fun j => kpWeakClassOf hn K H c D ε (ρs'' j) (hρs'' j)) Finset.univ.val
      = Multiset.map (fun j => kpWeakClassOf hn K H c D ε (ρs'' j) (hρs'' j))
          (Multiset.map e Finset.univ.val) := by
        rw [Multiset.map_univ_val_equiv]
    _ = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val := by
        rw [Multiset.map_map]
        congr 1
        funext i
        exact (hcl i).symm

/-- An irreducible genuine representation has at most one weak cuspidal support. -/
theorem IsKPWeakCuspidalSupport.unique {r : ℕ}
    {π : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hπ : letI := (D r).topology; π.obj.IsIrreducible)
    {S T : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε π S)
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε π T) : S = T := by
  obtain ⟨B, hB, m, ω, ρs, hρs, ρ, hρ, hcusp, hsub, rfl⟩ := hS
  exact (IsKPWeakCuspidalSupport.eq_of_datum hn hA K H c D ε B hB π hπ m ω ρs hρs ρ hρ hcusp
    hsub hT).symm

end Family

section Products

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Let `C` be a nonempty block shape of `r`, refined by nonempty shapes `S i` with blocks of any
sizes. Let `φ i l` be irreducible quasicuspidal genuine representations of the covers of the
refined blocks, `I i` a product of `(φ i l)_l` along `S i`, `X i` an irreducible
subrepresentation of `I i`, `P` a product of `(X i)_i` along `C` at `ω` and `π` an irreducible
subrepresentation of `P`. Then every weak cuspidal support of `π` is the multiset of the weak
classes of the concatenated family `(φ i l)_(i, l)`. -/
theorem KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten_anySizes
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {C : BlockShape r} {hC : 0 < C.length}
    {S : Geometric.BlockRefinement C} {hS : ∀ i, 0 < (S i).length}
    {φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
      KPGenuineSmoothRep.{u, u} ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)).topology ε}
    (hφ : ∀ i l, letI := (D ((S i).size l)).topology; (φ i l).obj.IsIrreducible)
    (hφc : ∀ i l, letI := (D ((S i).size l)).topology
      IsKPQuasicuspidal ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)) hn (φ i l).obj.representation)
    {X : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hX : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible)
    {ωS : ∀ i, Subgroup.center ((K (C.size i)).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {I : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hI : ∀ i, IsKPInducedProduct hn hA K H c D ε (S i) (hS i) (φ i) (ωS i) (I i))
    (hXI : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsSubrepresentation (I i).obj)
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε C hC X ω P)
    {π : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hπ : letI := (D r).topology; π.obj.IsIrreducible)
    (hπP : letI := (D r).topology; π.obj.IsSubrepresentation P.obj)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε π T) :
    T = Multiset.map (fun k : Fin (C.flatten S).length => kpWeakClassOf hn K H c D ε
      (φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
      (hφ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)) Finset.univ.val := by
  have hB : 0 < (C.flatten S).length := flatten_length_pos hC hS
  obtain ⟨m₀, hm₀⟩ := hcalc.mapData r hr C
  obtain ⟨hgen, hsc⟩ := hP.blockScalar m₀ hm₀ hr hX hcalc.skew hcalc.radical (hcalc.torus r)
  have hXsc : ∀ i a, kpScalarPowerValue (X i) a = ∏ l, kpScalarPowerValue (φ i l) a := by
    intro i a
    obtain ⟨mi, hmi⟩ := hcalc.mapData (C.size i) (C.positive i) (S i)
    rw [(hI i).kpScalarPowerValue_of_isSubrepresentation (hX i) (hXI i) a]
    exact ((hI i).blockScalar mi hmi (C.positive i) (hφ i) hcalc.skew hcalc.radical
      (hcalc.torus _)).2 a
  obtain ⟨Q, hQ⟩ := hcalc.exists_isKPInducedProduct hr (C.flatten S) hB
    (π := fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
    (fun k => hφ _ _) hgen (fun a => by
      rw [hsc a, prod_kpBlockScalar_flatten]
      exact Finset.prod_congr rfl fun i _ => hXsc i a)
  have hPQ := (hcalc.assoc.isKPInducedProduct hφ hX hI hP hQ).1 hXI
  obtain ⟨mB, τB, hτB, ⟨eQ⟩⟩ := hQ
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D r) hn ε
    (C.flatten S) hB _ H c mB hA _ _ (fun k => hφc _ _) ω τB hτB
  have hsub : letI := (D r).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        (C.flatten S)).obj τB).obj := by
    let := (D r).topology
    obtain ⟨f, hf⟩ := hπP
    obtain ⟨g, hg⟩ := hPQ
    refine SmoothRep.IsSubrepresentation.trans_iso ⟨f ≫ g, ?_⟩
      ((ObjectProperty.ι _).mapIso eQ.symm)
    rw [SmoothRep.hom_comp]
    exact hg.comp hf
  exact IsKPWeakCuspidalSupport.eq_of_datum hn hA K H c D ε (C.flatten S) hB π hπ mB ω _
    (fun _ => hφ _ _) τB hτB hcusp hsub hT

/-- In the situation of `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten_anySizes`, every
class in a weak cuspidal support of `π` is the weak class of some `φ i l`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten_anySizes
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {C : BlockShape r} {hC : 0 < C.length}
    {S : Geometric.BlockRefinement C} {hS : ∀ i, 0 < (S i).length}
    {φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
      KPGenuineSmoothRep.{u, u} ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)).topology ε}
    (hφ : ∀ i l, letI := (D ((S i).size l)).topology; (φ i l).obj.IsIrreducible)
    (hφc : ∀ i l, letI := (D ((S i).size l)).topology
      IsKPQuasicuspidal ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)) hn (φ i l).obj.representation)
    {X : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hX : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible)
    {ωS : ∀ i, Subgroup.center ((K (C.size i)).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {I : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hI : ∀ i, IsKPInducedProduct hn hA K H c D ε (S i) (hS i) (φ i) (ωS i) (I i))
    (hXI : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsSubrepresentation (I i).obj)
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε C hC X ω P)
    {π : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hπ : letI := (D r).topology; π.obj.IsIrreducible)
    (hπP : letI := (D r).topology; π.obj.IsSubrepresentation P.obj)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε π T) {x : KPWeakClass hn K H c D ε}
    (hx : x ∈ T) :
    ∃ i l, kpWeakClassOf hn K H c D ε (φ i l) (hφ i l) = x := by
  rw [hcalc.isKPWeakCuspidalSupport_eq_flatten_anySizes hr hφ hφc hX hI hXI hP hπ hπP hT] at hx
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨_, _, rfl⟩

/-- Let `X` be an irreducible product of `(Ya, Yb)` along the pair shape `(a, b)`, where `Ya`
and `Yb` are irreducible subrepresentations of products `Ia` and `Ib` of irreducible
quasicuspidal representations `φa l` and `φb l` along shapes `Sa` and `Sb` with blocks of any
sizes. Every class in a weak cuspidal support of `X` is the weak class of some `φa l` or of some
`φb l`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_pair_anySizes
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    {Sa : BlockShape a} {Sb : BlockShape b} (hSa : 0 < Sa.length) (hSb : 0 < Sb.length)
    {φa : ∀ l : Fin Sa.length, KPGenuineSmoothRep.{u, u}
      ((K (Sa.size l)).pointwiseMul (determinantTwist H c)) (D (Sa.size l)).topology ε}
    {φb : ∀ l : Fin Sb.length, KPGenuineSmoothRep.{u, u}
      ((K (Sb.size l)).pointwiseMul (determinantTwist H c)) (D (Sb.size l)).topology ε}
    (hφa : ∀ l, letI := (D (Sa.size l)).topology; (φa l).obj.IsIrreducible)
    (hφb : ∀ l, letI := (D (Sb.size l)).topology; (φb l).obj.IsIrreducible)
    (hφac : ∀ l, letI := (D (Sa.size l)).topology
      IsKPQuasicuspidal ((K (Sa.size l)).pointwiseMul (determinantTwist H c)) (D (Sa.size l)) hn
        (φa l).obj.representation)
    (hφbc : ∀ l, letI := (D (Sb.size l)).topology
      IsKPQuasicuspidal ((K (Sb.size l)).pointwiseMul (determinantTwist H c)) (D (Sb.size l)) hn
        (φb l).obj.representation)
    {ωa : Subgroup.center ((K a).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωb : Subgroup.center ((K b).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Ya Ia : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c))
      (D a).topology ε}
    {Yb Ib : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c))
      (D b).topology ε}
    (hIa : IsKPInducedProduct hn hA K H c D ε Sa hSa φa ωa Ia)
    (hIb : IsKPInducedProduct hn hA K H c D ε Sb hSb φb ωb Ib)
    (hYa : letI := (D a).topology; Ya.obj.IsIrreducible ∧ Ya.obj.IsSubrepresentation Ia.obj)
    (hYb : letI := (D b).topology; Yb.obj.IsIrreducible ∧ Yb.obj.IsSubrepresentation Ib.obj)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hXp : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h Ya Yb) ω X)
    (hX : letI := (D N).topology; X.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε X T) {x : KPWeakClass hn K H c D ε}
    (hx : x ∈ T) :
    (∃ l, kpWeakClassOf hn K H c D ε (φa l) (hφa l) = x) ∨
      ∃ l, kpWeakClassOf hn K H c D ε (φb l) (hφb l) = x := by
  have hN : 0 < N := h ▸ Nat.add_pos_left ha _
  have hXX : letI := (D N).topology; X.obj.IsSubrepresentation X.obj := by
    let := (D N).topology
    exact SmoothRep.isSubrepresentation_self _
  obtain ⟨i, l, hk⟩ := hcalc.mem_isKPWeakCuspidalSupport_flatten_anySizes hN
    (C := BlockShape.ofPair a b ha hb h) (hC := Nat.zero_lt_two)
    (S := blockPairFamily (T := BlockShape) ha hb h Sa Sb)
    (hS := by intro i; fin_cases i; exacts [hSa, hSb])
    (φ := Fin.cons (α := fun i =>
        ∀ l : Fin (blockPairFamily (T := BlockShape) ha hb h Sa Sb i).length,
        KPGenuineSmoothRep.{u, u} ((K ((blockPairFamily (T := BlockShape) ha hb h Sa Sb i).size
          l)).pointwiseMul (determinantTwist H c))
          (D ((blockPairFamily (T := BlockShape) ha hb h Sa Sb i).size l)).topology ε)
      φa (Fin.cons φb finZeroElim))
    (ωS := blockPairFamily (T := fun s =>
      Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) ha hb h ωa ωb)
    (I := blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h Ia Ib)
    (by intro i; fin_cases i; exacts [hφa, hφb])
    (by intro i; fin_cases i; exacts [hφac, hφbc])
    (by intro i; fin_cases i; exacts [hYa.1, hYb.1])
    (by intro i; fin_cases i; exacts [hIa, hIb])
    (by intro i; fin_cases i; exacts [hYa.2, hYb.2])
    hXp hX hXX hT hx
  revert l hk
  fin_cases i
  exacts [fun l hk => Or.inl ⟨l, hk⟩, fun l hk => Or.inr ⟨l, hk⟩]

/-- Let `Δ₁` and `Δ₂` be cuspidal segments, whose bases may have different ranks, let `Y` and
`Y'` be representations `Z(Δ₁)` and `Z(Δ₂)`, and let `X` be an irreducible product of `(Y, Y')`
along `(deg Δ₁, deg Δ₂)`. Every class in a weak cuspidal support of `X` is the weak class of a
member of `Δ₁` or of a member of `Δ₂`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_anyRanks
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Y : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Y' : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    (hY : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Y)
    (hY' : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Y')
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hXp : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₁.val.degree_pos Δ₂.val.degree_pos h Y Y') ω X)
    (hX : letI := (D N).topology; X.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε X T) {x : KPWeakClass hn K H c D ε}
    (hx : x ∈ T) :
    (∃ l : Fin Δ₁.val.shape.length, kpWeakClassOf hn K H c D ε (Δ₁.val.factors l)
        (KPSegment.member_isIrreducible Δ₁.val l Δ₁.property.1.1) = x) ∨
      ∃ l : Fin Δ₂.val.shape.length, kpWeakClassOf hn K H c D ε (Δ₂.val.factors l)
        (KPSegment.member_isIrreducible Δ₂.val l Δ₂.property.1.1) = x :=
  (IsKPSegmentSocle.exists_isKPInducedProduct hY).elim fun I₁ hI₁ =>
    (IsKPSegmentSocle.exists_isKPInducedProduct hY').elim fun I₂ hI₂ =>
      hcalc.mem_isKPWeakCuspidalSupport_pair_anySizes
        (Sa := Δ₁.val.shape) (Sb := Δ₂.val.shape) (φa := Δ₁.val.factors)
        (φb := Δ₂.val.factors) (ωa := ω₁) (ωb := ω₂) (Ya := Y) (Ia := I₁) (Yb := Y') (Ib := I₂)
        Δ₁.val.degree_pos Δ₂.val.degree_pos h Δ₁.val.length_pos Δ₂.val.length_pos
        (fun l => KPSegment.member_isIrreducible Δ₁.val l Δ₁.property.1.1)
        (fun l => KPSegment.member_isIrreducible Δ₂.val l Δ₂.property.1.1)
        (KPCuspidalSegment.factors_quasicuspidal Δ₁) (KPCuspidalSegment.factors_quasicuspidal Δ₂)
        hI₁.1 hI₂.1 hI₁.2 hI₂.2 hXp hX hT hx

/-- An irreducible product `X` of representations `Z(Δ₁)` and `Z(Δ₂)` of two cuspidal segments,
whose bases may have different ranks, satisfies `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X`. -/
theorem KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Y : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Y' : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    (hY : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Y)
    (hY' : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Y')
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hXp : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₁.val.degree_pos Δ₂.val.degree_pos h Y Y') ω X)
    (hX : letI := (D N).topology; X.obj.IsIrreducible) :
    KPWeakSupportInSegmentMembers Δ₁ Δ₂ X := fun _ hT _ hx =>
  hcalc.mem_isKPWeakCuspidalSupport_segmentPair_anyRanks Δ₁ Δ₂ h hY hY' hXp hX hT hx

end Products

end Langlands.KazhdanPatterson

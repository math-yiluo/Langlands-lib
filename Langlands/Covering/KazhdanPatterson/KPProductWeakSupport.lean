import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalWeakSupport
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform

/-! # Weak cuspidal supports of products of subrepresentations of cuspidal inductions

Let `X i` be irreducible subrepresentations of products `I i` of irreducible quasicuspidal
genuine representations `φ i l` of covers of `GL_d(F)` along shapes `S i`, and let `π` be an
irreducible subrepresentation of a product of `(X i)_i` along a shape `C`. By associativity of
products, `π` embeds into a product of the concatenated family `(φ i l)_(i, l)` along the
flattened shape, so every weak cuspidal support of `π` is the multiset of the weak classes of
the `φ i l` (`KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten`). The two-block case
(`KPProductCalculus.mem_isKPWeakCuspidalSupport_pair`) is specialized to products of
representations `Z(Δ₁)` and `Z(Δ₂)` of two cuspidal segments
(`KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair`): every class in a weak cuspidal
support of an irreducible product of `Z(Δ₁)` and `Z(Δ₂)` is the weak class of a member of `Δ₁`
or of `Δ₂`; `KPWeakSupportInSegmentMembers` names this property. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u u₁ u₂ u₃

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [NeZero n] in
/-- The product of the block scalars of a concatenated family along a flattened shape is the
double product of the scalar power values of its members. -/
theorem prod_kpBlockScalar_flatten {r : ℕ} (C : BlockShape r)
    (S : Geometric.BlockRefinement C)
    (φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
      KPGenuineSmoothRep.{u, u} ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)).topology ε) (a : Fˣ) :
    ∏ k, kpBlockScalar (C.flatten S)
        (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) a k =
      ∏ i, ∏ l, kpScalarPowerValue (φ i l) a := by
  refine (Fintype.prod_equiv finSigmaFinEquiv.symm _
    (fun p : Σ i : Fin C.length, Fin (S i).length => kpScalarPowerValue (φ p.1 p.2) a)
    (fun _ => rfl)).trans ?_
  exact Fintype.prod_sigma _

/-- A flattened shape of a nonempty shape refined by nonempty shapes is nonempty. -/
theorem flatten_length_pos {r : ℕ} {C : BlockShape r} (hC : 0 < C.length)
    {S : Geometric.BlockRefinement C} (hS : ∀ i, 0 < (S i).length) :
    0 < (C.flatten S).length := by
  show 0 < ∑ i, (S i).length
  exact Finset.sum_pos (fun i _ => hS i) ⟨⟨0, hC⟩, Finset.mem_univ _⟩

/-- Let `C` be a nonempty block shape of `r`, refined by nonempty shapes `S i` all of whose
blocks have size `d`. Let `φ i l` be irreducible quasicuspidal genuine representations of the
covers of the refined blocks, `I i` a product of `(φ i l)_l` along `S i`, `X i` an irreducible
subrepresentation of `I i`, `P` a product of `(X i)_i` along `C` at `ω` and `π` an irreducible
subrepresentation of `P`. Then every weak cuspidal support of `π` is the multiset of the weak
classes of the concatenated family `(φ i l)_(i, l)`. -/
theorem KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {r d : ℕ} (hr : 0 < r) (hd : 0 < d) {C : BlockShape r} {hC : 0 < C.length}
    {S : Geometric.BlockRefinement C} {hS : ∀ i, 0 < (S i).length}
    (hSd : ∀ i l, (S i).size l = d)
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
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd (C.flatten S) hB
    (fun _ => hSd _ _) π hπ mB ω _ (fun _ => hφ _ _) τB hτB hcusp hsub hT

/-- In the situation of `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten`, every class in a
weak cuspidal support of `π` is the weak class of some `φ i l`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {r d : ℕ} (hr : 0 < r) (hd : 0 < d) {C : BlockShape r} {hC : 0 < C.length}
    {S : Geometric.BlockRefinement C} {hS : ∀ i, 0 < (S i).length}
    (hSd : ∀ i l, (S i).size l = d)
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
  rw [hcalc.isKPWeakCuspidalSupport_eq_flatten hfac hr hd hSd hφ hφc hX hI hXI hP hπ hπP hT] at hx
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨_, _, rfl⟩

omit [NeZero n] in
/-- A representation `Z(Δ)_ω` is irreducible and is a subrepresentation of a product of the
members of `Δ` along the segment shape, at `ω`. -/
theorem IsKPSegmentSocle.exists_isKPInducedProduct
    {Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε}
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    ∃ I : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε,
      IsKPInducedProduct hn hA K H c D ε Δ.shape Δ.length_pos Δ.factors ω I ∧
        (letI := (D Δ.degree).topology;
          Z.obj.IsIrreducible ∧ Z.obj.IsSubrepresentation I.obj) := by
  obtain ⟨m, τ, hτ, hsoc⟩ := hZ
  refine ⟨_, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ, ?_⟩
  let := (D Δ.degree).topology
  exact ⟨hsoc.1, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc⟩

/-- Let `X` be an irreducible product of `(Ya, Yb)` along the pair shape `(a, b)`, where
`Ya` and `Yb` are irreducible subrepresentations of products `Ia` and `Ib` of irreducible
quasicuspidal representations `φa l` and `φb l` of covers of the same `GL_d(F)` along shapes
`Sa` and `Sb`. Every class in a weak cuspidal support of `X` is the weak class of some `φa l`
or of some `φb l`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_pair
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {a b N d : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (hd : 0 < d)
    {Sa : BlockShape a} {Sb : BlockShape b} (hSa : 0 < Sa.length) (hSb : 0 < Sb.length)
    (hSad : ∀ l, Sa.size l = d) (hSbd : ∀ l, Sb.size l = d)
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
  obtain ⟨i, l, hk⟩ := hcalc.mem_isKPWeakCuspidalSupport_flatten hfac hN hd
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
    (by intro i; fin_cases i; exacts [hSad, hSbd])
    (by intro i; fin_cases i; exacts [hφa, hφb])
    (by intro i; fin_cases i; exacts [hφac, hφbc])
    (by intro i; fin_cases i; exacts [hYa.1, hYb.1])
    (by intro i; fin_cases i; exacts [hIa, hIb])
    (by intro i; fin_cases i; exacts [hYa.2, hYb.2])
    hXp hX hXX hT hx
  revert l hk
  fin_cases i
  exacts [fun l hk => Or.inl ⟨l, hk⟩, fun l hk => Or.inr ⟨l, hk⟩]

omit [NeZero n] in
/-- The members of a cuspidal segment, as the family over the blocks of its segment shape, are
quasicuspidal. -/
theorem KPCuspidalSegment.factors_quasicuspidal (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (l : Fin Δ.val.shape.length) :
    letI := (D (Δ.val.shape.size l)).topology
    IsKPQuasicuspidal ((K (Δ.val.shape.size l)).pointwiseMul (determinantTwist H c))
      (D (Δ.val.shape.size l)) hn (Δ.val.factors l).obj.representation :=
  KPSegment.member_quasicuspidal hn Δ.val Δ.property.1.2 l

/-- `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair` for the members of two cuspidal
segments `Δ₁` and `Δ₂` whose bases are representations of covers of the same `GL_d(F)`, with
chosen products `I₁ ⊇ Y` and `I₂ ⊇ Y'` of their members along the segment shapes. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_of_induced
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Y : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Y' : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    {I₁ : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {I₂ : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    (hP₁ : IsKPInducedProduct hn hA K H c D ε Δ₁.val.shape Δ₁.val.length_pos Δ₁.val.factors ω₁
      I₁)
    (hP₂ : IsKPInducedProduct hn hA K H c D ε Δ₂.val.shape Δ₂.val.length_pos Δ₂.val.factors ω₂
      I₂)
    (hYI₁ : letI := (D Δ₁.val.degree).topology
      Y.obj.IsIrreducible ∧ Y.obj.IsSubrepresentation I₁.obj)
    (hYI₂ : letI := (D Δ₂.val.degree).topology
      Y'.obj.IsIrreducible ∧ Y'.obj.IsSubrepresentation I₂.obj)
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
        (KPSegment.member_isIrreducible Δ₂.val l Δ₂.property.1.1) = x := by
  exact hcalc.mem_isKPWeakCuspidalSupport_pair hfac (d := Δ₁.val.rank)
    (Sa := Δ₁.val.shape) (Sb := Δ₂.val.shape) (φa := Δ₁.val.factors) (φb := Δ₂.val.factors)
    (ωa := ω₁) (ωb := ω₂) (Ya := Y) (Ia := I₁) (Yb := Y') (Ib := I₂)
    Δ₁.val.degree_pos Δ₂.val.degree_pos h Δ₁.val.rank_pos Δ₁.val.length_pos Δ₂.val.length_pos
    (fun _ => rfl) (fun _ => hrank)
    (fun l => KPSegment.member_isIrreducible Δ₁.val l Δ₁.property.1.1)
    (fun l => KPSegment.member_isIrreducible Δ₂.val l Δ₂.property.1.1)
    (KPCuspidalSegment.factors_quasicuspidal Δ₁) (KPCuspidalSegment.factors_quasicuspidal Δ₂)
    hP₁ hP₂ hYI₁ hYI₂ hXp hX hT hx

/-- Let `Δ₁` and `Δ₂` be cuspidal segments whose bases are representations of covers of the same
`GL_d(F)`, let `Y` and `Y'` be representations `Z(Δ₁)` and `Z(Δ₂)`, and let `X` be an
irreducible product of `(Y, Y')` along `(deg Δ₁, deg Δ₂)`. Every class in a weak cuspidal
support of `X` is the weak class of a member of `Δ₁` or of a member of `Δ₂`. -/
theorem KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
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
  (IsKPSegmentSocle.exists_isKPInducedProduct hY).elim fun _ hI₁ =>
    (IsKPSegmentSocle.exists_isKPInducedProduct hY').elim fun _ hI₂ =>
      hcalc.mem_isKPWeakCuspidalSupport_segmentPair_of_induced hfac Δ₁ Δ₂ hrank h hI₁.1 hI₂.1
        hI₁.2 hI₂.2 hXp hX hT hx


/-- Every class in every weak cuspidal support of `X` is the weak class of a member of `Δ₁` or
of a member of `Δ₂`. -/
def KPWeakSupportInSegmentMembers (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {N : ℕ}
    (X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε) : Prop :=
  ∀ T : Multiset (KPWeakClass hn K H c D ε), IsKPWeakCuspidalSupport hn hA K H c D ε X T →
    ∀ x ∈ T,
      (∃ l : Fin Δ₁.val.shape.length, kpWeakClassOf hn K H c D ε (Δ₁.val.factors l)
          (KPSegment.member_isIrreducible Δ₁.val l Δ₁.property.1.1) = x) ∨
        ∃ l : Fin Δ₂.val.shape.length, kpWeakClassOf hn K H c D ε (Δ₂.val.factors l)
          (KPSegment.member_isIrreducible Δ₂.val l Δ₂.property.1.1) = x

/-- An irreducible product `X` of representations `Z(Δ₁)` and `Z(Δ₂)` of two cuspidal segments
whose bases are representations of covers of the same `GL_d(F)` satisfies
`KPWeakSupportInSegmentMembers Δ₁ Δ₂ X`. -/
theorem KPProductCalculus.kpWeakSupportInSegmentMembers
    (hcalc : KPProductCalculus hn hA K H c D ε) (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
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
    KPWeakSupportInSegmentMembers Δ₁ Δ₂ X :=
  fun _ hT _ hx =>
    hcalc.mem_isKPWeakCuspidalSupport_segmentPair hfac Δ₁ Δ₂ hrank h hY hY' hXp hX hT hx

end Family

end Langlands.KazhdanPatterson

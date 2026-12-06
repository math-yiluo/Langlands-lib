import Langlands.Covering.KazhdanPatterson.KPMultisegmentRegrouping
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPMultisegmentFixedOrdering
import Langlands.Covering.KazhdanPatterson.KPSegmentConstituentWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Group.GL.AdjacentMergeShape

/-! # Ordered products of chosen segment representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- A relation selecting, for each cuspidal segment `Δ`, some genuine representations of the
cover of `GL_{deg Δ}(F)`. -/
abbrev KPSegmentRepresentationChoice {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :=
  ∀ Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε → Prop

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- A choice of segment representations is coherent when every segment has a chosen
representation, the chosen representations are irreducible, any two chosen representations of
the same segment are weakly equivalent, and the choice depends only on the support of the
segment. -/
structure KPSegmentRepresentationChoice.IsCoherent
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) : Prop where
  exists_rep : ∀ Δ, ∃ X, R Δ X
  isIrreducible : ∀ Δ X, R Δ X → letI := (D Δ.val.degree).topology; X.obj.IsIrreducible
  weaklyEquivalent : ∀ Δ X Y, R Δ X → R Δ Y →
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.val.degree).continuous_projection
      (projection_inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c))) n hn ε X Y
  of_support_eq : ∀ Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    Δ.val.support = Γ.val.support → ∀ X Y, HEq X Y → R Δ X → R Γ Y

namespace KPMultisegmentOrdering

/-- `P` is an ordered product along `d`, for the ambient central character `ω`, of
representations chosen by `R` for the successive segments. For a nonempty enumeration it is
the normalized induction along the segment shape of a metaplectic tensor product of chosen
representations; the empty product is a line on which the centre acts by `ω`. -/
def IsProductOf (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (R : KPSegmentRepresentationChoice hn hA K H c D ε)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  (∃ (h : 0 < d.length)
     (π : ∀ i : Fin d.length,
       KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε),
      (∀ i, R (d.segments i) (π i)) ∧
      ∃ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c) (G r)
          (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε d.shape),
        IsGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
          (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) h π ω τ ∧
        Nonempty (P ≅ (kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ)) ∨
  (d.length = 0 ∧ Module.rank ℂ P.obj = 1 ∧
    HasScalarCharacter P.obj.representation (Subgroup.center (G r).Extension).subtype ω)

/-- The ordered product of the representations `Z(Δᵢ)` is the product for the choice of
socle representations. -/
theorem isSocleProduct_iff_isProductOf (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) :
    d.IsSocleProduct ω P ↔ d.IsProductOf KPCuspidalSegment.IsSocleRepresentation ω P :=
  Iff.rfl

/-- The ordered product of the representations `L(Δᵢ)` is the product for the choice of
head representations. -/
theorem isCosocleProduct_iff_isProductOf (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) :
    d.IsCosocleProduct ω P ↔ d.IsProductOf KPCuspidalSegment.IsHeadRepresentation ω P :=
  Iff.rfl

variable {R : KPSegmentRepresentationChoice hn hA K H c D ε}

/-- In positive degree an ordered product is a normalized induction of a metaplectic tensor
product of chosen representations. -/
theorem IsProductOf.exists_of_pos {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hr : 0 < r)
    (h : d.IsProductOf R ω P) :
    letI := (D r).topology
    ∃ (hd : 0 < d.length)
      (π : ∀ i : Fin d.length,
        KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε),
      (∀ i, R (d.segments i) (π i)) ∧
      ∃ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c) (G r)
          (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε d.shape),
        IsGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
          (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π ω τ ∧
        Nonempty (P ≅ (kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ) := by
  rcases h with h | ⟨h0, -⟩
  · exact h
  · exact absurd h0 (d.length_pos_of_degree_pos hr).ne'

/-- An ordered product acts on the centre by its prescribed character. -/
theorem IsProductOf.hasCentralCharacter {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (h : d.IsProductOf R ω P) :
    letI := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center (G r).Extension).subtype ω := by
  let := (D r).topology
  rcases h with ⟨_, _, _, _, τ, hτ, hi⟩ | ⟨_, _, hω⟩
  · exact kpInduced_hasCentralCharacter (hn := hn) ω P τ hτ.2.1 hi
  · exact hω

end KPMultisegmentOrdering

/-! ### Metaplectic tensor products of irreducible factors -/

/-- On a nonzero genuine representation with a central character `ω`, the character `ω` is
genuine on the coefficients. -/
theorem genuine_of_hasScalarCharacter {s : ℕ}
    (X : KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
    (hX : letI := (D s).topology; X.obj.IsIrreducible)
    (ω : Subgroup.center (G s).Extension →* ℂˣ)
    (hω : letI := (D s).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G s).Extension).subtype ω)
    (a : rootsOfUnity n F) : ω ⟨inl (G s) a, (G s).inl_mem_center a⟩ = ε.val a := by
  let : TopologicalSpace (G s).Extension := (D s).topology
  let := hX
  let : Nontrivial X.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G s).Extension)
    X.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj)
  have h₁ := hω ⟨inl (G s) a, (G s).inl_mem_center a⟩ v
  have h₂ := X.property a v
  exact Units.ext (smul_left_injective ℂ hv (h₁.symm.trans h₂))

variable [NeZero n]

/-- The central character of a metaplectic tensor product of irreducible factors is genuine,
and its value at the lift of `a ^ n I` is the product of the scalar power values of the
factors. -/
theorem kpTensor_centralCharacter_values (B : BlockShape r) (hB : 0 < B.length) (hr : 0 < r)
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)) (hm₀ : ∀ g, m₀.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ) :
    (∀ a, ω ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ) =
        ∏ i, kpScalarPowerValue (π i) a := by
  have ht := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m m₀ hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  exact (kpBlockTensor_compatible_iff_blockScalar B m₀ hm₀ hB hr π hirr hskew hrad (htorus r)
    ω).mp (centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c m₀ hA (fun i => D (B.size i)) hB π hirr ω τ ht)

/-- A genuine character of the centre whose value at the lift of `a ^ n I` is the product of
the scalar power values of irreducible factors is the central character of a metaplectic
tensor product of these factors. -/
theorem exists_kpTensor_of_centralCharacter_values (B : BlockShape r) (hB : 0 < B.length)
    (hr : 0 < r)
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)) (hm₀ : ∀ g, m₀.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (hω : (∀ a, ω ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ) =
        ∏ i, kpScalarPowerValue (π i) a) :
    ∃ τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B,
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
        hA (fun i => D (B.size i)) hB π ω τ := by
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m₀ hA (fun i => D (B.size i)) hB π hirr ω
    ((kpBlockTensor_compatible_iff_blockScalar B m₀ hm₀ hB hr π hirr hskew hrad (htorus r)
      ω).mpr hω)
  exact ⟨τ, (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m₀ m hA (fun i => D (B.size i)) hB π ω τ).mp hτ⟩

omit [NeZero n] in
/-- A metaplectic tensor product along a block shape is one along any equal block shape, for
the factors read position by position, and the two normalized inductions agree. -/
theorem exists_kpTensor_of_shape_eq {B B' : BlockShape r} (h : B = B') (hB : 0 < B.length)
    (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (π' : ∀ i : Fin B'.length,
      KPGenuineSmoothRep.{u, u} (G (B'.size i)) (D (B'.size i)).topology ε)
    (hπ : ∀ (i : Fin B.length) (i' : Fin B'.length), (i : ℕ) = i' → HEq (π i) (π' i'))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun i => K (B'.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B'.leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ) :
    letI := (D r).topology
    ∃ τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B',
      IsGenuineMetaplecticTensorProduct B' n (G r) hn (D r) ε (fun i => K (B'.size i)) H c m'
        hA (fun i => D (B'.size i)) hB' π' ω τ' ∧
      Nonempty ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ ≅
        (kpNormalizedInduction (G r) (D r) hn ε B').obj τ') := by
  subst h
  have hfun : π = π' := funext fun i => eq_of_heq (hπ i i rfl)
  subst hfun
  exact ⟨τ, (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m m' hA (fun i => D (B.size i)) hB π ω τ).mp hτ, ⟨Iso.refl _⟩⟩

omit [NeZero n] in
/-- A metaplectic tensor product along a block shape equal to the two-block shape `(p, q)` is
one along `(p, q)` for the pair of its two factors, and the two normalized inductions agree. -/
theorem exists_kpTensor_of_eq_ofPair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = r)
    {B : BlockShape r} (h : B = BlockShape.ofPair p q hp hq hpq) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (X₁ : KPGenuineSmoothRep.{u, u} (G p) (D p).topology ε)
    (X₂ : KPGenuineSmoothRep.{u, u} (G q) (D q).topology ε)
    (h₁ : ∀ i : Fin B.length, (i : ℕ) = 0 → HEq (π i) X₁)
    (h₂ : ∀ i : Fin B.length, (i : ℕ) = 1 → HEq (π i) X₂)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair p q hp hq hpq)
        (fun i => K ((BlockShape.ofPair p q hp hq hpq).size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair p q hp hq hpq).leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ) :
    letI := (D r).topology
    ∃ τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε
        (BlockShape.ofPair p q hp hq hpq),
      IsGenuineMetaplecticTensorProduct (BlockShape.ofPair p q hp hq hpq) n (G r) hn (D r) ε
        (fun i => K ((BlockShape.ofPair p q hp hq hpq).size i)) H c m' hA
        (fun i => D ((BlockShape.ofPair p q hp hq hpq).size i)) Nat.zero_lt_two
        (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
          hp hq hpq X₁ X₂) ω τ' ∧
      Nonempty ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ ≅
        (kpNormalizedInduction (G r) (D r) hn ε (BlockShape.ofPair p q hp hq hpq)).obj τ') :=
  exists_kpTensor_of_shape_eq h hB Nat.zero_lt_two π
    (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
      hp hq hpq X₁ X₂)
    (fun i i' hii' => by
      rcases i' with ⟨_ | _ | k, hk⟩
      · exact h₁ i hii'
      · exact h₂ i hii'
      · exact absurd hk (by change ¬ k + 2 < 2; omega))
    m m' ω τ hτ

namespace KPMultisegmentOrdering

variable {R : KPSegmentRepresentationChoice hn hA K H c D ε}

/-- For a coherent choice, every enumeration of positive degree has an ordered product for some
ambient central character. -/
theorem exists_isProductOf (hR : R.IsCoherent) (hr : 0 < r)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) :
    ∃ (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε), d.IsProductOf R ω P := by
  let := (D r).topology
  have hd := d.length_pos_of_degree_pos hr
  choose π hπ using fun i : Fin d.length => hR.exists_rep (d.segments i)
  have hirr (i : Fin d.length) :
      letI := (D (d.segments i).val.degree).topology; (π i).obj.IsIrreducible :=
    hR.isIrreducible (d.segments i) (π i) (hπ i)
  obtain ⟨ω, hω⟩ := exists_compatible_coveredLeviBlockPowerTensor d.shape n (G r) hn (D r) ε
    (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π hirr hr hskew hrad
    (htorus r) (fun i => htorus (d.shape.size i))
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
    (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π hirr ω hω
  exact ⟨ω, (kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ,
    Or.inl ⟨hd, π, hπ, m, τ, hτ, ⟨Iso.refl _⟩⟩⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Filtration.RepresentationLength

/-! # Products of the representations of two segments -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 7.4, for the Kazhdan–Patterson covers `G s` of `GL_s(F)`
with parameter `c`. Let `Δ₁` and `Δ₂` be segments of irreducible quasicuspidal genuine
representations with their reducibility exponents, let `N = deg Δ₁ + deg Δ₂` and let `ω` be a
character of the centre of `G N`. Let `Π` be the normalized induction, along the ordered shape
`(deg Δ₁, deg Δ₂)`, of a metaplectic tensor product for `ω` of representations `Z(Δ₁)` and
`Z(Δ₂)`, and let `Λ` be the same for `L(Δ₁)` and `L(Δ₂)`. Then:

* if `Δ₁` and `Δ₂` are weakly linked, `Π` and `Λ` have length `2`; otherwise both are
  irreducible;
* if `δ₁` is weakly equivalent to `Δ₁` and precedes `Δ₂`, `U` is a segment whose set is
  `δ₁ ∪ Δ₂`, and `J` is a segment whose set is `δ₁ ∩ Δ₂`, then `deg J + deg U = N`, the socle of
  `Π` is irreducible and is the normalized induction of a metaplectic tensor product for `ω` of
  any `Z(J)` and any `Z(U)`, and the cosocle of `Λ` is irreducible and is the corresponding
  induction for `L(J)` and `L(U)`;
* if instead `δ₁ ∩ Δ₂` is empty, then `deg U = N`, the socle of `Π` is a representation
  `Z(U)_ω` and the cosocle of `Λ` is a representation `L(U)_ω`. -/
def KPTwoSegmentProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
      (ω : Subgroup.center (G (Δ₁.val.degree + Δ₂.val.degree)).Extension →* ℂˣ),
    let N := Δ₁.val.degree + Δ₂.val.degree
    let Rep : ℕ → Type (u + 1) := fun s =>
      letI := (D s).topology; GenuineSmoothRep.{u, u, u} (inl (G s)) ε
    -- Maps of extensions from the block cocycle of the ordered two-block shape `(a, b)` of `N`.
    let Map : ∀ {a b : ℕ}, 0 < a → 0 < b → a + b = N → Type u := fun {a b} ha hb h =>
      NormalizedTwoCocycle.MapData
        (blockLeviCocycle (BlockShape.ofPair a b ha hb h)
          (fun i => K ((BlockShape.ofPair a b ha hb h).size i)) H c)
        (G N) (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair a b ha hb h).leviEmbedding F)
    -- Genuine representations of the covered Levi of the ordered two-block shape `(a, b)`.
    let LeviRep : ∀ {a b : ℕ}, 0 < a → 0 < b → a + b = N → Type (u + 1) := fun {a b} ha hb h =>
      letI := (D N).topology
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion (BlockShape.ofPair a b ha hb h) (G N)) ε
    -- `τ` is a metaplectic tensor product of `(X, Y)` for `ω`, relative to `m`.
    let IsTensor : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N),
        Rep a → Rep b → Map ha hb h → LeviRep ha hb h → Prop := fun {a b} ha hb h X Y m τ =>
      IsGenuineMetaplecticTensorProduct (BlockShape.ofPair a b ha hb h) n (G N) hn (D N) ε
        (fun i => K ((BlockShape.ofPair a b ha hb h).size i)) H c m hA
        (fun i => D ((BlockShape.ofPair a b ha hb h).size i)) Nat.zero_lt_two
        (blockPairFamily (T := Rep) ha hb h X Y) ω τ
    -- The normalized induction of `τ` to `G N`.
    let Ind : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N), LeviRep ha hb h → Rep N :=
      fun {a b} ha hb h τ =>
        letI := (D N).topology
        (kpNormalizedInduction (G N) (D N) hn ε (BlockShape.ofPair a b ha hb h)).obj τ
    -- Length, irreducibility, irreducible socle and irreducible cosocle on `G N`.
    let HasLengthTwo : Rep N → Prop := fun P =>
      letI := (D N).topology; repLength P.obj.representation = 2
    let IsIrreducible : Rep N → Prop := fun P =>
      letI := (D N).topology; P.obj.IsIrreducible
    let IsSocle : Rep N → Rep N → Prop := fun P X =>
      letI := (D N).topology; IsIrreducibleSocle P.obj.representation X.obj.representation
    let IsCosocle : Rep N → Rep N → Prop := fun P X =>
      letI := (D N).topology; IsIrreducibleHead P.obj.representation X.obj.representation
    let h₁ := Δ₁.val.degree_pos
    let h₂ := Δ₂.val.degree_pos
    -- Kaplan, Lapid and Zou, Proposition 7.4, for representations `Z(Δ)`.
    (∀ (ω₁ : Subgroup.center (G Δ₁.val.degree).Extension →* ℂˣ)
        (ω₂ : Subgroup.center (G Δ₂.val.degree).Extension →* ℂˣ)
        (Z₁ : Rep Δ₁.val.degree) (Z₂ : Rep Δ₂.val.degree),
      IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁ →
      IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂ →
      ∀ (m : Map h₁ h₂ rfl) (τ : LeviRep h₁ h₂ rfl), IsTensor h₁ h₂ rfl Z₁ Z₂ m τ →
        (KPCuspidalSegment.IsWeaklyLinked Δ₁ Δ₂ → HasLengthTwo (Ind h₁ h₂ rfl τ)) ∧
        (¬ KPCuspidalSegment.IsWeaklyLinked Δ₁ Δ₂ → IsIrreducible (Ind h₁ h₂ rfl τ)) ∧
        ∀ δ₁ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
          KPCuspidalSegment.IsWeaklyEquivalent Δ₁ δ₁ → KPCuspidalSegment.Precedes δ₁ Δ₂ →
          ∀ U : KPCuspidalSegment.{u, u} hn hA K H c D ε,
            U.val.support = δ₁.val.support ∪ Δ₂.val.support →
            (∀ J : KPCuspidalSegment.{u, u} hn hA K H c D ε,
              J.val.support = δ₁.val.support ∩ Δ₂.val.support →
              ∃ h : J.val.degree + U.val.degree = N,
                ∀ (ωJ : Subgroup.center (G J.val.degree).Extension →* ℂˣ)
                  (ωU : Subgroup.center (G U.val.degree).Extension →* ℂˣ)
                  (ZJ : Rep J.val.degree) (ZU : Rep U.val.degree),
                  IsKPSegmentSocle hn hA K H c D ε J.val ωJ ZJ →
                  IsKPSegmentSocle hn hA K H c D ε U.val ωU ZU →
                  ∀ (m' : Map J.val.degree_pos U.val.degree_pos h)
                    (τ' : LeviRep J.val.degree_pos U.val.degree_pos h),
                    IsTensor J.val.degree_pos U.val.degree_pos h ZJ ZU m' τ' →
                    IsSocle (Ind h₁ h₂ rfl τ) (Ind J.val.degree_pos U.val.degree_pos h τ')) ∧
            (δ₁.val.support ∩ Δ₂.val.support = ∅ →
              ∃ h : U.val.degree = N,
                ∀ ZU : Rep U.val.degree,
                  IsKPSegmentSocle hn hA K H c D ε U.val
                    (Eq.ndrec (motive := fun s => Subgroup.center (G s).Extension →* ℂˣ)
                      ω h.symm) ZU →
                  IsSocle (Ind h₁ h₂ rfl τ) (Eq.ndrec (motive := Rep) ZU h))) ∧
    -- Kaplan, Lapid and Zou, Proposition 7.4, for representations `L(Δ)`.
    (∀ (ω₁ : Subgroup.center (G Δ₁.val.degree).Extension →* ℂˣ)
        (ω₂ : Subgroup.center (G Δ₂.val.degree).Extension →* ℂˣ)
        (L₁ : Rep Δ₁.val.degree) (L₂ : Rep Δ₂.val.degree),
      IsKPSegmentHead hn hA K H c D ε Δ₁.val ω₁ L₁ →
      IsKPSegmentHead hn hA K H c D ε Δ₂.val ω₂ L₂ →
      ∀ (m : Map h₁ h₂ rfl) (τ : LeviRep h₁ h₂ rfl), IsTensor h₁ h₂ rfl L₁ L₂ m τ →
        (KPCuspidalSegment.IsWeaklyLinked Δ₁ Δ₂ → HasLengthTwo (Ind h₁ h₂ rfl τ)) ∧
        (¬ KPCuspidalSegment.IsWeaklyLinked Δ₁ Δ₂ → IsIrreducible (Ind h₁ h₂ rfl τ)) ∧
        ∀ δ₁ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
          KPCuspidalSegment.IsWeaklyEquivalent Δ₁ δ₁ → KPCuspidalSegment.Precedes δ₁ Δ₂ →
          ∀ U : KPCuspidalSegment.{u, u} hn hA K H c D ε,
            U.val.support = δ₁.val.support ∪ Δ₂.val.support →
            (∀ J : KPCuspidalSegment.{u, u} hn hA K H c D ε,
              J.val.support = δ₁.val.support ∩ Δ₂.val.support →
              ∃ h : J.val.degree + U.val.degree = N,
                ∀ (ωJ : Subgroup.center (G J.val.degree).Extension →* ℂˣ)
                  (ωU : Subgroup.center (G U.val.degree).Extension →* ℂˣ)
                  (LJ : Rep J.val.degree) (LU : Rep U.val.degree),
                  IsKPSegmentHead hn hA K H c D ε J.val ωJ LJ →
                  IsKPSegmentHead hn hA K H c D ε U.val ωU LU →
                  ∀ (m' : Map J.val.degree_pos U.val.degree_pos h)
                    (τ' : LeviRep J.val.degree_pos U.val.degree_pos h),
                    IsTensor J.val.degree_pos U.val.degree_pos h LJ LU m' τ' →
                    IsCosocle (Ind h₁ h₂ rfl τ) (Ind J.val.degree_pos U.val.degree_pos h τ')) ∧
            (δ₁.val.support ∩ Δ₂.val.support = ∅ →
              ∃ h : U.val.degree = N,
                ∀ LU : Rep U.val.degree,
                  IsKPSegmentHead hn hA K H c D ε U.val
                    (Eq.ndrec (motive := fun s => Subgroup.center (G s).Extension →* ℂˣ)
                      ω h.symm) LU →
                  IsCosocle (Ind h₁ h₂ rfl τ) (Eq.ndrec (motive := Rep) LU h)))

end Langlands.KazhdanPatterson

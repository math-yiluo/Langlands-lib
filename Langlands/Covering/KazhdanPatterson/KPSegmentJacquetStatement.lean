import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # The Jacquet modules of the representations `Z(Δ)_ω` and `L(Δ)_ω` of a segment -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 7.2, the Jacquet module formulas, for the
Kazhdan–Patterson covers `G s` of `GL_s(F)` with parameter `c`. Let `Δ = [a, b]_ρ` be a segment of
an irreducible quasicuspidal genuine representation `ρ` of `G r₀`, with `ν_ρ = ν ^ s₀` for the
reducibility exponent `s₀` of `ρ`, let `ω` be a character of the centre of `G (deg Δ)`, and let
`Z` be a `Z(Δ)_ω` and `L` an `L(Δ)_ω`. Then:

* the normalized Jacquet module of `Z` along `(r₀, …, r₀)` is a metaplectic tensor product of
  `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` for `ω`, and that of `L` is one of `(ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)`;
* for `0 < l < deg Δ` with `r₀ ∤ l`, the normalized Jacquet modules of `Z` and `L` along
  `(l, deg Δ - l)` are zero;
* for `0 < q < b - a + 1`, the normalized Jacquet module of `Z` along
  `(q r₀, (b - a + 1 - q) r₀)` is a metaplectic tensor product, for `ω`, of any `Z([a, a+q-1]_ρ)`
  and any `Z([a+q, b]_ρ)`;
* for `0 < q < b - a + 1`, the normalized Jacquet module of `L` along
  `((b - a + 1 - q) r₀, q r₀)` is a metaplectic tensor product, for `ω`, of any `L([a+q, b]_ρ)`
  and any `L([a, a+q-1]_ρ)`. -/
def KPSegmentJacquetStatement : Prop :=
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
      (Δ : KPSegment.{u, u, u} G D ε),
      (letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) →
      (letI := (D Δ.rank).topology;
        IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation) →
      IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent →
      ∀ (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
        (Z L : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε),
        IsKPSegmentSocle hn hA K H c D ε Δ ω Z →
        IsKPSegmentHead hn hA K H c D ε Δ ω L →
        (∀ m : NormalizedTwoCocycle.MapData
            (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
            (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F),
          IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
              (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
              Δ.factors ω
              (letI := (D Δ.degree).topology;
                (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj Z) ∧
            IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
              (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
              Δ.factorsDown ω
              (letI := (D Δ.degree).topology;
                (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj L)) ∧
        (∀ (l : ℕ) (hl : 0 < l) (hld : l < Δ.degree), ¬ Δ.rank ∣ l →
          letI := (D Δ.degree).topology;
          Subsingleton ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε
              (BlockShape.ofPair l (Δ.degree - l) hl (Nat.sub_pos_of_lt hld)
                (Nat.add_sub_cancel' hld.le))).obj Z).obj ∧
            Subsingleton ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε
              (BlockShape.ofPair l (Δ.degree - l) hl (Nat.sub_pos_of_lt hld)
                (Nat.add_sub_cancel' hld.le))).obj L).obj) ∧
        (∀ (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
            (ω₁ : Subgroup.center (G (Δ.initial q hq).degree).Extension →* ℂˣ)
            (ω₂ : Subgroup.center (G (Δ.terminal q hqm).degree).Extension →* ℂˣ)
            (Z₁ : letI := (D (Δ.initial q hq).degree).topology;
              GenuineSmoothRep.{u, u, u} (inl (G (Δ.initial q hq).degree)) ε)
            (Z₂ : letI := (D (Δ.terminal q hqm).degree).topology;
              GenuineSmoothRep.{u, u, u} (inl (G (Δ.terminal q hqm).degree)) ε),
          IsKPSegmentSocle hn hA K H c D ε (Δ.initial q hq) ω₁ Z₁ →
          IsKPSegmentSocle hn hA K H c D ε (Δ.terminal q hqm) ω₂ Z₂ →
          ∀ m : NormalizedTwoCocycle.MapData
              (blockLeviCocycle (Δ.initialSplitShape q hq hqm)
                (fun i => K ((Δ.initialSplitShape q hq hqm).size i)) H c)
              (G Δ.degree) (MonoidHom.id (rootsOfUnity n F))
              ((Δ.initialSplitShape q hq hqm).leviEmbedding F),
            IsGenuineMetaplecticTensorProduct (Δ.initialSplitShape q hq hqm) n (G Δ.degree) hn
              (D Δ.degree) ε (fun i => K ((Δ.initialSplitShape q hq hqm).size i)) H c m hA
              (fun i => D ((Δ.initialSplitShape q hq hqm).size i)) Nat.zero_lt_two
              (blockPairFamily (T := fun s => letI := (D s).topology;
                  GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
                (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
                (Δ.initial_degree_add_terminal_degree q hq hqm) Z₁ Z₂)
              ω
              (letI := (D Δ.degree).topology;
                (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε
                  (Δ.initialSplitShape q hq hqm)).obj Z)) ∧
        (∀ (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
            (ω₁ : Subgroup.center (G (Δ.terminal q hqm).degree).Extension →* ℂˣ)
            (ω₂ : Subgroup.center (G (Δ.initial q hq).degree).Extension →* ℂˣ)
            (L₁ : letI := (D (Δ.terminal q hqm).degree).topology;
              GenuineSmoothRep.{u, u, u} (inl (G (Δ.terminal q hqm).degree)) ε)
            (L₂ : letI := (D (Δ.initial q hq).degree).topology;
              GenuineSmoothRep.{u, u, u} (inl (G (Δ.initial q hq).degree)) ε),
          IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ω₁ L₁ →
          IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ω₂ L₂ →
          ∀ m : NormalizedTwoCocycle.MapData
              (blockLeviCocycle (Δ.terminalSplitShape q hq hqm)
                (fun i => K ((Δ.terminalSplitShape q hq hqm).size i)) H c)
              (G Δ.degree) (MonoidHom.id (rootsOfUnity n F))
              ((Δ.terminalSplitShape q hq hqm).leviEmbedding F),
            IsGenuineMetaplecticTensorProduct (Δ.terminalSplitShape q hq hqm) n (G Δ.degree) hn
              (D Δ.degree) ε (fun i => K ((Δ.terminalSplitShape q hq hqm).size i)) H c m hA
              (fun i => D ((Δ.terminalSplitShape q hq hqm).size i)) Nat.zero_lt_two
              (blockPairFamily (T := fun s => letI := (D s).topology;
                  GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
                (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
                ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) L₁ L₂)
              ω
              (letI := (D Δ.degree).topology;
                (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε
                  (Δ.terminalSplitShape q hq hqm)).obj L))

end Langlands.KazhdanPatterson

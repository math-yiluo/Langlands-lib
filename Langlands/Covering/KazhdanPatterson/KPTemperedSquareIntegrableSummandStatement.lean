import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Tempered genuine representations are summands of square-integrable inductions -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Lemma 3.19, existence part
(Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, Proposition III.4.1, whose
argument holds for finite central extensions), with the square-integrable representation of the
covered Levi subgroup written as a metaplectic tensor product (Zou, Theorem 2.1).

For the Kazhdan–Patterson covers `G̃_s` of `GL_s(F)` with cover parameter `c`, over a
nonarchimedean local field `F` of characteristic zero containing `n` distinct `n`-th roots of
unity: every genuine irreducible representation `P` of `G̃_r`, `r > 0`, that is tempered modulo
the centre is a direct summand of the normalized induction along a block shape `B` of `r` of a
metaplectic tensor product `τ = (π̃₁ ⊗ ⋯ ⊗ π̃_k)_ω̃` (`IsGenuineMetaplecticTensorProduct`) of
genuine irreducible representations `π̃ᵢ` of the block covers that are square-integrable modulo
the centre. -/
def KPTemperedSquareIntegrableSummandStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    -- Irreducible genuine representations of `G̃_s`, square-integrable modulo the centre.
    let SquareIntegrable (s : ℕ) (π : KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε) : Prop :=
      letI := (D s).topology
      letI := (D s).isTopologicalGroup
      let Q := (G s).Extension ⧸ Subgroup.center (G s).Extension
      letI : MeasurableSpace Q := borel Q
      letI : BorelSpace Q := ⟨rfl⟩
      π.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], π.obj.IsSquareIntegrableModuloCenter μ
    -- Irreducible genuine representations of `G̃_s`, tempered modulo the centre.
    let Tempered (s : ℕ) (P : KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε) : Prop :=
      letI := (D s).topology
      let Q := (G s).Extension ⧸ Subgroup.center (G s).Extension
      letI : MeasurableSpace Q := borel Q
      P.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter P.obj.representation μ
    ∀ (r : ℕ), 0 < r → ∀ P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε,
      Tempered r P →
        ∃ (B : BlockShape r) (hB : 0 < B.length)
          (π : ∀ i : Fin B.length,
            KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
          (ω : Subgroup.center (G r).Extension →* ℂˣ)
          (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
            (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
          (τ : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B),
          (∀ i, SquareIntegrable (B.size i) (π i)) ∧
            IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c
              m hA (fun i => D (B.size i)) hB π ω τ ∧
            letI := (D r).topology
            ∃ (ι : P ⟶ (kpNormalizedInduction (G r) (D r) hn ε B).obj τ)
              (p : (kpNormalizedInduction (G r) (D r) hn ε B).obj τ ⟶ P), ι ≫ p = 𝟙 P

end Langlands.KazhdanPatterson

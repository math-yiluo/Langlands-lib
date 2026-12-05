import Langlands.Covering.KazhdanPatterson.KPSegmentSignedAdjacentReducibility
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison

/-! # The normalized uniform Jacquet module of a segment socle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- The full-word formula of Kaplan, Lapid and Zou, Proposition 7.2, for a segment socle `Z(Δ)_ω`:
if the step of `Δ` is the reducibility exponent `s₀` of its irreducible quasicuspidal base, or
`-s₀`, then for every comparison `m'` the normalized Jacquet module of `Z` along the uniform
shape is a metaplectic tensor product of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` for `ω`. The covers satisfy
the torus law for a skew pairing whose radical is the subgroup of `n`-th powers, and admit a block
comparison for every block shape. -/
theorem KPSegment.socle_fullWord [NeZero n]
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F))
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (s₀ : ℝ) (hexpo : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base s₀)
    (hsign : Δ.exponent = s₀ ∨ Δ.exponent = -s₀)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (Z : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F)) :
    IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m' hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω
      (letI := (D Δ.degree).topology;
        (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj Z) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hZ₀⟩ := hZ
  have hstep : Δ.exponent ≠ 0 := by
    rcases hsign with h0 | h0 <;> rw [h0]
    · exact hexpo.1.ne'
    · exact neg_ne_zero.mpr hexpo.1.ne'
  obtain ⟨e⟩ := Δ.socle_uniformJacquet_nonempty_equiv_of_ne_zero hn hA K H c D ε hstep hbase
    hquasi m ω τ hτ (fun k hk => Δ.adjacentInduction_not_isIrreducible_signed hn hA K H c D ε
      hskew hrad hdiag hmap hbase hquasi s₀ hexpo hsign m ω τ hτ k hk) Z hZ₀
  have hJ := IsGenuineMetaplecticTensorProduct.of_iso
    (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e.symm)) (h := hτ)
  exact (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn) (hexp := hA)
    (hB := Δ.length_pos) (m := m) (m' := m') (π := Δ.factors)
    (ω := ω) (τ := (kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj Z)).mp hJ

end Langlands.KazhdanPatterson

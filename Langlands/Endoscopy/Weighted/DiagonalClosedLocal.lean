import Langlands.Endoscopy.Weighted.DiagonalClosedChart

/-! # Local realizations of arbitrary closed points of the cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open PrimeDescent ValuativeRel LocalField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

universe u v
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) [NeZero n]
  (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal]
  {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- A local realization of the covering chart centred at the specified upper point,
with residue cardinality from the lower point and a degree `n` unramified quotient. -/
structure ClosedLocal {Δ : Type v} [Group Δ] [Finite Δ] (δ : UnramifiedQuotient F Δ)
    [Algebra k (SeparableClosure F)] where
  card : residueCardinality F = Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s))
  order : Nat.card Δ = n
  deck : Δ →* rootsOfUnity n K
  chart : P.rationalPatch s →ₐ[k] Ω
  injective : Function.Injective chart
  integral (a) : 0 ≤ ν (chart a)
  centre (a) : a ∈ Q ↔ 0 < ν (chart a)
  uniformizer : ∃ t : P.deckFixed s, ν (chart t.val) = 1
  equivariant (τ : Gal(Ω/F)) (a) : τ (chart a) = chart (P.rationalDeck s (deck (δ.proj τ)) a)

private theorem constants {l : Type v} [Field l] [Finite l] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP l p] {d : ℕ} (hc : Nat.card l = Nat.card k ^ d) :
    Nonempty (Algebra k l) := by
  let := ZMod.algebra k p
  let := ZMod.algebra l p
  have he : Module.finrank (ZMod p) l = Module.finrank (ZMod p) k * d := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    change p ^ Module.finrank (ZMod p) l = p ^ _
    rw [FiniteField.pow_finrank_eq_natCard, hc, pow_mul, FiniteField.pow_finrank_eq_natCard]
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := k) (L := l)
    (he.symm ▸ dvd_mul_right _ d)
  exact ⟨i.toRingHom.toAlgebra⟩

/-- Any local field of the given characteristic and lower residue size can be used.
The order of the finite quotient is the deck order, independently of the point degree. -/
theorem exists_closedLocal (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]
    (hc : residueCardinality F = Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s))) :
    ∃ (_ : Algebra k F) (_ : Algebra k (SeparableClosure F))
      (_ : IsScalarTower k F (SeparableClosure F)) (Δ : Type v) (_ : Group Δ) (_ : Finite Δ)
      (δ : UnramifiedQuotient F Δ), Nonempty (P.ClosedLocal s Q δ) := by
  let Z := UnramifiedStage.ofDegree F n (NeZero.pos n)
  have hd : Module.finrank F Z.K = n := UnramifiedStage.finrank_ofDegree F n _
  have hn : Nat.card Gal(Z.K/F) = n := (IsGalois.card_aut_eq_finrank F Z.K).trans hd
  obtain ⟨_, _, _, _, ⟨U⟩⟩ := Z.covers_galoisQuotient.exists_series p
  have : CharP 𝓀[F] p := (algebraMap 𝓀[F] F).charP (algebraMap 𝓀[F] F).injective p
  obtain ⟨i⟩ := constants (k := k) (l := 𝓀[F]) p (hc.trans (P.closed_card s Q))
  let : Algebra k F := ((algebraMap 𝓀[F] F).comp (algebraMap k 𝓀[F])).toAlgebra
  let : Algebra k (SeparableClosure F) :=
    ((algebraMap 𝓀[F] (SeparableClosure F)).comp (algebraMap k 𝓀[F])).toAlgebra
  let : Algebra k 𝓀[Z.K] := ((algebraMap 𝓀[F] 𝓀[Z.K]).comp (algebraMap k 𝓀[F])).toAlgebra
  have : IsScalarTower k 𝓀[F] (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k 𝓀[F] 𝓀[Z.K] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply 𝓀[F] F (SeparableClosure F) (algebraMap k 𝓀[F] x)
  have hL : Nat.card 𝓀[Z.K] = Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)) ^ n := by
    change residueCardinality Z.K = _
    rw [Z.residue, hd, hc]
  obtain ⟨j⟩ := P.exists_residue_embedding s Q 𝓀[Z.K] hL
  obtain ⟨C⟩ := P.closedExpansion_nonempty s Q
  have ho := (P.deckFrob_order s Q).trans hn.symm.dvd
  refine ⟨inferInstance, inferInstance, inferInstance, Gal(Z.K/F), inferInstance, inferInstance,
    Z.galoisQuotient, ⟨?_⟩⟩
  exact { card := hc
          order := hn
          deck := U.frobeniusHom (P.deckFrob s Q) ho
          chart := C.localMap U j
          injective := C.localMap_injective U j
          integral := C.integral U j
          centre := C.mem_iff U j
          uniformizer := ⟨C.t, C.parameter_value U j⟩
          equivariant := C.equivariant U j hc ho }

end Langlands.Endoscopy.Weighted.DiagonalPencil

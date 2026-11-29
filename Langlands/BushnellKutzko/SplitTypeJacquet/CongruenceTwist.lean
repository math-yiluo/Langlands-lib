import Langlands.BushnellKutzko.BetaExtensionStatement
import Langlands.BushnellKutzko.FundamentalStratumLevelCore
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.Representation.Clifford.IrreduciblePullback
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Weil.Representation.IsomorphismInvarianceProof

/-! # Smoothness and determinant twists on the simple-stratum group -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV uW uX

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "V₀" => (Fin n → F)
local notation "G" => (Module.End F V₀)ˣ

local notation "J[" s "," q "]" => simpleJ (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" s "," q "]" => simpleJGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1

/-- The first `J` group is the intersection of `J` with the first unit step of the chain. -/
theorem simpleJOne_eq_inf (S : Stratum 𝒪[F] F V₀) (hr : S.r = 0) (hs : S.IsSimple)
    (q : S.DefiningSequenceChoice) : J₁[S,q] = J[S,q] ⊓ S.chain.unitFiltration 1 := by
  refine le_antisymm
    (le_inf (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail)
      (simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 1)) ?_
  have h := (simpleStratumGroupProperties F V₀ S hr hs q).1
  intro g hg
  have hJ : g ∈ (J[S,q] : Set G) := hg.1
  rw [(h 0).2] at hJ
  show g ∈ (J₁[S,q] : Set G)
  rw [(h 1).2]
  exact ⟨hg.2, hJ.2⟩

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A representation of `J` trivial on `J¹` is smooth for the lattice-chain filtration. -/
theorem isSmoothRepresentation_of_trivial_simpleJOne (S : Stratum 𝒪[F] F V₀)
    (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice) (ρ : Representation ℂ J[S,q] W)
    (hρ : ∀ j : J[S,q], j.val ∈ J₁[S,q] → ρ j = 1) :
    IsSmoothRepresentation ρ := by
  refine ⟨S.chain, 1, fun j hj => hρ j ?_⟩
  rw [simpleJOne_eq_inf S hr hs q]
  exact ⟨j.property, hj⟩

/-- A smooth representation of `J` remains smooth after twisting by a character
trivial on `J¹`. -/
theorem isSmoothRepresentation_twist_of_trivial_simpleJOne (S : Stratum 𝒪[F] F V₀)
    (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice) (ρ : Representation ℂ J[S,q] W)
    (hρ : IsSmoothRepresentation ρ)
    (χ : J[S,q] →* ℂˣ) (hχ : ∀ j : J[S,q], j.val ∈ J₁[S,q] → χ j = 1) :
    IsSmoothRepresentation (Langlands.twist χ ρ) := by
  obtain ⟨L, m, hm⟩ := hρ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨N, hN⟩ := LatticeChain.exists_endFiltration_le hϖ L S.chain m
  let k := max N.toNat 1
  have hNk : N ≤ (k : ℤ) := (Int.self_le_toNat N).trans (by exact_mod_cast le_max_left N.toNat 1)
  have hk₁ : 1 ≤ k := le_max_right _ _
  have hmem (x : G) (hx : x ∈ S.chain.unitFiltration k) :
      (x : Module.End F V₀) - 1 ∈ L.endFiltration m :=
    hN (S.chain.endFiltration_antitone hNk hx.2.2)
  have horder (x : G) (hx : x ∈ S.chain.unitFiltration k) : (x : Module.End F V₀) ∈ L.order := by
    have hsub := L.mem_order_iff_mem_endFiltration.mpr
      (L.endFiltration_antitone (show (0 : ℤ) ≤ m by positivity) (hmem x hx))
    simpa only [sub_add_cancel] using add_mem hsub (one_mem L.order)
  refine ⟨S.chain, k, fun j hj => ?_⟩
  have hj₁ : j.val ∈ J₁[S,q] := by
    rw [simpleJOne_eq_inf S hr hs q]
    exact ⟨j.property, S.chain.unitFiltration_antitone hk₁ hj⟩
  have hjL : j.val ∈ L.unitFiltration m :=
    ⟨horder _ hj, horder _ ((S.chain.unitFiltration k).inv_mem hj), hmem _ hj⟩
  change (χ j : ℂ) • ρ j = 1
  rw [hχ j hj₁, Units.val_one, one_smul, hm _ hjL]

variable {V : Type uV} [AddCommGroup V] [Module F V]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An extension of an irreducible Heisenberg representation is irreducible. -/
theorem isIrreducible_of_betaExtension (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
    {θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ}
    {η : Representation ℂ J₁[S,q] W} (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    (κ : Representation ℂ J[S,q] X) (hκ : IsBetaExtension S.chain S.n S.b q.tail η κ) :
    κ.IsIrreducible := by
  obtain ⟨e⟩ := hκ.2.2.1
  exact FiniteRepresentation.SplitDegree.isIrreducible_of_comp κ _
    ((Weil.IsomorphismInvariance.irreducible_iff e).mpr hη.2.2.1)

end Langlands.BushnellKutzko.SplitTypeJacquet

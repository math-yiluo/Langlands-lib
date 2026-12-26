import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Group.GL.NormalizedCharacter

/-! # Block valuations of Levi projections are trivial on compact subgroups

Let `Q = M ⋉ N` be a parabolic decomposition with closed parabolic subgroup `Q.P` and
continuous Levi projection `Q.P → M`, and let `H : M → ℤⁿ` be a continuous homomorphism
(for instance Harish-Chandra's map `H_M` written in block coordinates). For every compact
subgroup `K` the composite `H ∘ proj_Q` is trivial on `Q.P ∩ K`: its image is a finite
subgroup of the torsion-free group `ℤⁿ`. This is the hypothesis on the Levi components of
`Q.P ∩ K` under which the unramified twists `π ⊗ q^{-⟨s, H(·)⟩}` have flat extensions.

The file proves
* `integerVector_eq_one_of_isCompact`: a continuous homomorphism into the discrete group
  `ℤⁿ` is trivial on compact subgroups;
* `projection_valuation_eq_one_of_isCompact`: the statement above for one
  decomposition;
* `LeviParabolic.isClosed_continuous_of_mem_parabolicsWithLevi`: closedness of the parabolic
  subgroup and continuity of the Levi projection pass from the standard decompositions
  `std i` to every `Q ∈ P(M) = parabolicsWithLevi std M`;
* `parabolicsWithLevi_valuation_projection_eq_one`: the combination of the two;
* `BlockValuation.continuous_ofComap`: block valuations `m ↦ (v(det m_i))_i` are continuous
  when `v` has open kernel;
* `isOpen_ker_canonicalOrdUnits`: the normalized order of a p-adic field has open kernel,
  so that the block valuations `splitBCBlockValuation`, `evenOrthogonalBlockValuation` and
  `unitaryBlockValuation` of the p-adic classical groups are continuous.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General GeneralLinear SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField

universe u v

section Compact

/-- A continuous homomorphism from a group to the discrete torsion-free group `ℤⁿ` is
trivial on every compact subgroup: the image of the subgroup is finite, so every element of
it has finite order. -/
theorem integerVector_eq_one_of_isCompact {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
    (f : G →* Multiplicative (Fin n → ℤ)) (hf : Continuous f) {J : Subgroup G}
    (hJ : IsCompact (J : Set G)) {j : G} (hj : j ∈ J) : f j = 1 := by
  have hfin : (f '' (J : Set G)).Finite := (hJ.image hf).finite_of_discrete
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => f j ^ k) (t := f '' (J : Set G))
    (fun k => ⟨j ^ k, J.pow_mem hj k, map_pow f j k⟩) hfin
  have h1 : f j ^ (b - a) = 1 := by
    have h2 : f j ^ a * f j ^ (b - a) = f j ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
      exact he.symm
    exact mul_left_cancel h2
  apply Multiplicative.toAdd.injective
  funext i
  have h3 : (b - a) • Multiplicative.toAdd (f j) i = 0 := by
    have h4 := congrArg (fun x : Multiplicative (Fin n → ℤ) => Multiplicative.toAdd x i) h1
    simpa using h4
  rcases smul_eq_zero.mp h3 with h | h
  · omega
  · simpa using h

/-- **The Levi valuation of a compact element is trivial.** Let `P = M ⋉ U` with `P`
closed, and let `H : M → ℤⁿ` be a homomorphism such that `p ↦ H(proj p)` is continuous on
`P`. Then `H(proj p) = 1` for every `p ∈ P ∩ K`, `K` a compact subgroup. -/
theorem projection_valuation_eq_one_of_isCompact {G : Type*} [Group G]
    [TopologicalSpace G] {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) {n : ℕ}
    (H : M →* Multiplicative (Fin n → ℤ)) (hP : IsClosed (P : Set G))
    (hH : Continuous fun p : P => H (h.projection p)) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (p : P) (hp : (p : G) ∈ K) : H (h.projection p) = 1 := by
  have hJ : IsCompact ((K.subgroupOf P : Subgroup P) : Set P) := by
    rw [Subgroup.coe_subgroupOf]
    exact hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact integerVector_eq_one_of_isCompact (H.comp h.projection) hH hJ hp

end Compact

section Transfer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closedness of the parabolic subgroup and continuity of the Levi projection pass from the
standard decompositions `std i` to every `Q ∈ parabolicsWithLevi std M`: if
`g M_i g⁻¹ = M`, `g P_i g⁻¹ = Q.P` and `g N_i g⁻¹ = Q.N`, then `Q.P` is the image of `P_i`
under the homeomorphism `x ↦ g x g⁻¹`, and `proj_Q p = g proj_i(g⁻¹ p g) g⁻¹`. -/
theorem LeviParabolic.isClosed_continuous_of_mem_parabolicsWithLevi {ι : Type*}
    {std : ι → Parabolic G} {M : Subgroup G}
    (hstd : ∀ i, IsClosed ((std i).P : Set G) ∧ Continuous (std i).split.projection)
    {Q : LeviParabolic M} (hQ : Q ∈ parabolicsWithLevi std M) :
    IsClosed (Q.P : Set G) ∧ Continuous Q.split.projection := by
  obtain ⟨i, g, hM, hP, hN⟩ := hQ
  have hPmem : ∀ x : G, x ∈ Q.P ↔ g⁻¹ * x * g ∈ (std i).P := fun x => by
    rw [← hP, mem_conjugateSubgroup]
  have hMmem : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ (std i).M := fun x => by
    rw [← hM, mem_conjugateSubgroup]
  have hNmem : ∀ x : G, x ∈ Q.N ↔ g⁻¹ * x * g ∈ (std i).N := fun x => by
    rw [← hN, mem_conjugateSubgroup]
  have hconj : Continuous fun x : G => g⁻¹ * x * g :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨?_, ?_⟩
  · have hset : (Q.P : Set G) = (fun x : G => g⁻¹ * x * g) ⁻¹' ((std i).P : Set G) := by
      ext x
      exact hPmem x
    rw [hset]
    exact (hstd i).1.preimage hconj
  · let φ : Q.P → (std i).P := fun p => ⟨g⁻¹ * (p : G) * g, (hPmem p).mp p.2⟩
    let ψ : (std i).M → M := fun m => ⟨g * (m : G) * g⁻¹, (hMmem _).mpr (by
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using m.2)⟩
    have hφ : Continuous φ := (hconj.comp continuous_subtype_val).subtype_mk _
    have hψ : Continuous ψ :=
      (((continuous_const.mul continuous_id).mul continuous_const).comp
        continuous_subtype_val).subtype_mk _
    have hproj : ∀ p : Q.P, Q.split.projection p = ψ ((std i).split.projection (φ p)) := by
      intro p
      rw [Q.split.projection_eq_iff, hNmem]
      have hmem := (std i).split.projection_inv_mul_mem (φ p)
      convert hmem using 1
      change g⁻¹ * ((g * (((std i).split.projection (φ p) : (std i).M) : G) * g⁻¹)⁻¹ *
        (p : G)) * g = (((std i).split.projection (φ p) : (std i).M) : G)⁻¹ *
          (g⁻¹ * (p : G) * g)
      group
    have heq : (fun p : Q.P => Q.split.projection p) =
        fun p => ψ ((std i).split.projection (φ p)) := funext hproj
    change Continuous fun p : Q.P => Q.split.projection p
    rw [heq]
    exact hψ.comp ((hstd i).2.comp hφ)

/-- **Levi valuations on `P(M)` are trivial on compact subgroups.** Let the standard
decompositions `std i` have closed parabolic subgroups and continuous Levi projections, let
`H : M → ℤⁿ` be a continuous homomorphism and `K` a compact subgroup. Then for every
`Q ∈ parabolicsWithLevi std M` and every `p ∈ Q.P ∩ K`, `H(proj_Q p) = 1`. -/
theorem parabolicsWithLevi_valuation_projection_eq_one {ι : Type*} (std : ι → Parabolic G)
    (M : Subgroup G) {n : ℕ} (H : M →* Multiplicative (Fin n → ℤ)) (hH : Continuous H)
    (hstd : ∀ i, IsClosed ((std i).P : Set G) ∧ Continuous (std i).split.projection)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    ∀ Q ∈ parabolicsWithLevi std M, ∀ p : Q.P, (p : G) ∈ K →
      H (Q.toParabolic.split.projection p) = 1 := by
  intro Q hQ p hp
  obtain ⟨hP, hc⟩ := LeviParabolic.isClosed_continuous_of_mem_parabolicsWithLevi hstd hQ
  exact projection_valuation_eq_one_of_isCompact Q.split H hP (hH.comp hc) hK p hp

end Transfer

section Valuation

/-- A homomorphism with open kernel from a topological group is continuous for every
topology on the target. -/
private theorem continuous_of_isOpen_ker {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Monoid A] [TopologicalSpace A] (f : G →* A)
    (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  let : DiscreteTopology (G ⧸ f.ker) := QuotientGroup.discreteTopology hf
  exact (continuous_of_discreteTopology (f := QuotientGroup.lift f.ker f le_rfl)).comp
    QuotientGroup.continuous_mk

variable {n : ℕ} (B : GeneralLinear.BlockShape n) {R : Type v} [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- The block valuation `m ↦ (v(det m_i))_i` on `∏_i GL_{n_i}(R)` is continuous when `v` has
open kernel. -/
theorem BlockValuation.continuous_levi (v : Rˣ →* Multiplicative ℤ)
    (hv : IsOpen (v.ker : Set Rˣ)) : Continuous (BlockValuation.levi B v) := by
  have hv' : Continuous v := continuous_of_isOpen_ker v hv
  exact continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp
    (hv'.comp (Matrix.GeneralLinearGroup.continuous_det.comp (continuous_apply i))))

/-- The block valuation on the preimage of the block Levi under a continuous homomorphism
`f : G → GL_n(R)` is continuous when `v` has open kernel. -/
theorem BlockValuation.continuous_ofComap {G : Type*} [Group G] [TopologicalSpace G]
    (v : Rˣ →* Multiplicative ℤ) (hv : IsOpen (v.ker : Set Rˣ))
    (f : G →* Langlands.GeneralLinear n R) (hf : Continuous f) :
    Continuous (BlockValuation.ofComap B v f) :=
  (BlockValuation.continuous_levi B v hv).comp ((B.leviEquivContinuous R).symm.continuous.comp
    ((hf.comp continuous_subtype_val).subtype_mk _))

end Valuation

/-- The normalized order `Fˣ → ℤ` of a p-adic field has open kernel `𝒪ˣ`. -/
theorem isOpen_ker_canonicalOrdUnits {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) :
    IsOpen ((PadicField.canonicalTopologicalData F).ordUnits.ker : Set F.Carrierˣ) := by
  rw [(PadicField.canonicalTopologicalData F).ker_ordUnits]
  exact (PadicField.canonicalTopologicalData F).isOpen_ker_normalizedAbsUnits

/-- The block valuation of a standard Levi subgroup of `Sp_{2n}` or `SO_{2n+1}` over a p-adic
field is continuous. -/
theorem continuous_splitBCBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (b : SplitBC.Family) {n : ℕ} (c : EvenOrthogonal.Cuts n) :
    Continuous (splitBCBlockValuation F b c) :=
  BlockValuation.continuous_ofComap _ _ (isOpen_ker_canonicalOrdUnits F) _ continuous_subtype_val

/-- The block valuation of a standard Levi subgroup of quasi-split `SO_{2m+2}` over a p-adic
field is continuous. -/
theorem continuous_evenOrthogonalBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (s : EvenOrthogonal.StandardFlag m d) :
    Continuous (evenOrthogonalBlockValuation F s) :=
  BlockValuation.continuous_ofComap _ _ (isOpen_ker_canonicalOrdUnits F) _
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)

/-- The block valuation of a standard Levi subgroup of a quasi-split unitary group over a
p-adic field is continuous. -/
theorem continuous_unitaryBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) :
    Continuous (unitaryBlockValuation F E b c) :=
  BlockValuation.continuous_ofComap _ _ (isOpen_ker_canonicalOrdUnits E) _ continuous_subtype_val

end Langlands.Endoscopy.GenericIntertwining

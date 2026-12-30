import Langlands.Endoscopy.LieKernel.NonstandardChangeCharts

/-! # Matching the roots of corresponding regular charts along a Levi triple -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeTriple

open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.LocalDuality
open NonstandardChangeRoots NonstandardChangeCharts

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] {A B : DiagramPinned F K}

local notation "b" => algebraBaseMap F K

set_option maxHeartbeats 1000000 in
/-- For corresponding regular points with identified centralizers, the roots of two regular
charts correspond through the triple. The bijection is equivariant for the Galois actions
and for negation, and the chart values of corresponding roots at corresponding rational
tangents differ by the positive scale of the triple. -/
theorem exists_triple_root_equiv (T : LeviTriple A B) (hGA : IsConnectedReductive A.group)
    (hGB : IsConnectedReductive B.group) {z : A.lie} {w : B.lie}
    (CA : LieTrace.RegularChart (G := A.group) z) (CB : LieTrace.RegularChart (G := B.group) w)
    (hTA : IsSplitTorus ((CommGroupScheme.baseChange b).obj CA.T).toGrp)
    (hTB : IsSplitTorus ((CommGroupScheme.baseChange b).obj CB.T).toGrp)
    {X : ToralPoint A.datum K} (hX : ToralRegular X)
    {e : centralizerLie A z ≃ₗ[F] centralizerLie B w} (he : T.IdentifiesCentralizers X z w e) :
    ∃ φ : {β // β ∈ rootFinset K CB.i} ≃ {α // α ∈ rootFinset K CA.i},
      (∀ (σ : K ≃ₐ[F] K) (β : {β // β ∈ rootFinset K CB.i})
        (hβ : characterLattice.galoisRepresentation F K CB.T σ β.val ∈ rootFinset K CB.i),
        (φ ⟨_, hβ⟩).val = characterLattice.galoisRepresentation F K CA.T σ (φ β).val) ∧
      (∀ (β : {β // β ∈ rootFinset K CB.i}) (hβ : -β.val ∈ rootFinset K CB.i),
        (φ ⟨_, hβ⟩).val = -(φ β).val) ∧
      ∃ c : {β // β ∈ rootFinset K CB.i} → K, (∀ β, c β ≠ 0) ∧
        ∀ (vA : lieKernel CA.T.toGrp F) (vB : lieKernel CB.T.toGrp F),
          Additive.ofMul (Lie.targetMap CB.i F vB) =
            (e ⟨_, chart_mem_centralizer CA vA⟩).val →
          ∀ β, chartValue K vB β.val = c β * chartValue K vA (φ β).val := by
  obtain ⟨g, h, hgz, hhw, hdir⟩ := he
  have hXB : ToralRegular (T.lieMap X) := DiscriminantRatioProof.toralRegular_lieMap T hX
  choose UA hUA using fun v : lieKernel CA.T.toGrp F =>
    IdentifiedCentralizersProof.exists_toral hX hgz (chart_mem_centralizer CA v)
  choose UB hUB using fun v : lieKernel CB.T.toGrp F =>
    IdentifiedCentralizersProof.exists_toral hXB hhw (chart_mem_centralizer CB v)
  obtain ⟨ΦA, hΦA⟩ := exists_root_equiv hGA CA hTA g UA hUA hX hgz
  obtain ⟨ΦB, hΦB⟩ := exists_root_equiv hGB CB hTB h UB hUB hXB hhw
  -- related rational tangents have transported toral points
  have hrel : ∀ (vA : lieKernel CA.T.toGrp F) (vB : lieKernel CB.T.toGrp F),
      Additive.ofMul (Lie.targetMap CB.i F vB) = (e ⟨_, chart_mem_centralizer CA vA⟩).val →
      UB vB = T.lieMap (UA vA) := by
    intro vA vB hv
    obtain ⟨U, hU, hU'⟩ := hdir ⟨_, chart_mem_centralizer CA vA⟩
    have h1 : U = UA vA := IdentifiedCentralizersProof.atTorus_unique hU (hUA vA)
    rw [← hv] at hU'
    rw [IdentifiedCentralizersProof.atTorus_unique (hUB vB) hU', h1]
  -- every rational tangent of the first chart has a related tangent of the second
  have hex : ∀ vA : lieKernel CA.T.toGrp F, ∃ vB : lieKernel CB.T.toGrp F,
      Additive.ofMul (Lie.targetMap CB.i F vB) = (e ⟨_, chart_mem_centralizer CA vA⟩).val :=
    fun vA => chart_surjective CB (e ⟨_, chart_mem_centralizer CA vA⟩).property
  let φ := ΦB.trans (T.τ.trans ΦA.symm)
  have hscale : ∀ (vA : lieKernel CA.T.toGrp F) (vB : lieKernel CB.T.toGrp F),
      Additive.ofMul (Lie.targetMap CB.i F vB) = (e ⟨_, chart_mem_centralizer CA vA⟩).val →
      ∀ β, chartValue K vB β.val = (T.b (ΦB β) : K) * chartValue K vA (φ β).val := by
    intro vA vB hv β
    rw [hΦB, hrel vA vB hv, DiscriminantRatioProof.lieMap_root, hΦA]
    simp [φ]
  have hb : ∀ β, (0 : ℚ) < T.b (ΦB β) := fun β => (T.roots (ΦB β)).1
  refine ⟨φ, fun σ β hβ => ?_, fun β hβ => ?_, fun β => (T.b (ΦB β) : K),
    fun β => Rat.cast_ne_zero.mpr (hb β).ne', hscale⟩
  · have hmem : characterLattice.galoisRepresentation F K CA.T σ (φ β).val ∈
        rootFinset K CA.i :=
      (rootFinset_isGaloisRootSet hGA CA.maximal hTA).galois_mem σ _ (φ β).property
    have := eq_of_pos_smul_chartValue hGA CA hTA g UA hUA hX hgz
      (α₁ := φ ⟨_, hβ⟩) (α₂ := ⟨_, hmem⟩) (hb ⟨_, hβ⟩) (hb β) fun vA => by
        obtain ⟨vB, hvB⟩ := hex vA
        rw [← hscale vA vB hvB, chartValue_galois, hscale vA vB hvB, map_mul, map_ratCast,
          chartValue_galois]
    exact congrArg Subtype.val this
  · have hmem : -(φ β).val ∈ rootFinset K CA.i :=
      (rootFinset_isGaloisRootSet hGA CA.maximal hTA).neg_mem _ (φ β).property
    have := eq_of_pos_smul_chartValue hGA CA hTA g UA hUA hX hgz
      (α₁ := φ ⟨_, hβ⟩) (α₂ := ⟨_, hmem⟩) (hb ⟨_, hβ⟩) (hb β) fun vA => by
        obtain ⟨vB, hvB⟩ := hex vA
        rw [← hscale vA vB hvB, chartValue_neg, hscale vA vB hvB, chartValue_neg]
        ring
    exact congrArg Subtype.val this

end Langlands.Endoscopy.LieKernel.NonstandardChangeTriple

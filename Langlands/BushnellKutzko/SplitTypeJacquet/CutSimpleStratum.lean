import Langlands.BushnellKutzko.SplitTypeJacquet.SupportFact
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SubfieldValuationShifts
import Langlands.BushnellKutzko.RefinementProof

/-! # Contractions from the centralizer and base uniformizers -/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko.BlockIdempotent

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsDiscreteValuationRing (subfieldIntegers F E)] in
include hφ in
private theorem coe_inverse_uniformizer :
    ((φ.symm (unif E) : subfieldIntegers F E) : E) = ((unif E : 𝒪[E]) : E) := by
  have h := hφ (φ.symm (unif E))
  rw [φ.apply_symm_apply] at h
  exact h.symm

/-- For a simple stratum, the cut unit built from the extension uniformizer satisfies
`IsTypeContraction` for `J(β, 𝔄)`. -/
theorem isTypeContraction_zetaE (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hS : S.IsSimple)
    (q : S.DefiningSequenceChoice) {β : E} (hβ : subfieldEmbedding F E V β = S.b)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ S.chain.stabilizer)
    (a : (S.chain.subfieldChain E hE).CuspidalLayerData)
    {m : ℕ} (hV : Module.finrank E V = m + 1) (j : ℕ) :
    let ε := cutF φ hφ S.chain hE a hV j
    IsTypeContraction (simpleJ S.chain S.n S.b q.tail) (upperGroup ε) (leviGroup ε)
      (lowerGroup ε) (zetaE φ hφ S.chain hE a hV j) := by
  intro ε
  let L := S.chain
  let J := simpleJ L S.n S.b q.tail
  let c := subfieldUnits F E V unifUnitE
  have hlat := simpleStratumLatticeProperties F V S hr hS q
  obtain ⟨_, _, _, ⟨R, hR⟩, hQH, hHJ, hJO, _⟩ := hlat.2.1
  have hRL : ∀ x ∈ R, x ∈ L.order := fun x hx => hJO (hR ▸ hx)
  have hQR : ∀ x ∈ centralizerLattice L S.b 0, x ∈ R := by
    intro x hx
    change x ∈ R.toSubmodule
    rw [hR]
    exact hHJ (hQH hx)
  have hJ : ∀ g : G, g ∈ J ↔ g ∈ L.unitFiltration 0 ∧ (g : A) ∈ R := by
    intro g
    have h := (simpleStratumGroupProperties F V S hr hS q).1 0
    change g ∈ (simpleJGroup L S.n S.b q.tail 0 : Set G) ↔ _
    rw [h.2]
    change g ∈ L.unitFiltration 0 ∧ (g : A) ∈ simpleJLattice L S.n S.b q.tail ↔ _
    rw [← hR]
    rfl
  have hεR : ε ∈ R := by
    refine hQR ε ⟨L.mem_order_iff_mem_endFiltration.mp (cutF_mem_order φ hφ L hE a hV j), ?_⟩
    change (adjointMap 𝒪[F] S.b) ε = 0
    have h := (restrictScalars_commute (F := F) (cutE φ hφ L hE a hV j) β).symm.eq
    rw [hβ] at h
    exact sub_eq_zero.mpr h
  have hcβ : c ∈ centralizerUnitGroup S.b := by
    change Commute S.b (c : A)
    rw [← hβ]
    exact (Commute.all β ((unifUnitE : Eˣ) : E)).map (subfieldEmbedding F E V)
  have hcR : (c : A) ∈ R := by
    refine hQR _ ⟨L.mem_order_iff_mem_endFiltration.mp ?_, sub_eq_zero.mpr hcβ⟩
    apply (L.mem_order).mpr
    intro i v hv
    change ((unifUnitE : Eˣ) : E) • v ∈ L.lattice i
    rw [show ((unifUnitE : Eˣ) : E) = ((φ.symm (unif E) : subfieldIntegers F E) : E) from
      (coe_inverse_uniformizer φ hφ).symm]
    exact L.subfieldInteger_smul_mem E hE i _ hv
  have hcN : c ∈ relativeOrderNormalizer L S.b := ⟨hcβ, hE unifUnitE⟩
  have hzero : simpleJLayer L S.n S.b q.tail 0 = R.toSubmodule := by
    rw [hR, simpleJLayer, Nat.cast_zero, ← L.toSubmodule_order, inf_eq_left.mpr hJO]
  have hnorm : ∀ x ∈ R, (c : A) * x * ((c⁻¹ : G) : A) ∈ R ∧
      ((c⁻¹ : G) : A) * x * c ∈ R := by
    intro x hx
    have h₁ := ((hlat.2.2.2.1 0).2 c hcN x).2
    have h₂ := ((hlat.2.2.2.1 0).2 c⁻¹ ((relativeOrderNormalizer L S.b).inv_mem hcN) x).2
    rw [hzero] at h₁ h₂
    refine ⟨h₁.mpr hx, ?_⟩
    change ((c⁻¹ : G) : A) * x * c ∈ R.toSubmodule
    simpa only [inv_inv] using h₂.mpr hx
  exact isTypeContraction_cutUnit L R J hJ hRL (isIdempotentElem_cutF φ hφ L hE a hV j) hεR
    (fun _ hx => cutF_offDiagonal φ hφ L hE a hV j hx) c
    (subfieldUnits_comm_cutF φ hφ L hE a hV j unifUnitE) hcR hnorm

section Transfer

variable (L : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
  (a : (L.subfieldChain E hE).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1) (j : ℕ)

local notation "ε" => cutF φ hφ L hE a hV j
local notation "he" => isIdempotentElem_cutF φ hφ L hE a hV j

private def cutSubfieldUnit : Eˣ →* G where
  toFun u := cutUnit he (subfieldUnits F E V u) (subfieldUnits_comm_cutF φ hφ L hE a hV j u)
  map_one' := by
    apply Units.ext
    simp only [val_cutUnit, map_one, Units.val_one, one_mul]
    abel
  map_mul' x y := by
    apply Units.ext
    simp only [val_cutUnit, map_mul, Units.val_mul]
    exact (cut_mul_cut he (subfieldUnits_comm_cutF φ hφ L hE a hV j y)).symm

private theorem cutSubfieldUnit_mem_relativeUnitFiltration (β : E)
    (u : (subfieldIntegers F E)ˣ) :
    cutSubfieldUnit φ hφ L hE a hV j (subfieldIntegerUnits E u) ∈
      relativeUnitFiltration L (subfieldEmbedding F E V β) 0 := by
  let f := cutSubfieldUnit φ hφ L hE a hV j
  have hs (w : (subfieldIntegers F E)ˣ) :
      ((subfieldUnits F E V (subfieldIntegerUnits E w) : G) : A) ∈ L.order :=
    L.mem_order.mpr fun i _ hv => L.subfieldInteger_smul_mem E hE i w.val hv
  have hO (w : (subfieldIntegers F E)ˣ) : (f (subfieldIntegerUnits E w) : A) ∈ L.order := by
    have hε := cutF_mem_order φ hφ L hE a hV j
    exact add_mem (mul_mem (hs w) hε) (sub_mem (one_mem L.order) hε)
  refine ⟨?_, L.mem_unitFiltration_zero.mpr ⟨hO u, ?_⟩⟩
  · change Commute (subfieldEmbedding F E V β) (f (subfieldIntegerUnits E u) : A)
    change Commute (subfieldEmbedding F E V β)
      (subfieldEmbedding F E V ((subfieldIntegerUnits E u : Eˣ) : E) * ε + (1 - ε))
    have hε := (restrictScalars_commute (F := F) (cutE φ hφ L hE a hV j) β).symm
    exact ((Commute.all β _).map (subfieldEmbedding F E V)).mul_right hε |>.add_right
      ((Commute.one_right _).sub_right hε)
  · simpa only [map_inv] using hO u⁻¹

/-- The cut unit for a base uniformizer is an integral centralizer unit times a natural
power of `zetaE`, and the factors commute. -/
theorem exists_zetaF_factorization [IsFractionRing (subfieldIntegers F E) E] (β : E)
    {πF : 𝒪[F]} (hπF : Irreducible πF) :
    ∃ u ∈ relativeUnitFiltration L (subfieldEmbedding F E V β) 0, ∃ k : ℕ,
      Commute u (zetaE φ hφ L hE a hV j) ∧
      contraction he (scalarUnit (V := V) (πF : F) (coe_uniformizer_ne_zero hπF))
        (scalarUnit_comm _ _) = u * zetaE φ hφ L hE a hV j ^ k := by
  let f := cutSubfieldUnit φ hφ L hE a hV j
  have hϖ : Irreducible (φ.symm (unif E)) := (unif_irreducible (F := E)).map φ.symm
  have hϖunit : subfieldIntegerUnit E hϖ.ne_zero = unifUnitE :=
    Units.ext (coe_inverse_uniformizer φ hφ)
  obtain ⟨k, u, hu⟩ := subfieldUnit_factorization E hϖ (baseIntegerUnit E hπF.ne_zero)
  have hshift := L.fieldShift_eq_mul_of_factorization E hE hϖ.ne_zero hu
  change (L.fieldShift E hE (Units.mk0 (algebraMap F E (πF : F)) _)).toAdd = _ at hshift
  rw [L.fieldShift_baseUniformizer E hE hπF] at hshift
  have hmul : 0 ≤ (L.fieldShift E hE (subfieldIntegerUnit E hϖ.ne_zero)).toAdd * k := by
    rw [← hshift]
    positivity
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_right hmul
    (L.fieldShift_uniformizer_pos E hE hϖ)
  rw [hϖunit, ← Int.toNat_of_nonneg hk, zpow_natCast] at hu
  have hm := cutSubfieldUnit_mem_relativeUnitFiltration φ hφ L hE a hV j β u
  refine ⟨f (subfieldIntegerUnits E u), hm, k.toNat, (Commute.all _ _).map f, ?_⟩
  have hbase : f (baseIntegerUnit E hπF.ne_zero) =
      contraction he (scalarUnit (V := V) (πF : F) (coe_uniformizer_ne_zero hπF))
        (scalarUnit_comm _ _) := by
    apply Units.ext
    change subfieldEmbedding F E V (algebraMap F E (πF : F)) * ε + (1 - ε) = _
    rw [(subfieldEmbedding F E V).commutes]
    rfl
  rw [← hbase, hu, map_mul, map_pow]
  rfl

end Transfer

end Langlands.BushnellKutzko.SplitTypeJacquet

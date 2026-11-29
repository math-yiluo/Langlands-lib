import Langlands.BushnellKutzko.LatticeFullness
import Langlands.BushnellKutzko.SimpleStratumUnitGroups
import Langlands.BushnellKutzko.BetaExtensionTwist.SimpleLayerDual
import Langlands.BushnellKutzko.TameCorestrictionProof
import Langlands.BushnellKutzko.AdjointCentralizer
import Langlands.BushnellKutzko.RefinementElementExactness
import Langlands.BushnellKutzko.RelativeLatticeChain
import Langlands.BushnellKutzko.SubfieldLatticeChain

/-! # Comparing the level-one lattices of two simple strata with the same element -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V

theorem isFullSubmodule_simpleHLayer (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A) (k : ℕ) : IsFullSubmodule (simpleHLayer L n β tail k) := by
  obtain ⟨m, hH, -⟩ := exists_endFiltration_le_simpleLattices L n β tail
  exact (L.isFullSubmodule_endFiltration (max m k)).mono
    (le_inf ((L.endFiltration_antitone (le_max_left _ _)).trans hH)
      (L.endFiltration_antitone (le_max_right _ _)))

theorem isFullSubmodule_simpleJLayer (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A) (k : ℕ) : IsFullSubmodule (simpleJLayer L n β tail k) := by
  obtain ⟨m, -, hJ⟩ := exists_endFiltration_le_simpleLattices L n β tail
  exact (L.isFullSubmodule_endFiltration (max m k)).mono
    (le_inf ((L.endFiltration_antitone (le_max_left _ _)).trans hJ)
      (L.endFiltration_antitone (le_max_right _ _)))

theorem fg_simpleHLayer (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A) (k : ℕ) :
    (simpleHLayer L n β tail k).FG :=
  Submodule.FG.of_le (L.fg_endFiltration k) inf_le_right

theorem fg_simpleJLayer (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A) (k : ℕ) :
    (simpleJLayer L n β tail k).FG :=
  Submodule.FG.of_le (L.fg_endFiltration k) inf_le_right

/-- The exact sequences of BK93 (3.1.16) at level one for a simple stratum `[𝔄,n,0,β]`:
a tame corestriction `s` cuts out `a_β(𝔍¹)` from the trace dual of `𝔥¹` and maps that dual onto
the image of `𝔄`, and `𝔍¹` meets the centralizer in `𝔔 = 𝔓 ∩ B`. -/
theorem simpleLayer_corestriction_exact (β : A) (hf : IsField (elementAlgebra β))
    (s : letI := hf.toField; TameCorestriction 𝒪[F] F (elementAlgebra β) V)
    (S : Stratum 𝒪[F] F V) (hb : S.b = β) (hr : S.r = 0)
    (hnorm : letI := hf.toField
      ∀ a : (elementAlgebra β)ˣ, subfieldUnits F (elementAlgebra β) V a ∈ S.chain.stabilizer)
    (q : S.DefiningSequenceChoice) :
    letI := hf.toField
    let H := simpleHLayer S.chain S.n S.b q.tail 1
    let J := simpleJLayer S.chain S.n S.b q.tail 1
    let a := (adjointMap 𝒪[F] β).toAddMonoidHom
    (traceLatticeDual H).toAddSubgroup ⊓ s.toAddMonoidHom.ker = J.toAddSubgroup.map a ∧
    (traceLatticeDual H).toAddSubgroup.map s.toAddMonoidHom =
      (S.chain.endFiltration 0).toAddSubgroup.map s.toAddMonoidHom ∧
    J.toAddSubgroup ⊓ a.ker = (centralizerLattice S.chain β 1).toAddSubgroup := by
  subst hb
  let := hf.toField
  intro H J a
  have := S.chain.finiteDimensional
  obtain ⟨hdual, hsum⟩ := simpleLayer_traceDual_adjoint S hr q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hϖ0 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hsurj := s.surjective_of_clearing S.chain hnorm hϖ0
    (fun x => S.chain.exists_uniformizer_pow_mem_endFiltration hϖ x 0)
  have hker := s.range_adjointMap_eq_ker (elementGenerator S.b) (adjoin_elementGenerator S.b) hsurj
  have hgen : subfieldEmbedding F (elementAlgebra S.b) V (elementGenerator S.b) = S.b :=
    subfieldEmbedding_elementGenerator S.b hf
  rw [hgen] at hker
  have hadj (y : A) : adjointMap F S.b y = a y := rfl
  have hs_adj (y : A) : s (a y) = 0 := by
    have h := s.adjointMap_eq_zero (elementGenerator S.b) y
    rwa [hgen] at h
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddSubgroup.mem_map,
      Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨hx, hsx⟩
      have hx' : x ∈ s.toLinearMap.ker := by
        rw [LinearMap.mem_ker, s.toLinearMap_apply]
        exact hsx
      rw [← hker] at hx'
      obtain ⟨y, rfl⟩ := hx'
      rw [hadj] at hx ⊢
      obtain ⟨j, hj, hjy⟩ := (hdual y).mp hx
      exact ⟨j, hj, hjy⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hs_adj j⟩
      rw [hsum]
      exact Submodule.mem_sup_left ⟨j, hj, rfl⟩
  · ext y
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hsum] at hx
      obtain ⟨u, hu, o, ho, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨j, -, rfl⟩ := hu
      refine ⟨o, ho, ?_⟩
      change s o = s (adjointMap 𝒪[F] S.b j + o)
      rw [map_add, show s (adjointMap 𝒪[F] S.b j) = 0 from hs_adj j, zero_add]
    · rintro ⟨o, ho, rfl⟩
      refine ⟨o, ?_, rfl⟩
      rw [hsum]
      exact Submodule.mem_sup_right ho
  · ext x
    simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨hx, hax⟩
      exact ⟨hx.2, hax⟩
    · intro hx
      exact ⟨(centralizer_le_simpleLayers S.chain S.n S.b q.tail).2 hx, hx.2⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem normalization_transport {β b : A} (hbb : b = β) (hf : IsField (elementAlgebra β))
    (hf' : IsField (elementAlgebra b)) (L : LatticeChain 𝒪[F] F V)
    (h : letI := hf'.toField
      ∀ a : (elementAlgebra b)ˣ, subfieldUnits F (elementAlgebra b) V a ∈ L.stabilizer) :
    letI := hf.toField
    ∀ a : (elementAlgebra β)ˣ, subfieldUnits F (elementAlgebra β) V a ∈ L.stabilizer := by
  subst hbb
  exact h

/-- Restriction of scalars from `End_E(V)` to `End_F(V)` as an additive map. -/
def restrictScalarsAddHom (E : Type*) [Field E] [Algebra F E] [Module E V]
    [IsScalarTower F E V] : Module.End E V →+ A where
  toFun y := y.restrictScalars F
  map_zero' := rfl
  map_add' _ _ := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem restrictScalarsAddHom_injective (E : Type*) [Field E] [Algebra F E] [Module E V]
    [IsScalarTower F E V] : Function.Injective (restrictScalarsAddHom (F := F) (V := V) E) :=
  LinearMap.restrictScalars_injective F

/-- A tame corestriction maps a normalized order onto its intersection with `End_E(V)`. -/
theorem map_tameCorestriction_order [FiniteDimensional F V] {E : Type*} [Field E] [Algebra F E]
    [Module E V] [IsScalarTower F E V] (s : TameCorestriction 𝒪[F] F E V)
    (L : LatticeChain 𝒪[F] F V) (hn : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    (L.endFiltration 0).toAddSubgroup.map s.toAddMonoidHom =
      (L.endFiltration 0).toAddSubgroup.comap (restrictScalarsAddHom E) := by
  have h := (tameCorestriction F V E).2.2 s L hn 0
  ext y
  change (∃ x ∈ L.endFiltration 0, s x = y) ↔ y.restrictScalars F ∈ L.endFiltration 0
  have h' : y ∈ s '' (L.endFiltration 0 : Set A) ↔ y.restrictScalars F ∈ L.endFiltration 0 := by
    rw [h]
    rfl
  rw [← h']
  rfl

set_option maxHeartbeats 1000000 in
/-- The centralizer side of BK93 (5.1.2): a tame corestriction maps the two orders onto the
hereditary orders `𝔅ᵢ` of the relative chains, and trace duality over `E` gives
`(𝔅₂ : 𝔅₁) = (𝔔₁ : 𝔔₂)`. The two radicals are commensurable. -/
theorem centralizer_indexRatio_corestriction (β : A) (hf : IsField (elementAlgebra β))
    (s : letI := hf.toField; TameCorestriction 𝒪[F] F (elementAlgebra β) V)
    (L₁ L₂ : LatticeChain 𝒪[F] F V)
    (hn₁ : letI := hf.toField
      ∀ a : (elementAlgebra β)ˣ, subfieldUnits F (elementAlgebra β) V a ∈ L₁.stabilizer)
    (hn₂ : letI := hf.toField
      ∀ a : (elementAlgebra β)ˣ, subfieldUnits F (elementAlgebra β) V a ∈ L₂.stabilizer) :
    letI := hf.toField
    indexRatio ((L₂.endFiltration 0).toAddSubgroup.map s.toAddMonoidHom)
        ((L₁.endFiltration 0).toAddSubgroup.map s.toAddMonoidHom) =
      indexRatio (centralizerLattice L₁ β 1).toAddSubgroup
        (centralizerLattice L₂ β 1).toAddSubgroup ∧
    (centralizerLattice L₂ β 1).toAddSubgroup.relIndex
      (centralizerLattice L₁ β 1).toAddSubgroup ≠ 0 ∧
    (centralizerLattice L₁ β 1).toAddSubgroup.relIndex
      (centralizerLattice L₂ β 1).toAddSubgroup ≠ 0 := by
  let := hf.toField
  let E := elementAlgebra β
  have := L₁.finiteDimensional
  have himage := (tameCorestriction F V E).2.2
  let := L₁.finiteDimensional_subfield E
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  have : FiniteDimensional E V := Module.Finite.of_restrictScalars_finite F E V
  let C₁ := L₁.relativeLatticeChain hn₁ (isIntegral_iff_mem_spectralInteger F E)
  let C₂ := L₂.relativeLatticeChain hn₂ (isIntegral_iff_mem_spectralInteger F E)
  let ι := restrictScalarsAddHom (F := F) (V := V) E
  have hι : Function.Injective ι := restrictScalarsAddHom_injective E
  have hgen : subfieldEmbedding F E V (elementGenerator β) = β :=
    subfieldEmbedding_elementGenerator β hf
  have hkerA := ker_adjointMap_eq_range_restrictScalars (V := V) (elementGenerator β)
    (adjoin_elementGenerator β)
  rw [hgen] at hkerA
  have hcent (L : LatticeChain 𝒪[F] F V) (hn : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
      ((L.relativeLatticeChain hn (isIntegral_iff_mem_spectralInteger F E)).endFiltration
        1).toAddSubgroup.map ι = (centralizerLattice L β 1).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(L.mem_relativeLatticeChain_endFiltration hn _ 1 y).mp hy, ?_⟩
      have hm : y.restrictScalars F ∈ LinearMap.ker (adjointMap F β) := by
        rw [hkerA]
        exact ⟨y, rfl⟩
      exact hm
    · rintro ⟨hx, hax⟩
      have hm : x ∈ LinearMap.ker (adjointMap F β) := hax
      rw [hkerA] at hm
      obtain ⟨y, rfl⟩ := hm
      exact ⟨y, (L.mem_relativeLatticeChain_endFiltration hn _ 1 y).mpr hx, rfl⟩
  obtain ⟨hEd, hc₁₂, hc₂₁⟩ := LatticeChain.indexRatio_order_radical C₁ C₂
  have hrel₁ : (C₁.endFiltration 0).toAddSubgroup = (L₁.endFiltration 0).toAddSubgroup.comap ι :=
    AddSubgroup.ext fun y => L₁.mem_relativeLatticeChain_endFiltration hn₁ _ 0 y
  have hrel₂ : (C₂.endFiltration 0).toAddSubgroup = (L₂.endFiltration 0).toAddSubgroup.comap ι :=
    AddSubgroup.ext fun y => L₂.mem_relativeLatticeChain_endFiltration hn₂ _ 0 y
  refine ⟨?_, ?_, ?_⟩
  · rw [map_tameCorestriction_order s L₁ hn₁, map_tameCorestriction_order s L₂ hn₂, ← hrel₁,
      ← hrel₂, hEd, ← hcent L₁ hn₁, ← hcent L₂ hn₂, indexRatio_map_of_injective hι]
  · rw [← hcent L₁ hn₁, ← hcent L₂ hn₂, AddSubgroup.relIndex_map_map_of_injective _ _ hι]
    exact hc₁₂
  · rw [← hcent L₁ hn₁, ← hcent L₂ hn₂, AddSubgroup.relIndex_map_map_of_injective _ _ hι]
    exact hc₂₁

/-- **BK93 (5.1.2), lattice form.** For two simple strata `[𝔄ᵢ,nᵢ,0,β]` with the same element,
the generalized indices of the level-one lattices satisfy
`(𝔍¹₁ : 𝔍¹₂)(𝔥¹₁ : 𝔥¹₂) = (𝔔₁ : 𝔔₂)²`, where `𝔔ᵢ = 𝔓ᵢ ∩ B`. -/
theorem simpleLayer_indexRatio_identity (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b)
    (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0) (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice) :
    indexRatio (simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup
        (simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup *
      indexRatio (simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup
        (simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup =
      indexRatio (centralizerLattice S₁.chain S₁.b 1).toAddSubgroup
        (centralizerLattice S₂.chain S₂.b 1).toAddSubgroup ^ 2 := by
  obtain ⟨hf, hnorm₁⟩ := hs₁.1.1
  obtain ⟨hf₂, hnorm₂⟩ := hs₂.1.1
  have hnorm₂' := normalization_transport hb hf hf₂ S₂.chain hnorm₂
  let β := S₁.b
  let := hf.toField
  let E := elementAlgebra β
  have := S₁.chain.finiteDimensional
  obtain ⟨⟨s⟩, -, -⟩ := tameCorestriction F V E
  obtain ⟨ea₁, eb₁, ec₁⟩ := simpleLayer_corestriction_exact β hf s S₁ rfl hr₁ hnorm₁ q₁
  obtain ⟨ea₂, eb₂, ec₂⟩ := simpleLayer_corestriction_exact β hf s S₂ hb hr₂ hnorm₂' q₂
  have hQ₂ : centralizerLattice S₂.chain S₂.b 1 = centralizerLattice S₂.chain β 1 := by rw [hb]
  rw [hQ₂]
  obtain ⟨hOQ, hQ₁₂, hQ₂₁⟩ :=
    centralizer_indexRatio_corestriction β hf s S₁.chain S₂.chain hnorm₁ hnorm₂'
  obtain ⟨-, hsum₁⟩ := simpleLayer_traceDual_adjoint S₁ hr₁ q₁
  obtain ⟨-, hsum₂⟩ := simpleLayer_traceDual_adjoint S₂ hr₂ q₂
  have hfgd (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
      (hs : traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1) =
        (simpleJLayer S.chain S.n S.b q.tail 1).map (adjointMap 𝒪[F] S.b) ⊔
          S.chain.endFiltration 0) :
      (traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1)).FG := by
    rw [hs]
    exact ((fg_simpleJLayer _ _ _ _ 1).map _).sup (S.chain.fg_endFiltration 0)
  have hfulld (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
      (hs : traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1) =
        (simpleJLayer S.chain S.n S.b q.tail 1).map (adjointMap 𝒪[F] S.b) ⊔
          S.chain.endFiltration 0) :
      IsFullSubmodule (traceLatticeDual (simpleHLayer S.chain S.n S.b q.tail 1)) := by
    rw [hs]
    exact (S.chain.isFullSubmodule_endFiltration 0).mono le_sup_right
  obtain ⟨N, hN₁, hN₂⟩ := (isFullSubmodule_simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1)
    |>.exists_pow_smul_le_inf (isFullSubmodule_simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1)
      (fg_simpleHLayer _ _ _ _ 1) (fg_simpleHLayer _ _ _ _ 1)
  have hH := indexRatio_traceLatticeDual (fg_simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1)
    (fg_simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1) (hfgd S₁ q₁ hsum₁) (hfgd S₂ q₂ hsum₂)
    hN₁ hN₂
  have hJ₁₂ := relIndex_ne_zero_of_isFull
    (isFullSubmodule_simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1)
    (isFullSubmodule_simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1) (fg_simpleJLayer _ _ _ _ 1)
  have hJ₂₁ := relIndex_ne_zero_of_isFull
    (isFullSubmodule_simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1)
    (isFullSubmodule_simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1) (fg_simpleJLayer _ _ _ _ 1)
  have hD₁₂ := relIndex_ne_zero_of_isFull (hfulld S₁ q₁ hsum₁) (hfulld S₂ q₂ hsum₂)
    (hfgd S₁ q₁ hsum₁)
  have hD₂₁ := relIndex_ne_zero_of_isFull (hfulld S₂ q₂ hsum₂) (hfulld S₁ q₁ hsum₁)
    (hfgd S₂ q₂ hsum₂)
  exact indexRatio_mul_eq_sq_of_exact s.toAddMonoidHom (adjointMap 𝒪[F] β).toAddMonoidHom
    ea₁ ea₂ eb₁ eb₂ ec₁ ec₂ hH hOQ hJ₁₂ hJ₂₁ hD₁₂ hD₂₁ hQ₁₂ hQ₂₁

end Langlands.BushnellKutzko

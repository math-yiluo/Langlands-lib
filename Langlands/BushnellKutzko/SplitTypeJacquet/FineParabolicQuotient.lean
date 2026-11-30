import Langlands.BushnellKutzko.SplitTypeJacquet.MaximalJQuotient
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardType

/-! # A fine order inside the maximal finite quotient -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear
open scoped Pointwise

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (M : Stratum 𝒪[F] F V) (hM : ∀ t : Eˣ, subfieldUnits F E V t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E V β = M.b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (A : LatticeChain 𝒪[F] F V) (hA : ∀ t : Eˣ, subfieldUnits F E V t ∈ A.stabilizer)
  (L : LatticeChain 𝒪[E] E V) (hL : centralizerChain φ hφ A hA = L)
  (hAM : A.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h0 : (centralizerChain φ hφ M.chain hM).lattice 0 = L.lattice 0)

local notation "C" => centralizerChain (F := F) (E := E) (V := V) φ hφ M.chain hM

variable {d : Fin L.period → ℕ}
  (c : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[E] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
  {m : ℕ} (ν : Fin (m + 1) ≃ Σ i : Fin L.period, Fin (d i))
  (D : BlockShape (m + 1))
  (hD : ∀ i j, ((ν i).1 : ℕ) < ((ν j).1 : ℕ) ↔ blkOf D j < blkOf D i)

local notation "FineUnits" => relativeUnitFiltration A M.b 0
local notation "U" => relativeUnitFiltration M.chain M.b 0
local notation "U1" => A.unitFiltration 1
local notation "Q" => BlockShape.parabolic D
local notation "eU" => centralizerUnitEquiv (F := F) (E := E) (V := V) (β := β)
  φ hφ M.chain hM hb hβ 0
local notation "redU" => maximalRelativeReduction (F := F) (E := E) (V := V)
  (β := β) (d := d) (m := m) φ hφ M hM hb hβ L hper h0 c hϖ ν

include hAM in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem fineRelativeUnits_le_maximal : FineUnits ≤ U :=
  fun _ hx => ⟨hx.1, hAM hx.2⟩

local notation "inBU" => Subgroup.inclusion (fineRelativeUnits_le_maximal M A hAM)

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem restrict_centralizerUnitEquiv_symm (g : U) :
    relativeEndUnits E ((eU).symm g).val = g.val := by
  rw [← coe_centralizerUnitEquiv φ hφ M.chain hM hb hβ 0, MulEquiv.apply_symm_apply]

include hL hD in
theorem maximalRelativeReduction_mem_parabolic_iff (x : U) :
    (redU) x ∈ Q 𝓀[E] ↔ x.val ∈ FineUnits := by
  change maximalReduction L (C) hper h0 c hϖ ν ((eU).symm x) ∈ Q 𝓀[E] ↔ _
  rw [maximalReduction_mem_parabolic_iff L (C) hper h0 c hϖ ν (B := D) hD, ← hL,
    ← relativeEndUnits_mem_relativeUnitFiltration φ hφ A hA hb hβ,
    restrict_centralizerUnitEquiv_symm φ hφ M hM hb hβ]

/-- The fine relative units reduce to the finite parabolic in the maximal quotient. -/
def fineUnitReduction : FineUnits →* Q 𝓀[E] := by
  let f : FineUnits →* GeneralLinear (m + 1) 𝓀[E] := (redU).comp (inBU)
  refine f.codRestrict (Q 𝓀[E]) (fun x => ?_)
  change (redU) ((inBU) x) ∈ Q 𝓀[E]
  exact (maximalRelativeReduction_mem_parabolic_iff φ hφ M hM hb hβ A hA L hL
    hper h0 c hϖ ν D hD ((inBU) x)).mpr x.property

local notation "redB" => fineUnitReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD

theorem fineUnitReduction_surjective : Function.Surjective (redB) := by
  intro p
  obtain ⟨g, hg⟩ := maximalReduction_surjective L (C) hper h0 c hϖ ν p.val
  let x : U := (eU) g
  have hx : (redU) x = p.val := by
    change maximalReduction L (C) hper h0 c hϖ ν ((eU).symm ((eU) g)) = p.val
    rw [MulEquiv.symm_apply_apply, hg]
  have hB : x.val ∈ FineUnits := by
    apply (maximalRelativeReduction_mem_parabolic_iff φ hφ M hM hb hβ A hA L hL hper h0 c hϖ ν D hD x).mp
    rw [hx]
    exact p.property
  exact ⟨⟨x.val, hB⟩, Subtype.ext hx⟩

private theorem fineUnitReduction_kills_congruence_after_levi :
    (U1).subgroupOf FineUnits ≤ ((D.leviProjection 𝓀[E]).comp (redB)).ker := by
  intro x hx
  let g := (eU).symm ((inBU) x)
  have hg : relativeEndUnits E g.val = x.val :=
    restrict_centralizerUnitEquiv_symm φ hφ M hM hb hβ ((inBU) x)
  have hg₁ : g.val ∈ L.unitFiltration 1 := by
    rw [← hL]
    apply (relativeEndUnits_mem_relativeUnitFiltration φ hφ A hA hb hβ _ _).mp
    rw [hg]
    exact ⟨x.property.1, hx⟩
  let y := maximalUnitCoordinates L (C) hper h0 c hϖ ν g
  have hy : y.val ∈ J1 E (blkOf D) := by
    apply (stdToAut_mem_unitFiltration_one_iff L c hϖ ν hD y.val).mp
    rw [coe_maximalUnitCoordinates, MulEquiv.apply_symm_apply]
    exact hg₁
  exact leviProjection_eq_one_of_mem_unipotentSubgroup ((redB) x)
    (red_mem_unipotentSubgroup_of_mem_J1 (B := D) y hy)

private theorem fineRelativeUnits_le_normalizer :
    FineUnits ≤ Subgroup.normalizer ((U1) : Set (Module.End F V)ˣ) := by
  rw [(normalizer F V A).2.2.1 1]
  exact fun _ hx => ((normalizer F V A).1 0).1 hx.2

/-- The Levi projection of fine reduction extends over the first ambient congruence
subgroup by sending that subgroup to the identity. -/
def fineLeviReduction : (FineUnits ⊔ U1 : Subgroup (Module.End F V)ˣ) →* D.Levi 𝓀[E] :=
  extendProductHom
    (fineRelativeUnits_le_normalizer M A)
    ((D.leviProjection 𝓀[E]).comp (redB))
    (fineUnitReduction_kills_congruence_after_levi φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD)

theorem fineLeviReduction_apply_fineUnits (b : FineUnits) :
    fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD
      (Subgroup.inclusion le_sup_left b) = D.leviProjection 𝓀[E] ((redB) b) :=
  extendProductHom_apply_left _ _ _ b

theorem fineLeviReduction_apply_congruence (u : U1) :
    fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD
      (Subgroup.inclusion le_sup_right u) = 1 :=
  extendProductHom_apply_right _ _ _ u

variable (hr : M.r = 0) (hs : M.IsSimple) (q : M.DefiningSequenceChoice)

local notation "J" => simpleJ M.chain M.n M.b q.tail
local notation "J₁" => simpleJGroup M.chain M.n M.b q.tail 1
local notation "P" => (FineUnits ⊔ J₁ : Subgroup (Module.End F V)ˣ)
local notation "redJ" => maximalJReduction (F := F) (E := E) (V := V) (β := β)
  (d := d) (m := m) φ hφ M hM hb hβ L hper h0 c hϖ ν hr hs q

include hAM in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem fineParabolic_le_maximalJ : P ≤ J :=
  sup_le ((fineRelativeUnits_le_maximal M A hAM).trans (relativeUnitFiltration_le_simpleJ _ _ _ _))
    (simpleJGroup_one_le_simpleJ _ _ _ _)

local notation "inPJ" => Subgroup.inclusion (fineParabolic_le_maximalJ M A hAM q)

private theorem maximalJReduction_apply_fineUnits (b : FineUnits) :
    (redJ) (Subgroup.inclusion
      ((fineRelativeUnits_le_maximal M A hAM).trans (relativeUnitFiltration_le_simpleJ _ _ _ _)) b) =
      ((redB) b).val := by
  exact maximalJReduction_apply_relativeUnits φ hφ M hM hb hβ L hper h0 c hϖ ν
    hr hs q ((inBU) b)

include hL hD hAM in
/-- The inverse image of the finite parabolic in maximal `J` is the product of the fine
relative units and the first maximal `J` group. -/
theorem maximalJReduction_mem_parabolic_iff (g : J) :
    (redJ) g ∈ Q 𝓀[E] ↔ g.val ∈ P := by
  let preimage := (Q 𝓀[E]).comap (redJ)
  have hright := simpleJGroup_one_le_simpleJ M.chain M.n M.b q.tail
  have hleft := (fineRelativeUnits_le_maximal M A hAM).trans
    (relativeUnitFiltration_le_simpleJ M.chain M.n M.b q.tail)
  have hred (b : FineUnits) :
      (redJ) (Subgroup.inclusion hleft b) = ((redB) b).val :=
    maximalJReduction_apply_fineUnits φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD hr hs q b
  have hker : (redJ).ker = (J₁).subgroupOf J :=
    maximalJReduction_ker φ hφ M hM hb hβ L hper h0 c hϖ ν hr hs q
  have hP : P ≤ preimage.map (J).subtype := by
    apply sup_le
    · intro b hb
      refine ⟨Subgroup.inclusion hleft ⟨b, hb⟩, ?_, rfl⟩
      change (redJ) (Subgroup.inclusion hleft ⟨b, hb⟩) ∈ Q 𝓀[E]
      rw [hred]
      exact ((redB) ⟨b, hb⟩).property
    · intro u hu
      refine ⟨Subgroup.inclusion hright ⟨u, hu⟩, ?_, rfl⟩
      apply (redJ).ker_le_comap (Q 𝓀[E])
      rw [hker]
      exact hu
  constructor
  · intro hg
    obtain ⟨b, hbq⟩ := fineUnitReduction_surjective φ hφ M hM hb hβ A hA L hL hAM
      hper h0 c hϖ ν D hD ⟨(redJ) g, hg⟩
    let j := Subgroup.inclusion hleft b
    have hj : (redJ) j = (redJ) g := (hred b).trans (congrArg Subtype.val hbq)
    have hdiff : j⁻¹ * g ∈ (J₁).subgroupOf J := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hj, inv_mul_cancel]
    have hbP : b.val ∈ P := Subgroup.mem_sup_left b.property
    exact ((P).mul_mem_cancel_left ((P).inv_mem hbP)).mp
      (Subgroup.mem_sup_right (show b.val⁻¹ * g.val ∈ J₁ from hdiff))
  · intro hg
    obtain ⟨j, hj, hval⟩ := hP hg
    exact (Subtype.ext hval : j = g) ▸ hj

/-- Reduction of the inverse image of the finite parabolic. -/
def fineParabolicReduction : P →* Q 𝓀[E] := by
  let f : P →* GeneralLinear (m + 1) 𝓀[E] := (redJ).comp (inPJ)
  refine f.codRestrict (Q 𝓀[E]) (fun x => ?_)
  change (redJ) ((inPJ) x) ∈ Q 𝓀[E]
  exact (maximalJReduction_mem_parabolic_iff φ hφ M hM hb hβ A hA L hL hAM
    hper h0 c hϖ ν D hD hr hs q ((inPJ) x)).mpr x.property

local notation "redP" => fineParabolicReduction φ hφ M hM hb hβ A hA L hL hAM
  hper h0 c hϖ ν D hD hr hs q

theorem fineParabolicReduction_apply_fineUnits (b : FineUnits) :
    (redP) (Subgroup.inclusion le_sup_left b) = (redB) b := by
  apply Subtype.ext
  exact maximalJReduction_apply_fineUnits φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD hr hs q b

theorem fineParabolicReduction_apply_simpleJOne (u : J₁) :
    (redP) (Subgroup.inclusion le_sup_right u) = 1 := by
  apply Subtype.ext
  exact maximalJReduction_apply_simpleJOne φ hφ M hM hb hβ L hper h0 c hϖ ν hr hs q u

theorem fineParabolicReduction_surjective : Function.Surjective (redP) := by
  intro p
  obtain ⟨b, hbq⟩ := fineUnitReduction_surjective φ hφ M hM hb hβ A hA L hL hAM
    hper h0 c hϖ ν D hD p
  refine ⟨Subgroup.inclusion le_sup_left b, ?_⟩
  rw [fineParabolicReduction_apply_fineUnits, hbq]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem fineParabolic_le_fineProduct (hMA : M.chain.unitFiltration 1 ≤ U1) :
    P ≤ (FineUnits ⊔ U1 : Subgroup (Module.End F V)ˣ) :=
  sup_le_sup_left ((simpleJGroup_le_unitFiltration M.chain M.n M.b q.tail 1).trans hMA) _

/-- On the parabolic pullback, the extended Levi reduction agrees with the Levi projection
of maximal reduction. -/
theorem fineLeviReduction_comp_fineParabolic (hMA : M.chain.unitFiltration 1 ≤ U1) :
    (fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD).comp
        (Subgroup.inclusion (fineParabolic_le_fineProduct M A q hMA)) =
      (D.leviProjection 𝓀[E]).comp (redP) := by
  apply MonoidHom.ext
  intro g
  have hN : FineUnits ≤ Subgroup.normalizer (J₁ : Set (Module.End F V)ˣ) :=
    (fineRelativeUnits_le_maximal M A hAM).trans
      (relativeUnits_le_normalizer_simpleJOne M hr hs q)
  have hg : g.val ∈ (P : Set (Module.End F V)ˣ) := g.property
  rw [Subgroup.coe_mul_of_left_le_normalizer_right FineUnits J₁ hN] at hg
  obtain ⟨b, hbu, u, hu, hprod⟩ := hg
  let b' : FineUnits := ⟨b, hbu⟩
  let u' : J₁ := ⟨u, hu⟩
  have hg' : g = Subgroup.inclusion le_sup_left b' * Subgroup.inclusion le_sup_right u' :=
    Subtype.ext hprod.symm
  rw [hg']
  simp only [map_mul, MonoidHom.comp_apply, fineParabolicReduction_apply_fineUnits,
    fineParabolicReduction_apply_simpleJOne, map_one, mul_one]
  have h₁ : J₁ ≤ U1 := (simpleJGroup_le_unitFiltration _ _ _ _ 1).trans hMA
  change (fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD)
      (Subgroup.inclusion le_sup_left b') *
    (fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h0 c hϖ ν D hD)
      (Subgroup.inclusion le_sup_right (Subgroup.inclusion h₁ u')) =
    D.leviProjection 𝓀[E] ((redB) b')
  simp only [fineLeviReduction, extendProductHom_apply_left, extendProductHom_apply_right, mul_one,
    MonoidHom.comp_apply]

end Langlands.BushnellKutzko.SplitTypeJacquet

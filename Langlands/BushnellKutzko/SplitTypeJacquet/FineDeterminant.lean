import Langlands.BushnellKutzko.SplitTypeJacquet.FineParabolicQuotient
import Langlands.Group.GL.BlockDeterminant

/-! # Determinants in the fine and maximal reductions -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear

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
  (L : LatticeChain 𝒪[E] E V)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h₀ : (centralizerChain φ hφ M.chain hM).lattice 0 = L.lattice 0)
  {d : Fin L.period → ℕ}
  (c : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[E] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
  {m : ℕ} (ν : Fin (m + 1) ≃ Σ i : Fin L.period, Fin (d i))
  (hr : M.r = 0) (hS : M.IsSimple) (q : M.DefiningSequenceChoice)

local notation "J" => simpleJ M.chain M.n M.b q.tail
local notation "redJ" => maximalJReduction φ hφ M hM hb hβ L hper h₀ c hϖ ν hr hS q

/-- On relative units, the finite determinant of maximal `J` is the residue of the
integral determinant over the parameter field. -/
theorem maximalJReduction_det (x : (Module.End E V)ˣ)
    (hx : relativeEndUnits E x ∈ relativeUnitFiltration M.chain M.b 0) :
    ∃ a : (subfieldIntegers F E)ˣ,
      ((a : subfieldIntegers F E) : E) = LinearMap.det (x : Module.End E V) ∧
      determinant ((redJ) ⟨relativeEndUnits E x,
        relativeUnitFiltration_le_simpleJ M.chain M.n M.b q.tail hx⟩) =
        Units.map (residueEquivE φ).toMonoidHom
          (Units.map (IsLocalRing.residue (subfieldIntegers F E)) a) := by
  let C := centralizerChain φ hφ M.chain hM
  let e := centralizerUnitEquiv φ hφ M.chain hM hb hβ 0
  let g : C.unitFiltration 0 := ⟨x,
    (relativeEndUnits_mem_relativeUnitFiltration φ hφ M.chain hM hb hβ x 0).mp hx⟩
  have hx' : (e g) = ⟨relativeEndUnits E x, hx⟩ :=
    Subtype.ext (coe_centralizerUnitEquiv φ hφ M.chain hM hb hβ 0 g)
  have hred : (redJ) ⟨relativeEndUnits E x,
        relativeUnitFiltration_le_simpleJ M.chain M.n M.b q.tail hx⟩ =
      maximalReduction L C hper h₀ c hϖ ν g := by
    change (redJ) (Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _)
      ⟨relativeEndUnits E x, hx⟩) = _
    rw [← hx', maximalJReduction_apply_relativeUnits]
    exact congrArg (maximalReduction L C hper h₀ c hϖ ν) (e.symm_apply_apply g)
  obtain ⟨z, hz, hdet⟩ := maximalReduction_det L C hper h₀ c hϖ ν g
  let a : (subfieldIntegers F E)ˣ := Units.map φ.symm.toMonoidHom z
  refine ⟨a, ?_, ?_⟩
  · have ha := hφ (a : subfieldIntegers F E)
    change ((φ (φ.symm (z : 𝒪[E])) : 𝒪[E]) : E) = ((a : subfieldIntegers F E) : E) at ha
    rw [φ.apply_symm_apply] at ha
    exact ha.symm.trans hz
  · rw [hred, hdet]
    apply Units.ext
    change IsLocalRing.residue 𝒪[E] (z : 𝒪[E]) =
      residueEquivE φ (IsLocalRing.residue _ (φ.symm (z : 𝒪[E])))
    rw [residueEquivE_residue, φ.apply_symm_apply]

variable (A : LatticeChain 𝒪[F] F V) (hA : ∀ t : Eˣ, subfieldUnits F E V t ∈ A.stabilizer)
  (hL : centralizerChain φ hφ A hA = L) (hAM : A.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (B : BlockShape (m + 1))
  (hB : ∀ i j, ((ν i).1 : ℕ) < ((ν j).1 : ℕ) ↔ blkOf B j < blkOf B i)

local notation "U" => relativeUnitFiltration A M.b 0
local notation "Γ" => (U ⊔ A.unitFiltration 1 : Subgroup (Module.End F V)ˣ)
local notation "P" => (U ⊔ simpleJGroup M.chain M.n M.b q.tail 1 : Subgroup (Module.End F V)ˣ)
local notation "redL" => fineLeviReduction φ hφ M hM hb hβ A hA L hL hAM hper h₀ c hϖ ν B hB

/-- The determinant of fine Levi reduction on the fine congruence product. -/
def fineDeterminant : Γ →* 𝓀[E]ˣ :=
  determinant.comp ((B.leviEmbedding 𝓀[E]).comp (redL))

local notation "detΓ" => fineDeterminant φ hφ M hM hb hβ L hper h₀ c hϖ ν A hA hL hAM B hB

theorem fineDeterminant_apply_congruence (x : A.unitFiltration 1) :
    (detΓ) (Subgroup.inclusion le_sup_right x) = 1 := by
  simp only [fineDeterminant, MonoidHom.comp_apply, fineLeviReduction_apply_congruence, map_one]

/-- A finite parabolic element and the image of its Levi projection have the same determinant.
Consequently the fine determinant agrees with maximal reduction on the parabolic pullback. -/
theorem fineDeterminant_comp_fineParabolic (hMA : M.chain.unitFiltration 1 ≤ A.unitFiltration 1) :
    (detΓ).comp (Subgroup.inclusion (fineParabolic_le_fineProduct M A q hMA) : P →* Γ) =
      determinant.comp ((redJ).comp (Subgroup.inclusion (fineParabolic_le_maximalJ M A hAM q))) := by
  let s := fineParabolicReduction φ hφ M hM hb hβ A hA L hL hAM hper h₀ c hϖ ν B hB hr hS q
  have heq := fineLeviReduction_comp_fineParabolic φ hφ M hM hb hβ A hA L hL hAM hper h₀
    c hϖ ν B hB hr hS q hMA
  apply MonoidHom.ext
  intro p
  have hp := congrArg (fun f : P →* B.Levi 𝓀[E] => f p) heq
  change (redL) (Subgroup.inclusion (fineParabolic_le_fineProduct M A q hMA) p) =
    B.leviProjection 𝓀[E] (s p) at hp
  change determinant (B.leviEmbedding 𝓀[E]
      ((redL) (Subgroup.inclusion (fineParabolic_le_fineProduct M A q hMA) p))) =
    determinant (s p).val
  rw [hp, ← B.leviInParabolic_val, determinant_blockParabolic B,
    B.leviProjection_section, determinant_blockParabolic B]

end Langlands.BushnellKutzko.SplitTypeJacquet

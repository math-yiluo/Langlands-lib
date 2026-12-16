import Langlands.Covering.KazhdanPatterson.KPLeviDiagonalModulus
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer

/-! # Single-coordinate power lifts in the Levi presentation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection sectionMap)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

section Coordinate
variable {F : Type} [Field F] {r n : ℕ} {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F))
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
local notation "C" => twistedBlockCocycle B κ H c

/-- A cochain comparing the block cocycle and ambient cocycle restricts to a
character on every single diagonal coordinate. -/
def kpLeviCoordinateRatio (i : Fin B.length) (j : Fin (B.size i)) : Fˣ →* rootsOfUnity n F where
  toFun a := m.cochain (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a)))
  map_one' := by simp
  map_mul' a b := by
    let t : Fˣ →* (Fin (B.size i) → Fˣ) := MonoidHom.mulSingle (fun _ => Fˣ) j
    have he := m.compatible (leviBlockInclusion B i (diagonalUnits (t a)))
      (leviBlockInclusion B i (diagonalUnits (t b)))
    simp only [MonoidHom.id_apply, blockLeviCocycle_single,← map_mul] at he
    change (C i) (diagonalUnits (Pi.mulSingle j a),diagonalUnits (Pi.mulSingle j b)) *
      m.cochain (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j (a * b)))) =
      m.cochain (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a))) *
      m.cochain (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j b))) *
      σ (B.leviEmbedding F (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a))),
        B.leviEmbedding F (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j b)))) at he
    rw [hκ,kpAmbientBlockSingle,kpAmbientBlockSingle,hσ,torusPairing_mulSingle_mulSingle,
      torusPairing_mulSingle_mulSingle,mul_comm (H a b ^ c)] at he
    exact mul_right_cancel he

variable {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {hB : 0 < B.length}
local notation "P" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "πb" => blockCoverProjection B κ H c

include hσ hκ in
theorem exists_kpCoordinatePower (i : Fin B.length) (j : Fin (B.size i)) (a : Fˣ) :
    ∃ x : P, (φ x).val = sectionMap σ (diagonalUnits (Pi.mulSingle (B.index i j) (a ^ n))) ∧
      x.val = Pi.mulSingle i (sectionMap (C i) (diagonalUnits (Pi.mulSingle j (a ^ n)))) := by
  let g : GeneralLinear (B.size i) F := diagonalUnits (Pi.mulSingle j (a ^ n))
  let y : ∀ l, (C l).Extension := Pi.mulSingle i (sectionMap (C i) g)
  have hy : πb y = leviBlockInclusion B i g := by
    funext l
    change projection (C l) (y l) = (Pi.mulSingle i g : B.Levi F) l
    by_cases h : l = i
    · subst l; simp [y]
    · simp [y,Pi.mulSingle_eq_of_ne h]
  have hp : y ∈ P := by
    change πb y ∈ (blockPowerQuotientMap B n).ker
    rw [hy,mem_blockPowerQuotientMap_ker_iff]
    intro l
    change (Pi.mulSingle i g : B.Levi F) l ∈ _
    by_cases h : l = i
    · subst l
      rw [Pi.mulSingle_eq_same,mem_determinantPowerSubgroup]
      refine ⟨a,?_⟩
      rw [show g = diagonalUnits (Pi.mulSingle j (a ^ n)) from rfl,
        determinant_diagonalUnits,diagonalDeterminant_apply,Fintype.prod_pi_mulSingle']
    · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
  refine ⟨⟨y,hp⟩,?_,rfl⟩
  have hz : ∀ l, (y l).left = 1 := by
    intro l
    by_cases h : l = i
    · subst l; simp [y]
    · rw [show y l = 1 from Pi.mulSingle_eq_of_ne h _]; rfl
  have hc : m.cochain (leviBlockInclusion B i g) = 1 :=
    (map_pow (kpLeviCoordinateRatio m hσ hκ i j) a n).trans (hA _)
  apply NormalizedTwoCocycle.Extension.ext
  · change (∏ l, (y l).left) * m.cochain (πb y) = 1
    simp only [hz,Finset.prod_const_one,one_mul,hy,hc]
  · change B.leviEmbedding F (πb y) = _
    rw [hy]
    exact kpAmbientBlockSingle B i j (a ^ n)

end Coordinate

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ} {hn : (n : F) ≠ 0} {ϖ : Fˣ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
local notation "B" => kpLeviShape l hs
variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (l i + 1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpLeviShape l hs) κ H c) σ (MonoidHom.id _)
    (((kpLeviShape l hs)).leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle (kpLeviShape l hs) κ H c i))}
  {hB : 0 < k}
local notation "C" => twistedBlockCocycle B κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "πb" => blockCoverProjection B κ H c
variable (hκ : ∀ (i : Fin k) (t v : Fin (l i + 1) → Fˣ),
    twistedBlockCocycle (kpLeviShape l hs) κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  {M : CoverSphericalModel (valuation F) r σ.Extension (Subgroup.center σ.Extension)}
  {N : ∀ i, CoverSphericalModel (valuation F) (l i) (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension (Subgroup.center (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension)}
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ hskew
variable (hσ : ∀ t v : Fin (r+1) → Fˣ, σ (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
local notation "Θ" => kpParabolicTriple σ D hn B

include hσ in
/-- A single block lattice generator has a simultaneous lift with the ratio of
ambient to block lattice moduli as its weight. -/
theorem kpInducingDiagram_power (hM : M.IsKPSplitModel D hn ε ϖ)
    (hN : ∀ i, (N i).IsKPSplitModel (d i) hn ε ϖ) (i : Fin k) (j : Fin (l i + 1)) :
    letI : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∃ p, (Δ).presentation.j p = M.t (kpLatticeBasis ((B).index i j)) ∧
      (Δ).presentation.w p = M.latticeModulus (kpLatticeBasis ((B).index i j)) /
        (N i).latticeModulus (kpLatticeBasis j) ∧
      (Δ).presentation.b i p = (N i).t (kpLatticeBasis j) ∧
      ∀ l, l ≠ i → (Δ).presentation.b l p = 1 := by
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨x,hx,hy⟩ := exists_kpCoordinatePower m hσ hκ (hA := hA) (hB := hB) i j ϖ
  obtain ⟨p,hp,hw,hb⟩ := (Δ).power x
  change (Δ).presentation.j p = (φ x).val at hp
  change ∀ a, (Δ).presentation.b a p = x.val a at hb
  refine ⟨p,?_,?_,?_,fun a ha => by rw [hb,hy,Pi.mulSingle_eq_of_ne ha]⟩
  · rw [hp,hx,hM.power]
    exact congrArg (fun t => sectionMap σ (diagonalUnits t)) (kpBasisDiagonal ϖ n ((B).index i j)).symm
  · let y := leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j (ϖ ^ n)))
    have he : projection σ (φ x).val = (B).leviEmbedding F y := by
      rw [hx]
      exact (kpAmbientBlockSingle B i j (ϖ ^ n)).symm
    refine (hw.trans (kpLeviHalfModulus_eq B (D := D) (hn := hn) y _ he)).trans ?_
    apply Units.ext
    rw [Units.val_div_eq_div_val,eq_div_iff (Units.ne_zero _),mul_comm,
      (N i).latticeModulus_basis,M.latticeModulus_basis,
      (hN i).uniformizer,(hN i).degree,hM.uniformizer,hM.degree]
    exact (kpDiagonalHalfModulus_single B i j (ϖ ^ n)).symm
  · rw [hb,hy,Pi.mulSingle_eq_same,(hN i).power]
    exact congrArg (fun t => sectionMap (C i) (diagonalUnits t)) (kpBasisDiagonal ϖ n j).symm

end Langlands.KazhdanPatterson

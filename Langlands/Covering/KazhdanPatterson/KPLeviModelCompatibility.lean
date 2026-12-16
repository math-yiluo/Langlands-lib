import Langlands.Covering.KazhdanPatterson.KPLeviCoordinatePower
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviScalarNorms
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCentralCharacter

/-! # Central lifts and compatibility of the inducing diagram -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel
open NormalizedTwoCocycle.Extension (projection)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

namespace KPLeviPresentation
variable {F G Z P : Type} [Field F] [ValuativeRel F]
  [Group G] [Group Z] [Group P] {r k : ℕ} {m : Fin k → ℕ} {B C : Fin k → Type}
  [∀ i, Group (B i)] [∀ i, Group (C i)]
  (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)
  (N : ∀ i, CoverSphericalModel (ValuativeRel.valuation F) (m i) (B i) (C i))
  (D : KPLeviPresentation G B P)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (τ : Representation ℂ G V) (ρ : ∀ i, Representation ℂ (B i) (W i))

/-- The ambient central image admits simultaneous lifts with every block
component in the corresponding central image. -/
def LiftsCenter : Prop := ∀ a, ∃ (p : P) (z : ∀ i, C i),
  D.j p = M.ζ a ∧ ∀ i, D.b i p = (N i).ζ (z i)

variable {M N D τ ρ}

/-- The weight and the block characters recover the ambient character by
applying the tensor map to a nonzero image vector. -/
theorem LiftsCenter.character (h : D.LiftsCenter M N) {x : V} (ht : D.HasTensorMap τ ρ x)
    (hz : ∀ a v, τ (M.ζ a) v = (M.χ a : ℂ) • v)
    (hb : ∀ i a v, ρ i ((N i).ζ a) v = ((N i).χ a : ℂ) • v) (a : Z) :
    ∃ (p : P) (z : ∀ i, C i), D.j p = M.ζ a ∧
      D.w p * ∏ i, (N i).χ (z i) = M.χ a ∧ ∀ i, D.b i p = (N i).ζ (z i) := by
  obtain ⟨p,z,hp,he⟩ := h a
  obtain ⟨T,hx,hT⟩ := ht
  refine ⟨p,z,hp,?_,he⟩
  have hsc (i : Fin k) (v : W i) : ρ i (D.b i p) v = ((N i).χ (z i) : ℂ) • v := by
    rw [he,hb]
  have ht' := hT p x
  rw [hp,hz,map_smul,FiniteTensor.external_apply_of_smul ρ _ _ hsc,smul_smul] at ht'
  apply Units.ext
  rw [Units.val_mul,Units.coe_prod]
  exact smul_left_injective ℂ hx ht'.symm

end KPLeviPresentation

section Scalar
variable {F : Type} [Field F] {r n : ℕ} {c : ℤ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}

theorem KPMezoAssumptionOne.center_power (h1 : KPMezoAssumptionOne n r c) (hr : 1 < r)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (z : Subgroup.center σ.Extension) : ∃ b : Fˣ, projection σ z.val = scalar (b ^ n) := by
  obtain ⟨a,ha,b,hb⟩ := (cover_mem_center_iff_scalar_power σ H c hσ (by omega) hskew n hn hA
    hrad z.val).mp z.property
  let e := (r : ℤ) - 1 + 2 * r * c
  have hcop : Int.gcd (n : ℤ) e = 1 := by
    rw [show e = r * (1 + 2 * c) - 1 by unfold e; ring]
    exact (h1 r hr le_rfl).2
  have hbez := Int.gcd_eq_gcd_ab (n : ℤ) e
  rw [hcop,Nat.cast_one] at hbez
  let U := (powMonoidHom (α := Fˣ) n).range
  have he : a ^ e ∈ U := ⟨b,hb⟩
  have hn' : a ^ n ∈ U := ⟨a,rfl⟩
  have hu : a ∈ U := by
    have h := U.mul_mem (U.zpow_mem hn' (Int.gcdA (n : ℤ) e)) (U.zpow_mem he (Int.gcdB (n : ℤ) e))
    rw [← zpow_natCast,← zpow_mul,← zpow_mul,← zpow_add,← hbez,zpow_one] at h
    exact h
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,ha.trans (congrArg scalar hu.symm)⟩

variable {B : BlockShape r}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
local notation "C" => twistedBlockCocycle B κ H c
local notation "P" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB

theorem exists_kpCentralPower (z : σ.Extension) {b : Fˣ} (hz : projection σ z = scalar (b ^ n)) :
    ∃ x : P, (φ x).val = z ∧ ∀ i, x.val i ∈ Subgroup.center (C i).Extension := by
  let y : B.Levi F := fun _ => scalar (b ^ n)
  have hy : B.leviEmbedding F y = projection σ z := (B.leviEmbedding_diagonalScalar F _).trans hz.symm
  let a : leviPreimage B σ := ⟨z,y,hy⟩
  have ha : coveredLeviBlockProjection B σ a = y := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]; exact hy.symm
  have hm : a ∈ (φ).range := by
    rw [powerBlockHom_range]
    change coveredLeviBlockProjection B σ a ∈ (blockPowerQuotientMap B n).ker
    rw [ha,mem_blockPowerQuotientMap_ker_iff]
    intro i
    rw [mem_determinantPowerSubgroup]
    refine ⟨determinant (scalar (n := B.size i) b),?_⟩
    change _ = determinant (scalar (b ^ n))
    rw [map_pow,map_pow]
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,congrArg Subtype.val hx,fun i => ?_⟩
  rw [← hx,powerBlockHom_projection] at ha
  have hi : projection (C i) (x.val i) = scalar (b ^ n) := congrFun ha i
  rw [map_pow] at hi
  exact mem_center_of_projection_eq_scalar_power (C i) n hA hi

end Scalar

open Conductor ClosedSemidirect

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
variable (hκ : ∀ (i : Fin k) (t v : Fin (l i + 1) → Fˣ),
    twistedBlockCocycle (kpLeviShape l hs) κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  {M : CoverSphericalModel (valuation F) r σ.Extension (Subgroup.center σ.Extension)}
  {N : ∀ i, CoverSphericalModel (valuation F) (l i) (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension (Subgroup.center (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension)}
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ hskew
variable (hσ : ∀ t v : Fin (r+1) → Fˣ, σ (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {τ : Representation ℂ σ.Extension V} {ρ : ∀ i, Representation ℂ (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension (W i)}
  {x : V}

include hσ
/-- A tensor map compatible with scalar actions gives all six compatibility
properties of the inducing diagram for split models. -/
theorem kpInducingDiagram_compatible (hM : M.IsKPSplitModel D hn ε ϖ)
    (hN : ∀ i, (N i).IsKPSplitModel (d i) hn ε ϖ) (hr : 1 < r+1)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (hz : ∀ a v, τ (M.ζ a) v = (M.χ a : ℂ) • v)
    (hb : ∀ i a v, ρ i ((N i).ζ a) v = ((N i).χ a : ℂ) • v) :
    letI : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    (Δ).presentation.HasTensorMap τ ρ x → (Δ).presentation.Compatible M N (B).indexEquiv := by
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro ht
  have hl : (Δ).presentation.LiftsCenter M N := by
    intro z
    obtain ⟨b,hz'⟩ := h1.center_power hr hn hA hσ hskew hrad z
    obtain ⟨a,ha,hi⟩ := exists_kpCentralPower m hA hB _ hz'
    obtain ⟨p,hp,_,hp'⟩ := (Δ).power a
    refine ⟨p,fun i => ⟨a.val i,hi i⟩,?_,?_⟩
    · rw [hM.center]
      exact hp.trans ha
    · intro i
      rw [(hN i).center]
      exact hp' i
  obtain ⟨hlevel,hblock,hdiag⟩ := (powerBlockHom_isKPBlockLevelMap B m hA hB hD hn1 hd).compatibleAtLevel
    hκ hskew h1 hD hd hM hN
  refine ⟨hlevel,hblock,hl.character ht hz hb,?_,hdiag,
    kpInducingDiagram_power (m := m) (hA := hA) (hB := hB) hκ hskew hσ hM hN⟩
  intro u
  simp only [hM.upper, (hN _).upper]
  exact kpInducingDiagram_upper (hn := hn) (D := D) (d := d) (m := m) (hA := hA) (hB := hB) hκ hskew u

end Langlands.KazhdanPatterson

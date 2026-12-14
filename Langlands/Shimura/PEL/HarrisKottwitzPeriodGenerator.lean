import Langlands.Shimura.PEL.HarrisKottwitzPeriodRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzPeriodAction
import Langlands.Shimura.PEL.HarrisKottwitzOrderGenerator
import Mathlib.Topology.Algebra.Ring.Compact

/-! # A generator of the descended dual from the reduced Dieudonné action -/
noncomputable section
open scoped TensorProduct Matrix
open IsLocalRing
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {O J : Type} [CommRing O] [IsDomain O] [Field J] [Algebra O J] [IsFractionRing O J]
    [Algebra J (FractionRing (WittVector p k))]
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
      algebraMap J (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "W" => WittVector p k
local notation "Q" => FractionRing (WittVector p k)

/-- The reduction map on the period integers induced by the Witt embedding. -/
def periodReduction : O →+* k := WittVector.constantCoeff.comp (integralEmbedding hint)

local instance reduction_local : IsLocalHom (periodReduction hint) where
  map_nonunit x hx := by
    have hu := WittVector.isUnit_of_coeff_zero_ne_zero (integralEmbedding hint x) hx.ne_zero
    obtain ⟨u,hu⟩ := hu
    have hi : algebraMap J Q (algebraMap O J x) = algebraMap W Q u.val := by
      rw [hu, integralEmbedding_spec]
    have hx' : algebraMap O J x ≠ 0 := by
      intro he
      rw [he,map_zero] at hi
      exact (u.isUnit.map (algebraMap W Q)).ne_zero hi.symm
    obtain ⟨y,hy⟩ := (hint (algebraMap O J x)⁻¹).mpr (by
      refine ⟨(u⁻¹).val, ?_⟩
      rw [map_inv₀, hi]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one])
    exact isUnit_iff_exists_inv.mpr ⟨y, IsFractionRing.injective O J (by
      rw [map_mul,hy,mul_inv_cancel₀ hx',map_one])⟩

omit [PerfectRing k p] [IsDomain O] in
private theorem reduction_algebraic [IsLocalRing O]
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k) :
    letI := (ResidueField.lift (periodReduction hint)).toAlgebra
    Algebra.IsAlgebraic (ResidueField O) k := by
  let := (ResidueField.lift (periodReduction hint)).toAlgebra
  let : CharP (ResidueField O) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff k p n, ← map_natCast (algebraMap (ResidueField O) k),
      map_eq_zero_iff _ (algebraMap (ResidueField O) k).injective]⟩
  let := ZMod.algebra k p
  let := ZMod.algebra (ResidueField O) p
  let : IsScalarTower (ZMod p) (ResidueField O) k := IsScalarTower.of_algebraMap_eq'
    (Subsingleton.elim _ _)
  let : Algebra.IsAlgebraic (ZMod p) k := hk
  exact Algebra.IsAlgebraic.tower_top (K := ZMod p) _
end
open NumberField
open scoped NumberField
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple KottwitzLocal KottwitzUnramified
set_option quotPrecheck false
set_option maxRecDepth 3500

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
local instance finite_period_residue : Finite (ResidueField O) := by
  let := U.localData.topology
  let := U.localData.valuativeRel
  let := U.localData.localField
  let := periodCompact U
  infer_instance

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
    [Algebra U.field.Carrier (FractionRing (WittVector p k))]
    [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
    [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
    (π : M.RationalSpace →ₗ[FractionRing (WittVector p k)] M.RationalSpace)
    (hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[r]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a)
variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (WittVector p k) M.X)
    (hb : ∀ i, M.rationalFrobenius^[r] (b.baseChange (FractionRing (WittVector p k)) i) =
      π (b.baseChange (FractionRing (WittVector p k)) i))
    (hfix : ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : U.field.Carrier, algebraMap U.field.Carrier (FractionRing (WittVector p k)) a = z)
    (hint : ∀ a : U.field.Carrier, a ∈ Set.range (algebraMap (virtualIntegers U) U.field.Carrier) ↔
      algebraMap U.field.Carrier (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "W" => WittVector p k
local notation "Q" => FractionRing (WittVector p k)
local notation "F" => crystalF M
local notation "N" => fixedDual F π r hJ
local notation "Λ" => fixedLattice F π r hJ (b.baseChange Q) hb hfix O
local notation "B" => fixedBasis F π r hJ (b.baseChange Q) hb hfix

/-- The transpose of the integral pullback matrix reduced to the geometric field. -/
def reducedPull (a : Module.End W M.X) : Matrix I I k := fun i j =>
  WittVector.constantCoeff (b.repr (a (b i)) j)

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
/-- Lift a cyclic vector for the reduced transpose action of the PEL order
into a generator of the descended period lattice. -/
def periodGenerator (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (P : PeriodPull A F π) (a : Dat.order → Module.End W M.X)
    (ha : ∀ (z : Dat.order) (v : M.X), P.pull z.val (1 ⊗ₜ[W] v) = 1 ⊗ₜ[W] a z v)
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (v : I → k) (hv : Submodule.span k (Set.range fun z => reducedPull M b (a z) *ᵥ v) = ⊤) :
    {w : N // ∀ y, y ∈ Λ ↔ ∃ z ∈ periodOrder U Dat, P.representation hJ z w = y} := by
  let u := fun z : Dat.order => (1 : J) ⊗ₜ[ℚ] z.val
  have hu : (periodOrder U Dat).toSubmodule = Submodule.span O (Set.range u) := by
    rw [periodOrder_span]
    congr 1
    exact Set.image_eq_range _ _
  let ρ := P.representation hJ
  have he (z : Dat.order) (x : N) (t : M.X) :
      (ρ (u z) x).val (1 ⊗ₜ[W] t) = x.val (1 ⊗ₜ[W] a z t) := by
    unfold ρ u
    rw [P.representation_one_tmul, LinearMap.comp_apply, ha]
  let m := fun z => actionMatrix M π r hJ b hb hfix hint (a z) (ρ (u z)) (he z)
  letI := reduction_local hint
  letI : IsScalarTower O J ↥N := inferInstance
  letI : IsScalarTower O J V := inferInstance
  letI : Module.IsTorsionFree O J :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O J)
  letI : Finite (ResidueField O) := finite_period_residue U
  have halg := reduction_algebraic hint hk
  have hm (z : Dat.order) : (m z).map (periodReduction hint) = reducedPull M b (a z) := by
    ext i j
    exact congrArg WittVector.constantCoeff
      (actionMatrix_witt M π r hJ b hb hfix hint (a z) (ρ (u z)) (he z) i j)
  have hv' : Submodule.span k (Set.range fun z => (m z).map (periodReduction hint) *ᵥ v) = ⊤ := by
    rw [show (fun z => (m z).map (periodReduction hint) *ᵥ v) =
        (fun z => reducedPull M b (a z) *ᵥ v) from funext fun z =>
          congrArg (fun X : Matrix I I k => X *ᵥ v) (hm z)]
    exact hv
  have hD (z : Dat.order) (i j : I) : algebraMap O J (m z i j) = (B).repr (ρ (u z) ((B) j)) i := by
    unfold m
    rw [actionMatrix_val]
  have hstab (z : Dat.order) : ∀ x ∈ Λ, ρ (u z) x ∈ Λ :=
    action_mem M π r hJ b hb hfix hint (a z) (ρ (u z)) (he z)
  unfold fixedLattice at hstab ⊢
  let g₀ := orderGenerator («O» := ↥O) («J» := U.field.Carrier) (M := ↥N) (A := V)
    (R := ↥Dat.order) (I := I) ρ (periodOrder U Dat) u B hu
  let g₁ := g₀ hstab
  let g₂ := g₁ m hD (k := k)
  let g := g₂
    (periodReduction hint) halg v hv'
  exact g
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

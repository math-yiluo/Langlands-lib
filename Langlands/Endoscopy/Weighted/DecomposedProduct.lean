import Langlands.Endoscopy.Weighted.DecomposedCharacter
import Langlands.Endoscopy.Weighted.LargeAuxiliaryBlocks

/-! # Cancellation with measured factors over varying decomposition groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie Classical PrimeDescent LocalField
open scoped ValuativeRel
universe u t v' z v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

/-- Every Levi occurs as a face, so the underlying integral determines all
entries of a descended block. -/
theorem LeviBlock.block_injective {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {D : LeviSpaces ι V} {T : LeviRootRow D ⊤} :
    Function.Injective (fun B : LeviBlock.{w,u,t} T => B.block) := by
  intro B C he
  have hv : B.value = C.value := by
    funext N
    obtain ⟨Q, hQ, hN⟩ := exists_face T N
    rw [← B.descends N le_top Q hQ hN, ← C.descends N le_top Q hQ hN]
    change B.block = C.block at he
    rw [he]
  cases B
  cases C
  cases he
  cases hv
  rfl

namespace RootInduction.LocalData
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (hc : E.HasChamber)

/-- A positive-degree auxiliary place satisfying the two scalar tests. The
finite quotient, its map to the retained group and the local field may all
vary. The original coefficient is evaluated at the inverse parameter. -/
structure LocalFactor where
  K : Type t
  [fieldK : Field K]
  [valuationK : ValuativeRel K]
  [topologyK : TopologicalSpace K]
  [localK : IsNonarchimedeanLocalField K]
  [charK : CharP K p]
  Δ : Type v'
  [groupΔ : Group Δ]
  [finiteΔ : Finite Δ]
  δ : UnramifiedQuotient K Δ
  f : Δ →* Γ
  d : ℕ
  pos : 0 < d
  X : L.DecomposedPlace hw hg hc δ f
  b : RegularParameter δ (ρ.comp f) S
  Z : ToralPoint D (SeparableClosure K)
  hz : toralOrbit S Z = b.val
  hb : b.Integral
  orders : algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn Mᶜ) = 0 ∨
    ToralPoint.TransverseOrders K Z M
  mass : ∃ m, X.CommonMass b (X.character b) m
  moment : ∀ i ∉ M, ToralPoint.Transverse K Z S i → ∀ x : K,
    algebraMap K (SeparableClosure K) x = Z (D.datum.root i) → FML.ord K x = 1 →
    ∃ r, X.CommonMoment b (X.character b) i r

namespace LocalFactor
attribute [instance] fieldK valuationK topologyK localK charK groupΔ finiteΔ
variable {L hw hg hc} (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)

private theorem exists_auxiliary : ∃ Y : L.Auxiliary.{u,t,t} hw hg hc he,
    W.X.Represents W.b (W.X.character W.b) W.d Y ∧ Nonempty Y.Comparison := by
  obtain ⟨m, hm⟩ := W.mass
  exact W.X.comparison_of_orders W.b (W.X.character W.b) W.d he W.hz W.hb W.orders hm W.moment

/-- Each descended block keeps the local quotient measures and densities.
The degree multiplies its projected heights. -/
def auxiliary := (W.exists_auxiliary he).choose

theorem represents : W.X.Represents W.b (W.X.character W.b) W.d (W.auxiliary he) :=
  (W.exists_auxiliary he).choose_spec.1

theorem comparison : Nonempty (W.auxiliary he).Comparison :=
  (W.exists_auxiliary he).choose_spec.2

theorem auxiliary_unique (Y : L.Auxiliary.{u,t,t} hw hg hc he)
    (hy : W.X.Represents W.b (W.X.character W.b) W.d Y) : Y = W.auxiliary he := by
  have hx := W.represents he
  have h₀ := LeviBlock.block_injective (hy.original.trans hx.original.symm)
  have h₁ : Y.induced = (W.auxiliary he).induced := funext fun j =>
    LeviBlock.block_injective ((hy.induced j).trans (hx.induced j).symm)
  have h₂ : Y.lower = (W.auxiliary he).lower := by
    funext N hn R hr
    exact LeviBlock.block_injective ((hy.lower N hn R hr).trans (hx.lower N hn R hr).symm)
  change Y.remove = (W.auxiliary he).remove at h₀
  calc
    Y = Auxiliary.mk Y.remove Y.induced Y.lower := rfl
    _ = W.auxiliary he := by rw [h₀, h₁, h₂]

/-- The empty product is a single point of mass one. In a nonempty product
use precisely the local factors, in list order. -/
def product : List (L.LocalFactor.{u,t,v'} hw hg hc) → L.Auxiliary.{u,t,t} hw hg hc he
  | [] => Auxiliary.point L hw hg hc he 1
  | W :: Ws => (W.auxiliary he).productList (Ws.map (fun X => X.auxiliary he))

variable (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))

theorem comparison_product : Nonempty (product he Ws).Comparison := by
  cases Ws with
  | nil => exact ⟨Auxiliary.comparisonPoint L hw hg hc he 1 one_ne_zero⟩
  | cons W Ws =>
    apply Auxiliary.comparison_productList
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact W.comparison he
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp hy
    exact X.comparison he

variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
  (b : RegularParameter π ρ S) {Place : Type z} (P : PlacePartition Place)

/-- The sole comparison of integrals required in addition to the scalar tests. -/
def Whole : Prop := ∀ N, ((product he Ws).blocks h hi).original b P P.whole N =
  ((product he Ws).blocks h hi).expansion b P P.whole N

theorem compares (whole : Whole he Ws h hi b P) :
    (product he Ws).Compares h hi b P :=
  (comparison_product he Ws).some.compares h hi b P whole

theorem equation (hf : LocalFaceModelStatement.{u,v,a,b,c} π p) (whole : Whole he Ws h hi b P) :
    L.Equation b :=
  (product he Ws).equation h hi b P hf (compares he Ws h hi b P whole)

end LocalFactor

variable (he : InvariantFrame σ e) (b : IntegralRegularParameter π ρ S)

/-- Data on sufficiently large unramified extensions for a single integral
parameter. Each extension has its own list of auxiliary local fields. -/
structure LargeProduct where
  N : ℕ
  m : ℕ
  hm : 0 < m
  compare : ∀ (P : UnramifiedStage F) [CharP P.K p]
      [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
      (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]),
    Module.finrank F P.K ≡ 1 [MOD L.diagramPeriod b.val] →
    Module.finrank F P.K ≡ 1 [MOD m] → N < residueCardinality P.K →
    InfinityCartan D (ResidueField P.K) →
    ∃ R : L.ScalarDiagram b.val P (P.parameter hn b.val),
      ∃ (Place : Type z) (Q : PlacePartition Place) (Ws : List (R.data.LocalFactor.{u,t,v'} hw hg hc)),
        LocalFactor.Whole he Ws R.normalized R.normalized_rows (P.parameter hn b.val) Q

variable {L hw hg hc he b}

def LargeProduct.toLargeAuxiliary (T : L.LargeProduct.{u,t,v',z} hw hg hc he b) :
    L.LargeAuxiliary.{u,t,t,z} hw hg hc he b where
  N := T.N
  m := T.m
  hm := T.hm
  compare P _ _ _ hn hd hm hq hcart := by
    obtain ⟨R, Place, Q, Ws, whole⟩ := T.compare P hn hd hm hq hcart
    exact ⟨R, Place, Q, LocalFactor.product he Ws,
      LocalFactor.compares he Ws R.normalized R.normalized_rows _ Q whole⟩

theorem LargeProduct.equation (T : L.LargeProduct.{u,t,v',z} hw hg hc he b)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    (hf : ∀ (P : UnramifiedStage F) [CharP P.K p] (π' : UnramifiedQuotient P.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p) :
    L.Equation b.val :=
  T.toLargeAuxiliary.equation h hi hf

theorem standard_of_large_product (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hf : ∀ (P : UnramifiedStage F) [CharP P.K p] (π' : UnramifiedQuotient P.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p)
    (ha : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e),
      L.U.Normalized → (∀ i, (L.Ui i).Normalized) → ∀ b : IntegralRegularParameter π ρ S,
      Nonempty (L.LargeProduct.{u,t,v',z} hw hg hc he b)) :
    StandardLocalIdentity L p := by
  intro hw hg hc he h hi b
  obtain ⟨T⟩ := ha hw hg hc he h hi b
  exact T.equation h hi hf

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted

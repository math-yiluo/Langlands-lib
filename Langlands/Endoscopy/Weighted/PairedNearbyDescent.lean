import Langlands.Endoscopy.Weighted.PairedPositiveNearby
import Langlands.Endoscopy.Weighted.PairedEffectiveFamily
import Langlands.Endoscopy.Weighted.PairedPositiveTable
import Langlands.Endoscopy.Weighted.PairedAuxiliaryTable
import Langlands.Endoscopy.Weighted.StableFamilyDirections

/-! # Descent from comparisons of products with perturbed retained factors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard CentralProjection RootInduction PrimeDescent LocalField Filter
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {p : ℕ} [Fact p.Prime] [CharP F p]
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  (hw₁ : ¬ p ∣ Nat.card A.datum.weylGroup) (hw₂ : ¬ p ∣ Nat.card B.datum.weylGroup)
  (hg : ¬ p ∣ Nat.card Γ)
  (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))

namespace Table
variable (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized)
  (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second)

/-- Use the prescribed top rows on both sides and positive measures throughout. -/
def positive : Table M :=
  ⟨L.positiveTable hl hd hw₁ hg b, N.positiveTable hn (hd.paired M) hw₂ hg c⟩

/-- Compare the whole convolution, with the other factors separately removable. -/
def Compared (e : V ≃ₗ[ℝ] RealCocharacters A) (X : Table M) : Prop :=
  ∃ Ys : List (Table M), (∀ Y ∈ Ys, Y.Removable hd) ∧
    (X.product (productList hd e Ys) hd e).Matches hd

include he in
theorem positiveStable_of_compared
    (h : (positive hd hw₁ hw₂ hg L N hl hn b c).Compared hd e) :
    L.positiveStable b = (ρ.coefficient M : ℂ) * N.positiveStable c := by
  let X := positive hd hw₁ hw₂ hg L N hl hn b c
  obtain ⟨Ys, hy, hw⟩ := h
  have hr := removable_productList hd he Ys hy
  have hs := (X.peels (productList hd e Ys) hd he hw hr.1 hr.2).stable
  have h₁ : (fun i : (trivial M.levi₁).Row => X.left i.val) = L.positiveRow b :=
    funext (L.positiveTable_top hl hd he hw₁ hg b)
  have h₂ : (fun i : (trivial M.levi₂).Row => X.right i.val) = N.positiveRow c :=
    funext (N.positiveTable_top hn (hd.paired M) ((invariantFrame_realPush_iff ρ e).mp he) hw₂ hg c)
  rw [h₁, h₂] at hs
  exact hs

end Table

local notation "Ω" => SeparableClosure F

/-- A residue bound may depend on the requested accuracy. The compared product
may use new parameters and auxiliary factors at every unramified stage. -/
def NearbyComparison (e : V ≃ₗ[ℝ] RealCocharacters A)
    (π : UnramifiedQuotient F Γ) (X : ToralPoint A Ω) (Y : ToralPoint B Ω) (n : ℕ) : Prop :=
  ∃ q : ℕ, ∀ (P : UnramifiedStage F) [CharP P.K p] [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)]
    (d : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]), q < residueCardinality P.K →
    ∀ (Z : InfinityCartan A (ResidueField P.K)) (W : InfinityCartan B (ResidueField P.K)),
    PairedPoint ψ Z.point W.point →
    ∀ (U : StableLieFamily M.levi₁ (P.quotient π d) e)
      (T : StableLieFamily M.levi₂ (P.quotient π d) (e.trans (realPush ψ)))
      (hu : ∀ i, (U.Ui i).Normalized) (ht : ∀ i, (T.Ui i).Normalized),
    ∃ (b' : RegularParameter (P.quotient π d) ρ.first M.first)
      (c' : RegularParameter (P.quotient π d) ρ.second M.second)
      (X' : ToralPoint A (SeparableClosure P.K)) (Y' : ToralPoint B (SeparableClosure P.K)),
      toralOrbit M.first X' = b'.val ∧ toralOrbit M.second Y' = c'.val ∧
      P.ToralMatch n X X' ∧ P.ToralMatch n Y Y' ∧
      (Table.positive hd hw₁ hw₂ hg U T hu ht b' c').Compared hd e

variable {L N}
variable {b : IntegralRegularParameter π ρ.first M.first}
  {c : IntegralRegularParameter π ρ.second M.second}
  {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}

private theorem upper_positiveStable {P : UnramifiedStage F} [CharP P.K p]
    [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
    (d : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ])
    (R : L.ScalarRows b.val P (P.parameter d b.val))
    (Q : N.ScalarRows c.val P (P.parameter d c.val))
    (he : InvariantFrame ρ.first e)
    (hx : toralOrbit M.first X = b.val.val) (hy : toralOrbit M.second Y = c.val.val)
    {n : ℕ} (dx : L.PositiveDepth b.val X n) (dy : N.PositiveDepth c.val Y n)
    {b₁ : RegularParameter (P.quotient π d) ρ.first M.first}
    {c₁ : RegularParameter (P.quotient π d) ρ.second M.second}
    {X₁ : ToralPoint A (SeparableClosure P.K)} {Y₁ : ToralPoint B (SeparableClosure P.K)}
    (hx₁ : toralOrbit M.first X₁ = b₁.val) (hy₁ : toralOrbit M.second Y₁ = c₁.val)
    (mx : P.ToralMatch n X X₁) (my : P.ToralMatch n Y Y₁)
    (hw : (Table.positive hd hw₁ hw₂ hg R.upper Q.upper R.normalized Q.normalized b₁ c₁).Compared hd e) :
    R.upper.positiveStable (P.parameter d b.val) =
      (ρ.coefficient M : ℂ) * Q.upper.positiveStable (P.parameter d c.val) := by
  unfold StableLieFamily.positiveStable
  rw [R.positiveRow_eq p hw₁ hx dx hx₁ mx, Q.positiveRow_eq p hw₂ hy dy hy₁ my]
  exact Table.positiveStable_of_compared hd he hw₁ hw₂ hg R.upper Q.upper
    R.normalized Q.normalized b₁ c₁ hw

theorem positiveStable_of_nearby (he : InvariantFrame ρ.first e)
    (hp : ρ.GoodAt p) (hl : L.Unramified) (hn : N.Unramified)
    (hx : toralOrbit M.first X = b.val.val) (hy : toralOrbit M.second Y = c.val.val)
    {n : ℕ} (dx : L.PositiveDepth b.val X n) (dy : N.PositiveDepth c.val Y n)
    (large : NearbyComparison hd hw₁ hw₂ hg e π X Y n) :
    L.positiveStable b.val = (ρ.coefficient M : ℂ) * N.positiveStable c.val := by
  obtain ⟨r, hr⟩ := large
  let m := Nat.card Γ * (L.rowPeriod b.val * N.rowPeriod c.val)
  have hm : 0 < m := Nat.mul_pos Nat.card_pos (Nat.mul_pos (L.rowPeriod_pos _) (N.rowPeriod_pos _))
  have hmul : L.rowPeriod b.val * N.rowPeriod c.val ∣ m := dvd_mul_left _ _
  have dl := (dvd_mul_right _ _).trans hmul
  have dn := (dvd_mul_left _ _).trans hmul
  let P := UnramifiedStage.atIndex F m
  let : ∀ ℓ, Algebra F (SeparableClosure (P ℓ).K) := fun ℓ =>
    Algebra.compHom _ (algebraMap F (P ℓ).K)
  let : ∀ ℓ, IsScalarTower F (P ℓ).K (SeparableClosure (P ℓ).K) := fun _ =>
    IsScalarTower.of_algebraMap_eq' rfl
  have hdeg (ℓ : ℕ) : Module.finrank F (P ℓ).K ≡ 1 [MOD Nat.card Γ] :=
    (UnramifiedStage.congruence F m ℓ).of_dvd (dvd_mul_right _ _)
  let b' := fun ℓ => (P ℓ).parameter (hdeg ℓ) b.val
  let c' := fun ℓ => (P ℓ).parameter (hdeg ℓ) c.val
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have ua : IsUnit (Nat.card A.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  have ub : IsUnit (Nat.card B.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  let R (ℓ : ℕ) : L.ScalarRows b.val (P ℓ) (b' ℓ) :=
    (L.scalarRows_nonempty b.val (P ℓ) hl ua (hdeg ℓ)
      ((UnramifiedStage.congruence F m ℓ).of_dvd dl)).some
  let Q (ℓ : ℕ) : N.ScalarRows c.val (P ℓ) (c' ℓ) :=
    (N.scalarRows_nonempty c.val (P ℓ) hn ub (hdeg ℓ)
      ((UnramifiedStage.congruence F m ℓ).of_dvd dn)).some
  have hdg := UnramifiedStage.eventual_finrank F hm
  have h₁ := PrimeDescent.stable (trivial M.levi₁).tower
    (f := fun ℓ => (R ℓ).upper.positiveRow (b' ℓ)) (x := L.positiveRow b.val)
    (L.positiveRow_descent b.val hm dl hdg R) (full M.levi₁)
  have h₂ := PrimeDescent.stable (trivial M.levi₂).tower
    (f := fun ℓ => (Q ℓ).upper.positiveRow (c' ℓ)) (x := N.positiveRow c.val)
    (N.positiveRow_descent c.val hm dn hdg Q) (full M.levi₂)
  refine h₁.unique (h₂.mul_left (ρ.coefficient M : ℂ)) ?_
  filter_upwards [UnramifiedStage.eventual_residue F hm,
    degree_large hm (residueCardinality_gt_one F) (max r (Nat.card A.I))] with ℓ hq ht hℓ
  have hb : max r (Nat.card A.I) < residueCardinality (P ℓ).K := by rwa [hq hℓ]
  have : CharP (P ℓ).K p := charP_of_injective_algebraMap (algebraMap F (P ℓ).K).injective p
  have : CharP (ResidueField (P ℓ).K) p := by
    have hv : (p : ↥𝒪[(P ℓ).K]) = 0 := by apply Subtype.ext; simp
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (IsLocalRing.residue ↥𝒪[(P ℓ).K]), hv, map_zero])
  obtain ⟨Z, W, hzw⟩ := InfinityCartan.paired ρ (ResidueField (P ℓ).K) p hp (max_lt_iff.mp hb).2
  obtain ⟨b₁, c₁, X₁, Y₁, hx₁, hy₁, mx, my, hw⟩ := hr (P ℓ) (hdeg ℓ) (max_lt_iff.mp hb).1
    Z W hzw (R ℓ).upper (Q ℓ).upper (R ℓ).normalized (Q ℓ).normalized
  exact upper_positiveStable hd hw₁ hw₂ hg (hdeg ℓ) (R ℓ) (Q ℓ) he (b := b) (c := c)
    hx hy dx dy (b₁ := b₁) (c₁ := c₁) hx₁ hy₁ mx my hw

/-- Reduce the original identity, including arbitrary compatible measures and
possibly ineffective monodromy, to nearby whole-product comparisons. -/
theorem pairedLocalIdentity_of_nearby (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) (p : ℕ) [Fact p.Prime] [CharP F p]
    (large : ∀ {Δ : Type v} [Group Δ] [Finite Δ] {τ : CommonAction ψ Δ}
      (J : LeviPair τ) (π' : UnramifiedQuotient F Δ) (hp : τ.GoodAt p)
      (hg' : ¬ p ∣ Nat.card Δ) (hd' : LeviDirections τ.first J.first),
      InvariantFrame τ.first e →
      ∀ (b : IntegralRegularParameter π' τ.first J.first)
        (c : IntegralRegularParameter π' τ.second J.second) (X : ToralPoint A Ω) (Y : ToralPoint B Ω),
      toralOrbit J.first X = b.val.val → toralOrbit J.second Y = c.val.val → PairedPoint ψ X Y →
      ∀ n, LeviJetDepth J.first (algebraicExtensionAddValuation F Ω) X n →
        LeviJetDepth J.second (algebraicExtensionAddValuation F Ω) Y n →
        NearbyComparison hd' (fun h => hp.2.1 (dvd_mul_of_dvd_left h _))
          (fun h => hp.2.2 (dvd_mul_of_dvd_left h _)) hg' e π' X Y n) :
    PairedLocalIdentity M L N p := by
  apply ActionQuotient.pairedLocalIdentity_of_effective L N p
  intro Δ _ _ τ J π' U T hp hg' he' hu ht b c X Y hx hy hxy
  have hd' := U.leviDirections (fun g => (τ.compat g).1)
  obtain ⟨n, dx, dy⟩ := ((U.eventually_positiveDepth hx).and (T.eventually_positiveDepth hy)).exists
  exact positiveStable_of_nearby hd' _ _ hg' he' hp hu ht (b := b) (c := c) hx hy dx dy
    (large J π' hp hg' hd' he' b c X Y hx hy hxy n dx.jet dy.jet)

end Langlands.Endoscopy.Weighted.PairedCut

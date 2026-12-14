import Langlands.AbelianScheme.Tate.AwayWeilDegree
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.AlgebraicGeometry.Picard.AlgClosedFieldDualSchemeRelativeDimensionProof

/-! # Integral duality on the prime-to-p Tate module -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

private theorem finite_dual {n r : ℕ} [NeZero n] {X Y Z : Type u}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod n) Z] [Finite Z] (e : (Fin r → ZMod n) ≃ₗ[ZMod n] X)
    (hy : Nat.card Y = n ^ r) (hz : Nat.card Z ≤ n)
    (B : X →+ Y →+ Z) (h : ∀ y, (∀ x, B x y = 0) → y = 0) :
    Function.Bijective (fun y => (B.flip y : X →+ Z)) := by
  let b := (Pi.basisFun (ZMod n) (Fin r)).map e
  let f := fun l : X →+ Z => fun i => l (b i)
  have hf : Function.Injective f := by
    intro l l' hll
    apply AddMonoidHom.toZModLinearMap_injective n
    exact b.ext fun i => congrFun hll i
  let := Finite.of_injective _ hf
  have hi : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    exact fun y he => h y fun x => DFunLike.congr_fun he x
  apply hi.bijective_of_nat_card_le
  apply (Nat.card_le_card_of_injective _ hf).trans
  rw [Nat.card_fun, Nat.card_fin, hy]
  exact Nat.pow_le_pow_left hz _

open GroupScheme.Tate

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : AbelianScheme (Spec (CommRingCat.of k))}
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))
    {p : ℕ} {g : ℕ} (dim : A.HasRelativeDimension g)
    (hu : ∀ n : ℕ, 0 < n → n.Coprime p → IsUnit (n : Γ(Spec (CommRingCat.of k), ⊤)))

local notation "D" => W.dual P
local notation "T" => Over.mk s
local notation "R" => Γ((T).left, ⊤)
local notation "J" => (fun n : ℕ => Nat.Coprime n p)
local notation "B" => finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
local notation "I" => integralWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
  compatibility T J
local notation "ev" => GroupScheme.Tate.evaluation A.toGrp T J
local notation "tw" => TateTwist.Divisibility.evaluation R J

include dim hu compatibility in
private theorem level_bijective (n : Index J) :
    Function.Bijective (fun y : GroupScheme.Tate.Level (D).toGrp T n.val =>
      (B n.val T).flip y) := by
  let : NeZero n.val := ⟨n.property.1.ne'⟩
  let : IsDomain R := MulEquiv.isDomain Ω (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv
  have hn := hu _ n.property.1 n.property.2
  have hΩ := Tate.natCast_ne_zero_at_point n.val hn s
  obtain ⟨e⟩ := (Tate.geometricTorsionRank _ A g dim n.val n.property.1 hn Ω s).1
  have hd : (D).HasRelativeDimension g :=
    algClosedFieldDualSchemeRelativeDimension k A W.hasDual g dim
  have hc := (Tate.geometricTorsionRank _ (D) g hd n.val n.property.1 hn Ω s).2
  have hcard : Nat.card (TateTwist.Level R n.val) ≤ n.val := card_rootsOfUnity R n.val
  exact finite_dual (Z := TateTwist.Level R n.val) e hc hcard (B n.val T)
    (geometricFiniteWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      compatibility _ A W.hasDual W.geometry W.inverseBundle W.evaluation Ω s n.val hΩ).2

local notation "X" => Tate.AwayAt A s p
local notation "Y" => Tate.AwayAt (D) s p
local notation "Z" => TateTwist.Divisibility.Away R p

omit [IsAlgClosed k] in
private theorem factor_level (f : X →+ Z) (n : Index J) :
    ∃ l : GroupScheme.Tate.Level A.toGrp T n.val →+ TateTwist.Level R n.val,
      ∀ x, l (ev n x) = tw n (f x) := by
  let q := QuotientAddGroup.lift (n.val • AddMonoidHom.id X).range ((tw n).comp f) (by
    rintro _ ⟨x, rfl⟩
    change tw n (f (n.val • x)) = 0
    rw [map_nsmul, map_nsmul]
    exact TateTwist.level_nsmul_eq_zero _ _ _)
  let e := Tate.awayLevelQuotientEquiv A s n
  refine ⟨q.comp e.symm.toAddMonoidHom, fun x => ?_⟩
  change q (e.symm (e (QuotientAddGroup.mk x))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

include dim hu compatibility

private theorem level_ext (n : Index J) (y z : GroupScheme.Tate.Level (D).toGrp T n.val)
    (h : ∀ x : X, B n.val T (ev n x) y = B n.val T (ev n x) z) : y = z := by
  apply (level_bijective P W compatibility s dim hu n).1
  apply AddMonoidHom.ext
  intro a
  obtain ⟨x, rfl⟩ := Tate.away_evaluation_surjective_at A s n a
  exact h x

private theorem integral_functional (f : X →+ Z) : ∃ y : Y, ∀ x : X, I x y = f x := by
  have hy (n : Index J) : ∃ y : GroupScheme.Tate.Level (D).toGrp T n.val,
      ∀ x : X, B n.val T (ev n x) y = tw n (f x) := by
    obtain ⟨l, hl⟩ := factor_level s f n
    obtain ⟨y, he⟩ := (level_bijective P W compatibility s dim hu n).2 l
    exact ⟨y, fun x => (DFunLike.congr_fun he (ev n x)).trans (hl x)⟩
  choose y hy using hy
  have coh (n m : Index J) (h : n.val ∣ m.val) :
      GroupScheme.Tate.transition (D).toGrp T h (y m) = y n := by
    apply level_ext P W compatibility s dim hu n
    intro x
    rw [hy, ← TateTwist.Divisibility.evaluation_transition R J n m h, ← hy,
      finiteWeilLevelBilinearMap_transition P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
        compatibility T n.property.1 m.property.1 h, GroupScheme.Tate.evaluation_transition]
    rfl
  refine ⟨⟨y, coh⟩, fun x => ?_⟩
  exact Subtype.ext (funext fun n => hy n x)

/-- The integral Weil pairing represents every additive functional on the
away Tate module with values in the away Tate twist, uniquely. -/
def integralDuality : Y ≃+ (X →+ Z) := by
  let F : Y →+ (X →+ Z) := {
    toFun := fun y => ((I).flip y).toAddMonoidHom
    map_zero' := AddMonoidHom.ext fun x => map_zero (I x)
    map_add' := fun y z => AddMonoidHom.ext fun x => map_add (I x) y z }
  refine AddEquiv.ofBijective F ⟨?_, ?_⟩
  · intro y z h
    apply Subtype.ext
    funext n
    apply level_ext P W compatibility s dim hu n
    intro x
    exact congrArg (tw n) (DFunLike.congr_fun h x)
  · intro f
    obtain ⟨y, hy⟩ := integral_functional P W compatibility s dim hu f
    exact ⟨y, AddMonoidHom.ext hy⟩

theorem integralDuality_apply (y : Y) (x : X) :
    integralDuality P W compatibility s dim hu y x = I x y := rfl

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

import Langlands.Endoscopy.ECR.WeilAubert
import Langlands.Endoscopy.Packet.CuspidalChain

/-! # The equation at the distinguished element for consecutive chains -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter DualPairs Packet
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {P : Parameter.{u,v,w,i} C} {S : Spectrum.{u,v,w,g,r} C}

namespace Parameter
variable (P : Parameter C) (χ : AddChar P.family.Full ℂ)

/-- Generator values on the occurrence module, with the quotient relations imposed. -/
def generatorValue (j : P.I) : ℂ := χ (P.family.centralRelations.mkQ (e j))

theorem generatorValue_sq (j : P.I) : P.generatorValue χ j ^ 2 = 1 := by
  have he : e j + e j = 0 := funext fun k => CharTwo.add_self_eq_zero (e j k)
  rw [generatorValue, sq, ← AddChar.map_add_eq_mul, ← map_add, he,
    map_zero, AddChar.map_zero_eq_one]

theorem eval_sArthur : χ (P.family.centralRelations.mkQ P.sArthur) =
    ∏ j with Even (C.arthurDim (P.block j)), P.generatorValue χ j := by
  suffices h : ∀ I : Finset P.I, χ (P.family.centralRelations.mkQ (∑ j ∈ I, e j)) =
      ∏ j ∈ I, P.generatorValue χ j from h _
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj, map_add, AddChar.map_add_eq_mul, ih, Finset.prod_insert hj]
    rfl

end Parameter

namespace WeilDecomposition
variable (D : WeilDecomposition R P)

theorem pairCount_blocks : pairCount s.conjugateDual (P.blocks.bind R.classes) =
    (P.bad.bind R.classes).card + pairCount s.conjugateDual (∑ j, (D.weights j).classes) := by
  have hbad : (P.bad.map C.dualConj).bind R.classes = (P.bad.bind R.classes).map s.conjugateDual := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr D.classes_paired
  have hgood : (Finset.univ.val.map P.block).bind R.classes = ∑ j, (D.weights j).classes := by
    rw [Multiset.bind_map]
    simp only [D.classes_good]
    rfl
  have hs : (∑ j, (D.weights j).classes).map s.conjugateDual = ∑ j, (D.weights j).classes := by
    change Multiset.mapAddMonoidHom s.conjugateDual _ = _
    simp only [map_sum, Multiset.mapAddMonoidHom_apply, WeightString.classes_stable]
  simp only [Parameter.blocks, Catalog.expand, Multiset.add_bind, hbad, hgood]
  rw [add_right_comm (P.bad.bind R.classes), pairCount_add s.conjugateDual_involutive hs]

/-- The sign comparison including a paired part outside the chains. -/
theorem sign_of_chains (χ : AddChar P.family.Full ℂ)
    (h : ∀ b ∈ Finset.univ.image (fun j => (D.good j).base),
      IsCuspidalChain (fun j => C.arthurDim (P.block j)) (fun j => (D.good j).base)
        (P.generatorValue χ) b) :
    R.sign P.blocks = (-1 : ℂ) ^ (P.bad.bind R.classes).card * χ (P.family.centralRelations.mkQ P.sArthur) := by
  rw [WeilCatalog.sign, D.pairCount_blocks, pow_add, P.eval_sArthur]
  exact congrArg (_ * ·) (cuspidal_sign D.weights (fun j => (D.good j).base)
    s.conjugateDual_involutive D.fixed (fun j => s.weilWeightString_middle _ (D.fixed j) _)
    _ (P.generatorValue_sq χ) (by convert h using 1; congr!))

theorem star_of_chains (old : S.PacketAt P) (z : old.Occ) (sign : S.Irr P.group → ℂ)
    (h : ∀ b ∈ Finset.univ.image (fun j => (D.good j).base),
      IsCuspidalChain (fun j => C.arthurDim (P.block j)) (fun j => (D.good j).base)
        (P.generatorValue (old.pairing z)) b)
    (hs : sign (old.label z) = (-1 : ℂ) ^ (P.bad.bind R.classes).card) :
    old.pairing z (P.family.centralRelations.mkQ P.sArthur) = R.sign P.blocks * sign (old.label z) := by
  rw [D.sign_of_chains _ h, hs, mul_comm _ (old.pairing z _), mul_assoc, ← sq, ← pow_mul,
    mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]

theorem star_cuspidal (old : S.PacketAt P) (z : old.Occ) (sign : S.Irr P.group → ℂ)
    (hb : P.bad = 0) (hs : sign (old.label z) = 1)
    (h : ∀ b ∈ Finset.univ.image (fun j => (D.good j).base),
      IsCuspidalChain (fun j => C.arthurDim (P.block j)) (fun j => (D.good j).base)
        (P.generatorValue (old.pairing z)) b) :
    old.pairing z (P.family.centralRelations.mkQ P.sArthur) = R.sign P.blocks * sign (old.label z) :=
  D.star_of_chains old z sign h (by simp [hb, hs])

end WeilDecomposition
end Langlands.Endoscopy.ECR

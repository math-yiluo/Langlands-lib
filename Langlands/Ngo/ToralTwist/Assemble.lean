import Langlands.Ngo.ToralTwist.FrameCocycle
import Langlands.Ngo.KostantCharts

/-! # Descent of weighted Kostant charts -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo

open GradeDescent

namespace ToralTwist.KostantCharts

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {δ : ToralDilation k P} {E : A.Dilation δ}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (H : KostantCharts p e E χ)

def component (j : KostantDegree p) : Coordinates f ρ (H.R j) A.base.bundle where
  val s x := H.coord s x j
  nat g s x := funext (H.natural g s x j)
  change s d x := H.change s d x j

variable (L : ∀ j, Piece (H.component j))

lemma eval_frame {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ A.base.bundle) (j : KostantDegree p) :
    evaluate L T x j = Cocycle.sec (L j).Q ((L j).B.lift s) (H.coord s x j) :=
  (L j).agrees x s

lemma bijective (T : Over S) : Function.Bijective (evaluate L T) := by
  apply evaluate_bijective
  intro W s
  let q : (W ⟶ A.base.bundle) ≃ ∀ j, PulledSection (L j).M W :=
    (H.coord s).trans (Equiv.piCongrRight fun j =>
      (Cocycle.sec (L j).Q ((L j).B.lift s)).toEquiv)
  have eq : evaluate L W = q := by
    funext x j
    exact H.eval_frame L s x j
  rw [eq]
  exact q.bijective

lemma eval_homogeneous {T : Over S} (r : Γ(T.left, ⊤)ˣ) (x : T ⟶ A.base.bundle) (j : KostantDegree p) :
    evaluate L T ((Hitchin.Dilation.ofGm E.baseAction).act r x) j =
      (r.val ^ kostantWeight p j) • evaluate L T x j := by
  apply (L j).ext_on
  intro W g s
  rw [← evaluate_nat, Hitchin.Dilation.naturality, Cocycle.map_smul, ← evaluate_nat,
    H.eval_frame L s, H.eval_frame L s, H.homogeneous, Cocycle.sec_smul, map_pow]
  rfl

/-- The vector bundle presentation obtained by descent in every degree. -/
def weighted : Hitchin.WeightedLinearization (Hitchin.Dilation.ofGm E.baseAction)
    (fun j => (L j).M) (kostantWeight p) where
  equiv T := Equiv.ofBijective _ (H.bijective L T)
  natural g x j := evaluate_nat L g x j
  finite := inferInstance
  rank := kostantRank p
  locallyFree j := (L j).rank
  positive := kostantWeight_pos p
  homogeneous r x j := H.eval_homogeneous L r x j

/-- In the lift of any outer frame, the descended basis realizes the original
Kostant coordinates on affine tests. -/
def descend (hχ : IsCharacteristicMap p χ) : Linearization p e E where
  modules j := (L j).M
  linear := H.weighted L
  rank_eq := rfl
  frame t j := Cocycle.frame (L j).Q ((L j).B.lift t)
  characteristic := χ
  isCharacteristic := hχ
  coordinates := by
    intro T t C _ _ b hb g v j
    change evaluate L (Over.mk b) _ j = _
    rw [H.eval_frame L (ρ.F.map g.op t), Cocycle.sec_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [H.affine, ← (L j).B.lift_nat g t]
    exact congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of C)).inv (v j i) • z)
      (Cocycle.map_vector (L j).Q g ((L j).B.lift t) i).symm

end ToralTwist.KostantCharts

/-- Reduction to the split Chevalley restriction and Kostant coordinate theorems. -/
theorem toralTwistLinearization_of_split (hr : ChevalleyRestrictionStatement.{u})
    (hc : KostantCoordinatesStatement.{u}) : ToralTwistLinearizationStatement.{u,v,w,z} := by
  intro k _ G _ p hg X _ I _ Y _ P e S f D _ ρ a ha A δ E
  obtain ⟨r, h, -⟩ := hr k G p hg
  let χ := characteristicMapOf p r
  have hχ : IsCharacteristicMap p χ := ⟨r, h, rfl⟩
  obtain ⟨δ₀⟩ := (toralDilation k _ _ _ p.rootDatum).1
  let H := ToralTwist.kostantCharts p e E hg ha hχ (hc k G p hg χ hχ δ₀).1
  exact ⟨H.descend (fun j => (piece_exists (H.component j)).some) hχ⟩

end Langlands.Ngo

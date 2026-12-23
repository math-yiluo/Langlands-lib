import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenBased

/-! # Pinned smooth transport in even orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks SmoothModel ClassicalTits
open ClassicalTits.Even.Chart (mono mono_val det_mono split_isometry)
open EvenOrthogonal.MatrixModel (mid mid' rev_mid rev_mid' swapMatrix val_mid val_mid')
open scoped _root_.Matrix
attribute [local implicit_reducible] Kind.dim SplitBC.size

variable {m : ℕ} {s : Bool} {K : Type*} [RCLike K]
  {L M : Levi .even (m+1)} {a : Signed (m+1)}

section Smooth
variable [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hr : s = false → ∀ x : K, star x = x)
  {l t : EvenOrthogonal.MatrixModel.Coord m → ℤ}
  (hl : ∀ i, l (evenPerm m s i) = -l i) (ht : ∀ i, t (evenPerm m s i) = -t i)

/-- The image of the connected Levi in the full orthogonal group. -/
def connectedLevi : Subgroup (evenO m s K) :=
  (specialFlag m s K hp l hl).pair.leviSubgroup.map (specialIncl m s K)

include hr in
theorem mem_connectedLevi (g : evenO m s K) : g ∈ connectedLevi hp hl ↔
    IsBlockDiagonal l g.val.val ∧ g.val.val.det = 1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(special_levi m s K hp hr l hl x).mp hx,
      congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)⟩
  · rintro ⟨hb,hd⟩
    let x : evenSO m s K := ⟨g.val,g.property,MonoidHom.mem_ker.mpr (Units.ext hd)⟩
    exact ⟨x,(special_levi m s K hp hr l hl x).mpr hb,rfl⟩

/-- Transport the ambient pairs by conjugating the two connected Levis. -/
def lift {g : evenO m s K} (h : Transports (connectedLevi hp hl) (connectedLevi hp ht) g) :
    WeylLift (orthogonalFlag m s K hp l hl).pair (orthogonalFlag m s K hp t ht).pair := by
  apply WeylLift.ofSplit g
  have h' := WeylLift.map_split_of_open_levi (evenInclusion m s K hp)
    (D := (specialFlag m s K hp l hl).pair) (E := (specialFlag m s K hp t ht).pair) (g := g) h
  rwa [ambient_specialFlag, ambient_specialFlag] at h'

@[simp] theorem lift_rep {g : evenO m s K}
    (h : Transports (connectedLevi hp hl) (connectedLevi hp ht) g) : (lift hp hl ht h).rep = g := rfl

end Smooth

variable {F : Type*} [RCLike F]

/-- The matrix for the outer factor swaps just the two middle axes in split coordinates. -/
theorem component_eq (ha : outside .even a) :
    componentMatrix F .even a = (swapMatrix m : GeneralLinear (Kind.even.dim (m+1)) F).val := by
  apply Matrix.ext (m := EvenOrthogonal.MatrixModel.Coord m) (n := EvenOrthogonal.MatrixModel.Coord m)
  intro i j
  have he : (if j.val + 1 = m + 1 ∨ j.val = m + 1 then j.rev else j) =
      Equiv.swap (mid m) (mid' m) j := by
    by_cases h : j = mid m
    · rw [h, Equiv.swap_apply_left, val_mid, ite_eq_left (Or.inl rfl), rev_mid]
    by_cases h' : j = mid' m
    · rw [h', Equiv.swap_apply_right, val_mid', ite_eq_left (Or.inr rfl), rev_mid']
    rw [Equiv.swap_apply_of_ne_of_ne h h', ite_eq_right]
    exact fun e => e.elim (fun he => h (Fin.ext (Nat.succ.inj he))) (fun he => h' (Fin.ext he))
  simp only [componentMatrix, ha, ↓reduceIte, he, swapMatrix, monomial_apply, Pi.one_apply,
    Units.val_one, eq_comm (a := i)]

theorem det_eq (a : Signed (m+1)) : (mono F a).val.det = if outside .even a then -1 else 1 := by
  rw [det_mono, parSign, ZMod.val_natCast]
  have hd : a.flips.card % 2 = 0 ∨ a.flips.card % 2 = 1 := by omega
  rcases hd with hd | hd <;> simp [outside, hd]

/-- In the outer case the connected part is obtained by removing the reflection on the right.
Its matrix is the product of pinned simple representatives for every reduced expression. -/
theorem right_component (read : evenO m s K →* GeneralLinear (Kind.even.dim (m+1)) F)
    (he : read (epsilon m s K) = swapMatrix m)
    (hd : ∀ x, (read x).val.det = 1 ↔ x.val.val.det = 1)
    {g : evenO m s K} (hg : read g = mono F a) (ha : outside .even a) :
    g.val.val.det = -1 ∧ ∃ y : evenSO m s K, g = specialIncl m s K y * epsilon m s K ∧
      (read (specialIncl m s K y)).val = matrix .even F (connectedPart .even a) ∧
      ∀ W : List (Simple .even (m+1)), Reduced (connectedPart .even a) W →
        (read (specialIncl m s K y)).val = (W.map (Simple.pinned F)).prod := by
  have hg' : g.val.val.det = -1 := by
    rcases det_cases (evenGram m s K) g.property with hh | hh
    · have h := (hd g).mpr hh
      rw [hg, det_eq, ite_eq_left ha] at h
      norm_num at h
    exact hh
  let z := g * epsilon m s K
  have hz : z.val.val.det = 1 := by
    change (g.val.val * (reflection m s K).val).det = 1
    rw [Matrix.det_mul, reflection_det, hg', neg_mul_neg, one_mul]
  let y : evenSO m s K := ⟨z.val,z.property,MonoidHom.mem_ker.mpr (Units.ext hz)⟩
  have ey : g = specialIncl m s K y * epsilon m s K := by
    change g = g * epsilon m s K * epsilon m s K
    rw [mul_assoc, epsilon_square, mul_one]
  have ec : componentMatrix F .even a = (read (epsilon m s K)).val := by
    rw [he]; exact component_eq ha
  have e : (read (specialIncl m s K y)).val * (read (epsilon m s K)).val =
      matrix .even F a := by
    rw [← Units.val_mul, ← map_mul, ← ey, hg, mono_val]
  refine ⟨hg',y,ey,?_,fun W hW => ?_⟩
  · apply (read (epsilon m s K)).isUnit.mul_right_cancel
    rw [e, Pinning.matrix_component a F, ec]
  · apply (read (epsilon m s K)).isUnit.mul_right_cancel
    rw [e, (pinnedMatrix .even (m+1) a (BC.Transporter.valid (by decide) _)).2 F W hW,
      ec]

section Split
variable (K) [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- The pinned group element in the split model. -/
def splitTits (a : Signed (m+1)) : evenO m true K := ⟨mono K a, split_isometry K a⟩

theorem splitReads (L : Levi .even (m+1)) : Reads (evenO m true K).subtype L
    (connectedLevi (s := true) hp (l := labels L) (dual L)) :=
  mem_connectedLevi (s := true) (l := labels L) hp (fun h => by cases h) (dual L)

theorem split_based (h : L.Relative M a) :
    Based (fun x : evenO m true K => x.val.val)
      (connectedLevi (s := true) hp (l := labels L) (dual L))
      (connectedLevi (s := true) hp (l := labels M) (dual M)) (splitTits K a) :=
  based (evenO m true K).subtype splitIsometry_evenO (splitReads K hp L) (splitReads K hp M)
    h (g := splitTits K a) rfl

def splitLift (h : L.Relative M a) :
    WeylLift (orthogonalFlag m true K hp (labels L) (dual L)).pair
      (orthogonalFlag m true K hp (labels M) (dual M)).pair :=
  lift (s := true) (l := labels L) (t := labels M) hp (dual L) (dual M) (split_based K hp h).1

theorem splitLift_pinned (h : L.Relative M a) :
    Pinned (k := .even) a (splitLift K hp h).rep.val.val :=
  pinned_of_eq h.1 (mono_val (F := K) a)

theorem splitLift_outer (h : L.Relative M a) (ha : outside .even a) :
    (splitLift K hp h).rep.val.val.det = -1 ∧ ∃ y : evenSO m true K,
      (splitLift K hp h).rep = specialIncl m true K y * epsilon m true K ∧
      y.val.val = matrix .even K (connectedPart .even a) ∧
      ∀ W : List (Simple .even (m+1)), Reduced (connectedPart .even a) W →
        y.val.val = (W.map (Simple.pinned K)).prod :=
  right_component (evenO m true K).subtype rfl (fun _ => Iff.rfl) (g := (splitLift K hp h).rep) rfl ha

end Split
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.EvenLift

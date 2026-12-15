import Langlands.Endoscopy.Classical.EvenOrthogonalParabolic

/-! # Standard parabolics and Levi products in the even orthogonal group

Targets at characteristic-zero field points for AGIKMS §1.2 and the
coordinates of §A.3, with tests in split dimension four.
-/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

universe u v

/-- The two determinant fibres inside a subgroup of O. -/
def TwoComponents {F : Type*} [Field F] {m : ℕ} {d : Fˣ}
    (H H₀ : Subgroup (full m d)) : Prop :=
  H ⊓ special m d = H₀ ∧ epsilon m d ∈ H ∧
    ∀ g : full m d, g ∈ H ↔ g ∈ H₀ ∨ ∃ h ∈ H₀, g = h * epsilon m d

/-- The diagonal torus over a splitting field and the pair normalizer over `F`. -/
def PairNormalizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    TwoComponents (pairNormalizer m d) (standardTorus m d) ∧
    ∀ (K : Type v) [Field K] [Algebra F K] (r : K), r ^ 2 = algebraMap F K d.val →
      ∀ g : full m d, g ∈ standardTorus m d ↔
        ∀ i j : Index m, i ≠ j → sourceMatrix r g i j = 0

/-- Standardness, the action on wings and the precise exception to distinctness. -/
def StandardFlagStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (s : StandardFlag m d),
    (∀ V ∈ s.spaces, (form m d).IsTotallyIsotropic V) ∧
    (∀ V ∈ s.spaces, ∀ W ∈ s.spaces, V ≤ W ∨ W ≤ V) ∧
    standardBorel m d ≤ s.connectedP ∧ standardTorus m d ≤ s.connectedM ∧
    s.connectedP.map (MulAut.conj (epsilon m d)).toMonoidHom = s.flip.connectedP ∧
    s.connectedM.map (MulAut.conj (epsilon m d)).toMonoidHom = s.flip.connectedM ∧
    (s.connectedP = s.flip.connectedP ↔ s.wing = none ∨ s.cuts.last = m) ∧
    (s.cuts.last = m → s.connectedP = s.eraseWing.connectedP ∧
      s.connectedM = s.eraseWing.connectedM)

/-- Exact products by `T` in the stable case and the retained subgroups otherwise. -/
def ParabolicComponentStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (s : StandardFlag m d),
    (s.Stable ↔ epsilon m d ∈ Subgroup.normalizer (s.connectedP : Set (full m d))) ∧
    (s.Stable ↔ s.wing = none ∨ s.cuts.last = m) ∧
    s.levi ≤ s.parabolic ∧
    (s.Stable →
      pairNormalizer m d ≤ Subgroup.normalizer (s.connectedM : Set (full m d)) ∧
      TwoComponents s.parabolic s.connectedP ∧ TwoComponents s.levi s.connectedM ∧
      (∀ g : full m d, g ∈ s.parabolic ↔
        ∃ h ∈ s.connectedP, ∃ t ∈ pairNormalizer m d, g = h * t) ∧
      (∀ g : full m d, g ∈ s.levi ↔
        ∃ h ∈ s.connectedM, ∃ t ∈ pairNormalizer m d, g = h * t)) ∧
    (¬s.Stable → s.parabolic = s.connectedP ∧ s.levi = s.connectedM ∧
      epsilon m d ∉ s.parabolic ∧ epsilon m d ∉ s.levi)

/-- With no essential wing, the residual group keeps the binary plane. -/
def BlockLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (s : StandardFlag m d),
    s.wing = none ∨ s.cuts.last = m →
    let c := s.cuts
    let q := m - c.last
    (∃ e : (c.Blocks F × special q d) ≃* s.connectedM,
      ∀ a h x, (e (a,h)).val.val x = c.blockAction a h.val x) ∧
    (∃ e : (c.Blocks F × full q d) ≃* s.levi,
      (∀ a h x, (e (a,h)).val.val x = c.blockAction a h x) ∧
      (∀ a h, det m d (e (a,h)).val = det q d h) ∧
      (e (1, epsilon q d)).val = epsilon m d)

/-- Any wing yields the connected GL product. An essential wing exhausts `M` too. -/
def WingLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (c : Cuts m)
      (r : {r : F // r ^ 2 = d.val}),
    let s : StandardFlag m d := ⟨c, some r⟩
    (∃ e : c.finish.Blocks F ≃* s.connectedM,
      ∀ a x, (e a).val.val x = c.wingAction r a x) ∧
    (c.last < m → ∃ e : c.finish.Blocks F ≃* s.levi,
      ∀ a x, (e a).val.val x = c.wingAction r a x)

/-- All standard parabolics in dimension two give the whole group. -/
def BinaryParabolicStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : Fˣ) (s : StandardFlag 0 d),
    standardBorel 0 d = special 0 d ∧ standardTorus 0 d = special 0 d ∧
    pairNormalizer 0 d = ⊤ ∧ s.Stable ∧ s.connectedP = special 0 d ∧
    s.connectedM = special 0 d ∧ s.parabolic = ⊤ ∧ s.levi = ⊤

/-- The standard flag, component and block comparisons together. -/
def ParabolicStatement : Prop :=
  PairNormalizerStatement.{u,v} ∧ StandardFlagStatement.{u} ∧
  ParabolicComponentStatement.{u} ∧ BlockLeviStatement.{u} ∧
  WingLeviStatement.{u} ∧ BinaryParabolicStatement.{u}

namespace SplitFour

def noCuts : Cuts 1 := ⟨∅, by simp⟩

def lineCut : Cuts 1 := ⟨{1}, by simp⟩

def root : {r : ℂ // r ^ 2 = (1 : ℂˣ).val} := ⟨1, by simp⟩

def plane : StandardFlag 1 (1 : ℂˣ) := ⟨noCuts, some root⟩

def linePlane : StandardFlag 1 (1 : ℂˣ) := ⟨lineCut, some root⟩

example : noCuts.finish.ends = {2} ∧ ∀ b : noCuts.finish.ends, noCuts.finish.width b = 2 := by
  simp [noCuts, Cuts.finish, Cuts.width, Cuts.start]
  decide

example : lineCut.ends = {1} ∧ ∀ b : lineCut.ends, lineCut.width b = 1 := by
  simp [lineCut, Cuts.width, Cuts.start]
  decide

example (f : StandardFlagStatement.{0}) (p : ParabolicComponentStatement.{0})
    (w : WingLeviStatement.{0}) :
    plane.connectedP.map (MulAut.conj (epsilon 1 (1 : ℂˣ))).toMonoidHom = plane.flip.connectedP ∧
    plane.connectedP ≠ plane.flip.connectedP ∧ plane.parabolic = plane.connectedP ∧
    plane.levi = plane.connectedM ∧
    ∃ e : noCuts.finish.Blocks ℂ ≃* plane.levi,
      ∀ a x, (e a).val.val x = noCuts.wingAction root a x := by
  have hf := f ℂ 1 1 plane
  have hp := p ℂ 1 1 plane
  have hn : ¬(plane.wing = none ∨ plane.cuts.last = 1) := by
    simp [plane, noCuts, Cuts.last]
  have hu := hp.2.2.2.2 (mt hp.2.1.mp hn)
  exact ⟨hf.2.2.2.2.1, mt hf.2.2.2.2.2.2.1.mp hn, hu.1, hu.2.1,
    (w ℂ 1 1 noCuts root).2 (by simp [noCuts, Cuts.last])⟩

example (f : StandardFlagStatement.{0}) (p : ParabolicComponentStatement.{0})
    (b : BlockLeviStatement.{0}) :
    linePlane.connectedP = linePlane.eraseWing.connectedP ∧ linePlane.Stable ∧
    TwoComponents linePlane.parabolic linePlane.connectedP ∧
    TwoComponents linePlane.levi linePlane.connectedM ∧
    ∃ e : (lineCut.Blocks ℂ × full 0 (1 : ℂˣ)) ≃* linePlane.levi,
      (e (1, epsilon 0 (1 : ℂˣ))).val = epsilon 1 (1 : ℂˣ) := by
  have hl : linePlane.cuts.last = 1 := by simp [linePlane, lineCut, Cuts.last]
  have hp := p ℂ 1 1 linePlane
  have hs := hp.2.1.mpr (.inr hl)
  have hc := hp.2.2.2.1 hs
  obtain ⟨e, _, _, he⟩ := (b ℂ 1 1 linePlane (.inr hl)).2
  exact ⟨((f ℂ 1 1 linePlane).2.2.2.2.2.2.2 hl).1, hs, hc.2.1, hc.2.2.1, e, he⟩

end SplitFour
end Langlands.Endoscopy.EvenOrthogonal

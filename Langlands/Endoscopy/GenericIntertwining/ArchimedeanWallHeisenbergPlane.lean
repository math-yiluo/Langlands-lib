import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergAdjoint

/-! # Induction coordinates on a multipliable unitary weight -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot ClassicalAdjoint
open ArchimedeanClassical (component)
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open private read_surjective read_action singleEquiv from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergAdjoint
open scoped _root_.Matrix Classical

variable {χ : ComplexCharacterData}

private def planeEquiv {U : FiniteRepresentation.{0,0,0} ℂ RealWeil} (f : U →ₗ[ℂ] ℂ)
    (he : ∀ z x, f (U.representation (RealWeil.ofComplex z) x) = (χ.character z : ℂ) * f x)
    (hb : Function.Bijective (fun x => (f x, f (U.representation RealWeil.j x)))) :
    FiniteRepresentation.Equiv χ.realInducedRepresentation.val U := by
  let F : U →ₗ[ℂ] inducedFunctions χ.character :=
    { toFun := fun x => ⟨fun g => f (U.representation g x), by
        intro z g
        dsimp only
        rw [map_mul, Module.End.mul_apply, he]⟩
      map_add' := fun x y => Subtype.ext (funext fun g => by
        change f (U.representation g (x + y)) = _ + _
        rw [map_add, map_add])
      map_smul' := fun c x => Subtype.ext (funext fun g => by
        change f (U.representation g (c • x)) = c • f (U.representation g x)
        rw [map_smul, map_smul]) }
  have hb' : Function.Bijective F := by
    have h : (inductionCoordinates χ.character) ∘ F =
        fun x => (f x, f (U.representation RealWeil.j x)) := by
      funext x
      change (f (U.representation 1 x), _) = _
      rw [map_one]; rfl
    rw [← h] at hb
    exact (Function.Bijective.of_comp_iff' (inductionCoordinates χ.character).bijective F).mp hb
  let e : U.representation.Equiv (inductionRightAction χ.character) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective F hb') (fun g => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext a
      change f (U.representation a (U.representation g x)) = f (U.representation (a * g) x)
      rw [map_mul, Module.End.mul_apply])
  exact (e.trans (inductionEquiv χ.character)).symm

variable {n : ℕ} {L : Levi .linear n} {β : Weight n}
local notation "m" => ClassicalAdjoint.size Kind.linear n
local notation "ξ" => fun i => restrict L (ClassicalAdjoint.weight Kind.linear n i)

/-- The two matrix positions in a restricted weight and the one in its double.
The middle index is fixed by reversal and the two endpoints are exchanged. -/
structure WeightChain (L : Levi .linear n) (β : Weight n) where
  i : Fin m
  j : Fin m
  k : Fin m
  rev : i.rev = k
  mid : j.rev = j
  distinct : i ≠ k
  plane : ∀ a b, restrict L (ClassicalAdjoint.weight .linear n a) -
      restrict L (ClassicalAdjoint.weight .linear n b) = β ↔
    (a = i ∧ b = j) ∨ (a = j ∧ b = k)
  center : ∀ a b, restrict L (ClassicalAdjoint.weight .linear n a) -
      restrict L (ClassicalAdjoint.weight .linear n b) = β + β ↔ a = i ∧ b = k

namespace WeightChain

variable (c : WeightChain L β) (ht : Twist.unitary.Fits L)
  (φ : ClassicalAdjoint.Parameter L .unitary component)

local notation "V" => fun γ => WeilDeligneRepresentation.toFiniteRepresentation
  (constituent component_square ht φ γ)
local notation "readM" => constituentRead component_square ht φ

theorem first : ξ c.i - ξ c.j = β := (c.plane _ _).mpr (Or.inl ⟨rfl,rfl⟩)
theorem second : ξ c.j - ξ c.k = β := (c.plane _ _).mpr (Or.inr ⟨rfl,rfl⟩)

theorem left_ne : c.i ≠ c.j := by
  intro h
  exact c.distinct (by rw [← c.rev, h, c.mid])

theorem right_ne : c.j ≠ c.k := by
  intro h
  exact c.left_ne (by simpa only [c.mid, Fin.rev_rev] using congrArg Fin.rev (h.trans c.rev.symm).symm)

private theorem unique_left {a : Fin m} (ha : ξ a = ξ c.i) : a = c.i :=
  ((c.center a c.k).mp (by dsimp only at ha; rw [ha]; exact (c.center _ _).mpr ⟨rfl,rfl⟩)).1

private theorem unique_mid {a : Fin m} (ha : ξ a = ξ c.j) : a = c.j := by
  rcases (c.plane c.i a).mp (by dsimp only at ha; rw [ha]; exact c.first) with h | h
  · exact h.2
  exact False.elim (c.left_ne h.1)

private theorem row (g : RealWeil) (X : Mat m) (b : Fin m) :
    ((φ.toFun g).val * X) c.i b = (φ.toFun g).val c.i c.i * X c.i b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c.i]
  · intro a _ ha
    rw [show (φ.toFun g).val c.i a = 0 from by
      by_contra h
      exact ha (c.unique_left (φ.levi g c.i a h).symm), zero_mul]
  · simp

private theorem column (g : RealWeil) (X : Mat m) (a : Fin m) :
    (X * (φ.toFun g)⁻¹.val) a c.j = X a c.j * (φ.toFun g)⁻¹.val c.j c.j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c.j]
  · intro b _ hb
    rw [show (φ.toFun g)⁻¹.val b c.j = 0 from by
      by_contra h
      exact hb (c.unique_mid (blocks_inv ξ (φ.levi g) b c.j h)), mul_zero]
  · simp

/-- Ratio of the two diagonal coordinates, written using the inverse matrix. -/
def ratio (g : RealWeil) : ℂ := (φ.toFun g).val c.i c.i * (φ.toFun g)⁻¹.val c.j c.j

theorem ratio_ne (g : RealWeil) : c.ratio φ g ≠ 0 := by
  have hi := c.row φ g (φ.toFun g)⁻¹.val c.i
  have hj := c.column φ g (φ.toFun g).val c.j
  rw [Units.mul_inv, Matrix.one_apply_eq] at hi hj
  apply mul_ne_zero
  · intro h
    rw [h, zero_mul] at hi
    exact one_ne_zero hi
  · intro h
    rw [h, mul_zero] at hj
    exact one_ne_zero hj

private theorem complex_entry (z : ComplexWeil) (X : Mat m) :
    adjoint φ (RealWeil.ofComplex z) X c.i c.j = c.ratio φ (RealWeil.ofComplex z) * X c.i c.j := by
  rw [adjoint, ite_eq_left (show component (RealWeil.ofComplex z) = 1 from rfl),
    c.column, c.row, ratio]
  ring

private theorem j_entry (X : Mat m) : adjoint φ RealWeil.j X c.i c.j =
    (c.ratio φ RealWeil.j * -(-1 : ℂ) ^ (c.i.val + c.j.val)) * X c.j c.k := by
  have h : component RealWeil.j ≠ 1 := by
    change (-1 : ℂˣ) ≠ 1
    norm_num
  rw [adjoint, ite_eq_right h, c.column, c.row, ratio, twistLie, PinnedRoot.unitary,
    Matrix.of_apply, c.mid, c.rev]
  ring

private def entry (γ : Weight n) (a b : Fin m) : V γ →ₗ[ℂ] ℂ where
  toFun v := readM γ v a b
  map_add' := by intros; simp
  map_smul' := by intros; simp

private theorem eq_of_entries {v w : V β} (h₁ : readM β v c.i c.j = readM β w c.i c.j)
    (h₂ : readM β v c.j c.k = readM β w c.j c.k) : v = w := by
  apply constituentRead_injective component_square ht φ β
  ext a b
  by_cases he : ξ a - ξ b = β
  · rcases (c.plane a b).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₁
    · exact h₂
  · have hz (x : V β) : readM β x a b = 0 := by
      by_contra h
      exact he ((show Supported ξ β (readM β x) from x.property) a b h)
    rw [hz, hz]

private theorem entries_surj (u v : ℂ) : ∃ x : V β,
    readM β x c.i c.j = u ∧ readM β x c.j c.k = v := by
  let X : Mat m := Matrix.single c.i c.j u + Matrix.single c.j c.k v
  have hX : Supported ξ β X := by
    intro a b hab
    by_contra h
    have hn := mt (c.plane a b).mpr h
    simp only [not_or] at hn
    apply hab
    unfold X
    rw [Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _
      (fun h => hn.1 ⟨h.1.symm,h.2.symm⟩), Matrix.single_apply_of_ne _ _ _ _ _
      (fun h => hn.2 ⟨h.1.symm,h.2.symm⟩), add_zero]
  obtain ⟨x,hx⟩ := read_surjective ht φ β hX
  exact ⟨x, by rw [hx]; simp [X, c.left_ne.symm], by rw [hx]; simp [X, c.left_ne]⟩

/-- The full weight space is induced from the observed diagonal ratio, including
when that character is fixed by complex conjugation. -/
def planeEquivalence (hχ : ∀ z, (χ.character z : ℂ) = c.ratio φ (RealWeil.ofComplex z)) :
    FiniteRepresentation.Equiv χ.realInducedRepresentation.val (V β) := by
  let f := entry ht φ β c.i c.j
  let r := c.ratio φ RealWeil.j * -(-1 : ℂ) ^ (c.i.val + c.j.val)
  have hr : r ≠ 0 := mul_ne_zero (c.ratio_ne φ _) (neg_ne_zero.mpr (by simp))
  have hj (x : V β) : f ((V β).representation RealWeil.j x) = r * readM β x c.j c.k := by
    change readM β ((V β).representation RealWeil.j x) c.i c.j = _
    rw [read_action]
    exact c.j_entry φ _
  refine planeEquiv (U := V β) f ?_ ⟨?_,?_⟩
  · intro z x
    change readM β ((V β).representation (RealWeil.ofComplex z) x) c.i c.j = _
    rw [read_action, c.complex_entry, hχ]
    rfl
  · intro x y h
    apply c.eq_of_entries ht φ (congrArg Prod.fst h)
    have he : f ((V β).representation RealWeil.j x) = f ((V β).representation RealWeil.j y) :=
      congrArg Prod.snd h
    rw [hj, hj] at he
    exact mul_left_cancel₀ hr he
  · rintro ⟨u,v⟩
    obtain ⟨x,hx,hy⟩ := c.entries_surj ht φ u (v / r)
    refine ⟨x, Prod.ext hx ?_⟩
    change f ((V β).representation RealWeil.j x) = v
    rw [hj, hy, mul_div_cancel₀ _ hr]

/-- A choice of the plane presentation with one induced block. -/
def planePresentation (hχ : ∀ z, (χ.character z : ℂ) = c.ratio φ (RealWeil.ofComplex z))
    {U : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil} (hu : U.val = V β) :
    RealPresentation U :=
  ⟨[.induced χ], (singleEquiv (.induced χ)).symm.trans (hu.symm ▸ c.planeEquivalence ht φ hχ)⟩

theorem planePresentation_blocks (hχ : ∀ z, (χ.character z : ℂ) = c.ratio φ (RealWeil.ofComplex z))
    {U : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil} (hu : U.val = V β) :
    (c.planePresentation ht φ hχ hu).blocks = [.induced χ] := rfl

end WeightChain
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

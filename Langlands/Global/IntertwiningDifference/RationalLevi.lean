import Langlands.Global.AdelicEisensteinRationalCosets
import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! # Levi decomposition of rational points of a parabolic -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}

/-- When the multiplication `M × U → P` is an isomorphism, for every rational point `γ ∈ P(F)`
there are `m ∈ M(F)` and `u ∈ U(F)` such that the image in `G(𝔸)` under `p` of the principal adele
of `γ` is the product of the images of the principal adeles of `m` under `l ≫ p` and of `u` under
`iU ≫ p`. The conclusion is this equality in `G(𝔸)`; the equality `γ = l(m) iU(u)` in `P(F)` is
established inside the proof and is not part of the statement. -/
theorem exists_rational_levi_mul_radical {p : P ⟶ G} (l : M ⟶ P) (iU : U ⟶ P)
    (hmul : IsIso (subgroupMultiplication l iU)) (q : RationalGroupPoints F P) :
    ∃ (m : RationalGroupPoints F M) (n : RationalGroupPoints F U),
      map F P G p (rational F P q) =
        map F M G (l ≫ p) (rational F M m) * map F U G (iU ≫ p) (rational F U n) := by
  let := hmul
  let Tq := (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))
  let z : Tq ⟶ M.X ⊗ U.X := q ≫ inv (subgroupMultiplication l iU)
  let m : RationalGroupPoints F M := z ≫ fst M.X U.X
  let n : RationalGroupPoints F U := z ≫ snd M.X U.X
  have hz : lift (z ≫ fst M.X U.X) (z ≫ snd M.X U.X) = z := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hq : M.affinePointsTarget l (CommAlgCat.of F F) m *
      U.affinePointsTarget iU (CommAlgCat.of F F) n = q := by
    change (m ≫ l.hom.hom) * (n ≫ iU.hom.hom) = q
    have hcomp := comp_subgroupMultiplication l iU (z ≫ fst M.X U.X) (z ≫ snd M.X U.X)
    rw [hz] at hcomp
    rw [← hcomp]
    simp [z]
  have hr (H : GroupScheme (Spec (CommRingCat.of F))) (f : H ⟶ P)
      (x : RationalGroupPoints F H) :
      map F P G p (rational F P (H.affinePointsTarget f (CommAlgCat.of F F) x)) =
        map F H G (f ≫ p) (rational F H x) := by
    rw [map_comp_apply_of_hom]
    exact congrArg (map F P G p) (DFunLike.congr_fun (rational_naturality F H f) x)
  refine ⟨m, n, ?_⟩
  rw [← hq, map_mul, map_mul, hr M l m, hr U iU n]

/-- When the multiplication `M × U → P` is an isomorphism, every element of `rationalImage F p`
is a product of an element of `rationalImage F (l ≫ p)` and an element of
`rationalImage F (iU ≫ p)`. -/
theorem exists_rationalImage_levi_mul_radical {p : P ⟶ G} (l : M ⟶ P) (iU : U ⟶ P)
    (hmul : IsIso (subgroupMultiplication l iU)) {g₀ : AdelicGroupPoints F G}
    (hg₀ : g₀ ∈ rationalImage F p) :
    ∃ m ∈ rationalImage F (l ≫ p), ∃ v ∈ rationalImage F (iU ≫ p), g₀ = m * v := by
  obtain ⟨q, rfl⟩ := hg₀
  obtain ⟨m, n, h⟩ := exists_rational_levi_mul_radical (p := p) l iU hmul q
  exact ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, h⟩

end Langlands.Global.AdelicGroupPoints

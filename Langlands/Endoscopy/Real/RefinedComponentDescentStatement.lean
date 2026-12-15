import Langlands.Endoscopy.Real.OuterCoset

/-! # Descent of one-dimensional refined component labels -/

noncomputable section

namespace Langlands.Endoscopy.Real

universe u v w

variable {D : Type u} [Group D] {C : Type v} [Group C] {A : Type w} [Group A]

/-- The map of connected-side component groups induced by a refinement `p`. -/
def componentKernelMap (p : D →* C) (q : C →* A) : (q.comp p).ker →* q.ker where
  toFun x := ⟨p x, x.property⟩
  map_one' := Subtype.ext (map_one p)
  map_mul' x y := Subtype.ext (map_mul p x.val y.val)

/-- Inflate an extension and its prescribed restriction together. -/
def ComponentExtension.inflate {q : C →* A} {η : q.ker →* ℂˣ}
    (ρ : ComponentExtension q η) (p : D →* C) :
    ComponentExtension (q.comp p) (η.comp (componentKernelMap p q)) :=
  ⟨ρ.val.comp p, by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun ρ.property (componentKernelMap p q x)⟩

/-- A refined character descends precisely when it kills the refinement kernel.
Inflation identifies all extension fibres over descending characters, including
in the case of a noncommutative refined group. -/
def RefinedComponentDescentStatement : Prop :=
  ∀ {D : Type u} [Group D] {C : Type v} [Group C] {A : Type w} [Group A]
    (p : D →* C), Function.Surjective p → ∀ q : C →* A,
    (∀ ξ : (q.comp p).ker →* ℂˣ,
      (∀ x, p x.val = 1 → ξ x = 1) ↔
        ∃! η : q.ker →* ℂˣ, η.comp (componentKernelMap p q) = ξ) ∧
    ∀ η : q.ker →* ℂˣ,
      Function.Bijective (fun ρ : ComponentExtension q η => ρ.inflate p) ∧
      ∀ (ρ : ComponentExtension q η) (χ : A →* ℂˣ),
        (ρ.twist χ).inflate p = (ρ.inflate p).twist χ

end Langlands.Endoscopy.Real

import Langlands.Endoscopy.DualWeylStabilizerProof
import Langlands.LinearAlgebra.RootDatumBaseExists

/-! # Weyl group elements fixing a character evaluation

Let `P` be a finite reduced root datum on free lattices `X` and `Y` of finite rank whose coroots
span a saturated sublattice of `Y`, and let `κ : X → Lˣ` be a homomorphism to the units of a
field (the evaluation of characters at a point of the torus). An element of the Weyl group of
`P`, acting on `X`, that fixes `κ` lies in every subgroup containing the reflections in the
roots trivial at `κ`. This is Steinberg's lemma `dualWeylStabilizer`, applied to the flipped
datum.
-/

noncomputable section

universe u

open Multiplicative

namespace Langlands.LinearAlgebra.ReflectionStabilizer

variable {J X Y : Type u} [Finite J] [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- An element of the closure of the reflections that fixes `κ` lies in every subgroup
containing the reflections in the roots trivial at `κ`, when the coroots span a saturated
sublattice. -/
theorem mem_of_fixes {L : Type*} [Field L] (P : RootDatum J X Y) [P.IsReduced]
    [Module.IsTorsionFree ℤ (Y ⧸ P.corootSpan ℤ)]
    (κ : Multiplicative X →* Lˣ) (W : Subgroup (X ≃ₗ[ℤ] X))
    (hW : ∀ j, κ (ofAdd (P.root j)) = 1 → P.reflection j ∈ W)
    {e : X ≃ₗ[ℤ] X} (he : e ∈ Subgroup.closure (Set.range P.reflection))
    (hfix : ∀ χ, κ (ofAdd (e χ)) = κ (ofAdd χ)) : e ∈ W := by
  let D : Endoscopy.Nonstandard.BasedDatum.{u, u, u} :=
    { I := J, X := Y, Y := X, datum := P.flip, base := RootDatumBase.base P.flip }
  have : Module.IsTorsionFree ℤ (D.X ⧸ D.datum.rootSpan ℤ) :=
    inferInstanceAs (Module.IsTorsionFree ℤ (Y ⧸ P.corootSpan ℤ))
  have hop : MulOpposite.op e ∈
      Subgroup.closure (Set.range (MulOpposite.op ∘ P.flip.coreflection)) := by
    clear hfix
    induction he using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨j, rfl⟩
    | one => exact one_mem _
    | mul x y _ _ hx hy =>
      rw [MulOpposite.op_mul]
      exact mul_mem hy hx
    | inv x _ hx =>
      rw [MulOpposite.op_inv]
      exact inv_mem hx
  rw [← RootPairing.range_weylGroup_coweightHom] at hop
  obtain ⟨s, hs⟩ := hop
  have hse : (s : RootPairing.Aut P.flip).coweightEquiv = e :=
    congrArg MulOpposite.unop hs
  have hfixD : Endoscopy.FixesDualPoint D κ s := fun y => by
    change κ (ofAdd ((s : RootPairing.Aut P.flip).coweightEquiv y)) = κ (ofAdd y)
    rw [hse]
    exact hfix y
  have hmem := (Endoscopy.dualWeylStabilizer D κ s).mp hfixD
  let Q : Subgroup D.datum.weylGroup :=
    W.op.comap ((RootPairing.Equiv.coweightHom P.flip).comp P.flip.weylGroup.subtype)
  have hle : Endoscopy.dualRootWeyl D κ ≤ Q := by
    rw [Endoscopy.dualRootWeyl, Subgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    change MulOpposite.op (RootPairing.Equiv.reflection P.flip j).coweightEquiv ∈ W.op
    rw [RootPairing.Equiv.reflection_coweightEquiv]
    exact hW j hj
  have hQ := hle hmem
  change MulOpposite.op (s : RootPairing.Aut P.flip).coweightEquiv ∈ W.op at hQ
  rw [hse] at hQ
  exact hQ

end Langlands.LinearAlgebra.ReflectionStabilizer

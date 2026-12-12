import Langlands.AbelianScheme.FiniteFieldHomDescent
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange

/-! # Frobenius and finite-field descent of homomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {F k : Type u} [Field F] [Field k] [Finite F] [Algebra F k]

/-- Every geometric homomorphism between abelian schemes over a finite field
intertwines some positive power of their genuine Frobenius endomorphisms. -/
theorem exists_fieldFrobenius_pow_naturality [Algebra.IsAlgebraic F k]
    {A B : AbelianScheme (Spec (.of F))}
    (f : (baseChange (baseMap F k)).obj A ⟶ (baseChange (baseMap F k)).obj B) :
    ∃ n : ℕ, 0 < n ∧
      (baseChange (baseMap F k)).map ((fieldFrobenius A) ^ n).asHom ≫ f =
        f ≫ (baseChange (baseMap F k)).map ((fieldFrobenius B) ^ n).asHom := by
  obtain ⟨M, hM, _, f₀, hf⟩ := exists_finiteFieldHomModel f ∅
  let _ : Finite M := hM
  let n := Module.finrank F M
  let b := baseChange (baseMap F M)
  let c := baseChange (baseMap M k)
  let d := baseChange (baseMap F k)
  let a := (intermediateFieldBaseChangeIso M A).hom
  let z := (intermediateFieldBaseChangeIso M B).hom
  let FA := ((fieldFrobenius A) ^ n).asHom
  let FB := ((fieldFrobenius B) ^ n).asHom
  have ha : d.map FA ≫ a = a ≫ c.map (fieldFrobenius (b.obj A)).asHom :=
    (intermediateFieldBaseChangeIso_naturality M FA).trans
      (congrArg (fun t => a ≫ c.map t) (baseChange_map_fieldFrobenius_pow A))
  have hz : d.map FB ≫ z = z ≫ c.map (fieldFrobenius (b.obj B)).asHom :=
    (intermediateFieldBaseChangeIso_naturality M FB).trans
      (congrArg (fun t => z ≫ c.map t) (baseChange_map_fieldFrobenius_pow B))
  have h₀ : c.map (fieldFrobenius (b.obj A)).asHom ≫ c.map f₀ =
      c.map f₀ ≫ c.map (fieldFrobenius (b.obj B)).asHom := by
    rw [← c.map_comp, ← c.map_comp, fieldFrobenius_naturality]
  change a ≫ c.map f₀ = f ≫ z at hf
  refine ⟨n, Module.finrank_pos, (cancel_mono z).mp ?_⟩
  change (d.map FA ≫ f) ≫ z = (f ≫ d.map FB) ≫ z
  calc
    _ = (d.map FA ≫ a) ≫ c.map f₀ := by rw [Category.assoc, ← hf, Category.assoc]
    _ = a ≫ c.map f₀ ≫ c.map (fieldFrobenius (b.obj B)).asHom := by
      rw [ha, Category.assoc, h₀]
    _ = _ := by rw [← Category.assoc, hf, Category.assoc, ← hz, Category.assoc]

end Langlands.AbelianScheme

import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Right mates of a commutative cube

A cube of natural transformations whose four vertical faces are squares of left adjoints
transposes, along the adjunctions, to a cube of right mates. The statement is given at one object,
with the mates described by their counit transposes only.
-/

open CategoryTheory

namespace Langlands.CategoryTheory

variable {C₁ C₂ D₁ D₂ C₁' C₂' D₁' D₂' : Type*} [Category C₁] [Category C₂] [Category D₁]
  [Category D₂] [Category C₁'] [Category C₂'] [Category D₁'] [Category D₂']
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
  {L' : C₂' ⥤ C₁'} {R' : C₁' ⥤ C₂'} {Ls' : D₂' ⥤ D₁'} {Rs' : D₁' ⥤ D₂'}
  (a : L ⊣ R) (b : Ls ⊣ Rs) (a' : L' ⊣ R') (b' : Ls' ⊣ Rs')
  {Φ₁ : C₁ ⥤ D₁} {Φ₂ : C₂ ⥤ D₂} {Φ₁' : C₁' ⥤ D₁'} {Φ₂' : C₂' ⥤ D₂'}
  {G₁ : C₁ ⥤ C₁'} {G₂ : C₂ ⥤ C₂'} {H₁ : D₁ ⥤ D₁'} {H₂ : D₂ ⥤ D₂'}

/-- **Right mates of a commutative cube.** Let `p : Φ₂ ⋙ Ls ⟶ L ⋙ Φ₁` and
`p' : Φ₂' ⋙ Ls' ⟶ L' ⋙ Φ₁'` be squares of left adjoints, joined by `γ₁ : Φ₁ ⋙ H₁ ⟶ G₁ ⋙ Φ₁'`,
by a map `γ₂ : H₂ Φ₂ (R K) ⟶ Φ₂' G₂ (R K)` and by the squares `qC : G₂ ⋙ L' ⟶ L ⋙ G₁` and
`qD : H₂ ⋙ Ls' ⟶ Ls ⋙ H₁`, such that the cube commutes at `R K`. Then the right mates `e`, `e'`
of `p`, `p'` and `bd`, `bc` of `qD`, `qC`, each given by its counit transpose, form a commutative
square at `K`. -/
theorem mate_cube (p : Φ₂ ⋙ Ls ⟶ L ⋙ Φ₁) (p' : Φ₂' ⋙ Ls' ⟶ L' ⋙ Φ₁')
    (γ₁ : Φ₁ ⋙ H₁ ⟶ G₁ ⋙ Φ₁') (qC : G₂ ⋙ L' ⟶ L ⋙ G₁) (qD : H₂ ⋙ Ls' ⟶ Ls ⋙ H₁) (K : C₁)
    (γ₂ : H₂.obj (Φ₂.obj (R.obj K)) ⟶ Φ₂'.obj (G₂.obj (R.obj K)))
    (e : Φ₂.obj (R.obj K) ⟶ Rs.obj (Φ₁.obj K))
    (he : Ls.map e ≫ b.counit.app (Φ₁.obj K) = p.app (R.obj K) ≫ Φ₁.map (a.counit.app K))
    (bd : H₂.obj (Rs.obj (Φ₁.obj K)) ⟶ Rs'.obj (H₁.obj (Φ₁.obj K)))
    (hbd : Ls'.map bd ≫ b'.counit.app (H₁.obj (Φ₁.obj K)) =
      qD.app (Rs.obj (Φ₁.obj K)) ≫ H₁.map (b.counit.app (Φ₁.obj K)))
    (bc : G₂.obj (R.obj K) ⟶ R'.obj (G₁.obj K))
    (hbc : L'.map bc ≫ a'.counit.app (G₁.obj K) = qC.app (R.obj K) ≫ G₁.map (a.counit.app K))
    (e' : Φ₂'.obj (R'.obj (G₁.obj K)) ⟶ Rs'.obj (Φ₁'.obj (G₁.obj K)))
    (he' : Ls'.map e' ≫ b'.counit.app (Φ₁'.obj (G₁.obj K)) =
      p'.app (R'.obj (G₁.obj K)) ≫ Φ₁'.map (a'.counit.app (G₁.obj K)))
    (hcube : Ls'.map γ₂ ≫ p'.app (G₂.obj (R.obj K)) ≫ Φ₁'.map (qC.app (R.obj K)) =
      qD.app (Φ₂.obj (R.obj K)) ≫ H₁.map (p.app (R.obj K)) ≫ γ₁.app (L.obj (R.obj K))) :
    H₂.map e ≫ bd ≫ Rs'.map (γ₁.app K) = γ₂ ≫ Φ₂'.map bc ≫ e' := by
  apply (b'.homEquiv _ _).symm.injective
  have n₁ := qD.naturality e
  have n₂ := γ₁.naturality (a.counit.app K)
  have n₃ := p'.naturality bc
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at n₁ n₂ n₃
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Functor.comp_obj,
    Adjunction.counit_naturality]
  rw [reassoc_of% hbd, reassoc_of% n₁, ← H₁.map_comp_assoc, he, H₁.map_comp_assoc, n₂, he',
    reassoc_of% n₃, ← Φ₁'.map_comp, hbc, Φ₁'.map_comp, reassoc_of% hcube]

end Langlands.CategoryTheory

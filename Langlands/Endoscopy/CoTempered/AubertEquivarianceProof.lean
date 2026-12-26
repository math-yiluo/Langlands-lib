import Langlands.Endoscopy.CoTempered.AubertEquivariance
import Langlands.Endoscopy.CoTempered.IntertwiningAubertProof

/-! # Proof of full-group equivariance of the Aubert comparison

This file proves `AubertEquivarianceStatement`: conjugating the dual of a restricted
full-group endomorphism by the comparison isomorphism gives a restricted full-group
endomorphism, when restriction is onto or has index two with an equivariant outside
representative.
-/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
universe g r h

/-- If `t : X ⟶ E X` and `c : Y ⟶ E Y` are matched by `D`, the natural isomorphism
`α : D E ≅ E D` and `i : D X ≅ Y`, then transport along `i` of the image under `D` of an
endomorphism commuting with `t` commutes with `c`. -/
private theorem dualEquivariance {C : Type*} [Category C] (D E : C ⥤ C)
    (α : E ⋙ D ≅ D ⋙ E) {X Y : C} (i : D.obj X ≅ Y)
    (t : X ⟶ E.obj X) (c : Y ⟶ E.obj Y)
    (compat : D.map t ≫ α.hom.app X ≫ E.map i.hom = i.hom ≫ c)
    (f : X ⟶ X) (hf : f ≫ t = t ≫ E.map f) :
    dualMap D i i f ≫ c = c ≫ E.map (dualMap D i i f) := by
  have nat : D.map (E.map f) ≫ α.hom.app X = α.hom.app X ≫ E.map (D.map f) :=
    α.hom.naturality f
  have hi : i.hom ≫ dualMap D i i f = D.map f ≫ i.hom := by simp [dualMap]
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, hi, Category.assoc, ← compat, ← Category.assoc, ← D.map_comp,
    hf, D.map_comp, Category.assoc, ← Category.assoc (D.map (E.map f)), nat]
  rw [← Category.assoc i.hom, ← compat]
  simp only [Category.assoc, ← E.map_comp, hi]

namespace AubertModel
variable {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ T)

/-- The dual of the restriction of `f`, transported by the comparison isomorphism. -/
private abbrev transportedMap (f : σ.IntertwiningMap σ) :=
  dualMap M.D M.ι M.ι
    (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem M.temperedSmooth M.temperedMem f)

/-- At a representative where the comparison is equivariant, the transported map commutes
with the action of the representative. -/
private theorem componentCommutes (a : G) (ha : M.EquivariantAt a)
    (f : σ.IntertwiningMap σ) :
    (SmoothRep.hom (M.transportedMap f).hom).toLinearMap * ρ a =
      ρ a * (SmoothRep.hom (M.transportedMap f).hom).toLinearMap := by
  obtain ⟨θ, stable, h, α, comp⟩ := ha
  let E := twist M.Q θ stable
  let t := componentMap M.Q θ stable M.restrict a h σ M.temperedSmooth M.temperedMem
  let c := componentMap M.Q θ stable M.restrict a h ρ M.smooth M.mem
  let u := restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem
    M.temperedSmooth M.temperedMem f
  have hf : u ≫ t = t ≫ E.map u := smoothHom_ext (f.isIntertwining' a).symm
  have he := dualEquivariance M.D E α M.ι t c comp u hf
  exact congrArg (fun k => (SmoothRep.hom k.hom).toLinearMap) he.symm

end AubertModel

theorem aubertEquivariance : AubertEquivarianceStatement.{g,r,h} := by
  intro G _ V W _ _ _ _ ρ σ A T M stable components
  refine ⟨stable, fun f => ?_⟩
  let u := SmoothRep.hom (M.transportedMap f).hom
  let l := u.toLinearMap
  have onRange (x : G) (hx : x ∈ M.restrict.range) : l * ρ x = ρ x * l := by
    obtain ⟨y, rfl⟩ := hx
    exact u.isIntertwining' y
  have comm (x : G) : l * ρ x = ρ x * l := by
    rcases components with onto | ⟨index, a, out, ha⟩
    · exact onRange x (onto x)
    by_cases hx : x ∈ M.restrict.range
    · exact onRange x hx
    have hm : x * a⁻¹ ∈ M.restrict.range := by
      simp [Subgroup.mul_mem_iff_of_index_two index, hx, out]
    have hc : l * ρ a = ρ a * l := M.componentCommutes a ha f
    calc
      _ = l * (ρ (x * a⁻¹) * ρ a) := by rw [← map_mul, inv_mul_cancel_right]
      _ = ρ (x * a⁻¹) * ρ a * l := by rw [← mul_assoc, onRange _ hm, mul_assoc, hc, mul_assoc]
      _ = _ := by rw [← map_mul, inv_mul_cancel_right]
  exact ⟨⟨l, comm⟩, smoothHom_ext rfl⟩

end Langlands.Endoscopy.CoTempered

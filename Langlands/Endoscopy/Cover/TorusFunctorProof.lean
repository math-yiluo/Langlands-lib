import Langlands.Endoscopy.Cover.TorusFunctor

/-! # Proof of functoriality in the evaluation model -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v r s

theorem torusFunctor : TorusFunctorStatement.{u,v,r,s} := by
  intro Γ M N _ _ _ _ ρ τ f W _ _ q T U _ _ _ _ L J d hL hJ hn hρ hτ
  refine ⟨⟨?_,fun _ => rfl⟩,fun _ _ => rfl,?_,?_⟩
  · intro k
    exact Subtype.ext (Prod.ext (map_one d) rfl)
  · intro y hy he
    apply DFunLike.ext
    intro x
    exact Subtype.ext (Prod.ext (hy x) (PontryaginDual.ext (he x)))
  · intro a b x
    exact congrArg (fun z => Circle.toUnits (x.val.2 (boundedPull f q a)) * z)
      (hn b (ordinaryPull f q b) (fun _ => rfl) x.val.1).symm

end Langlands.Endoscopy.Cover

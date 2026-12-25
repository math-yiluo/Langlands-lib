import Langlands.Endoscopy.Tempered.FullOrbitMatchingStatement
import Langlands.Endoscopy.Tempered.FullOrbitSum
import Langlands.Endoscopy.Tempered.ResidualAssemblyProof

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis
open scoped Classical

universe b m a d g k r j l z y v w x h

set_option maxHeartbeats 2600000 in
/-- `fullOrbitSum` on the source and on the target, with the common functional
`orbitAverage` divided by the target degree, gives the full orbital matching in Levi
product coordinates; the degree relation `q * t = p * idx` converts the two covering
degrees into the scalar `idx / t`. -/
theorem fullOrbitMatching : FullOrbitMatchingStatement.{b,m,a,d,g,k,r,j,l,z,y,v,w,x,h} := by
  intro ι _ _ H _ _ _ _ _ _ _ _ Z _ _ _ _ _ _ _ _ Γ μ σ κ O E M _ _ _ _ _ _ _ ν _ θ
    L _ _ N hN α β Y _ _ _ _ _ _ _ η _ U hU ζ e he idx t hi ht Ξ S T K _ γ w p q hp hq
    hdeg CS CT pull src tgt u
  let e₀ := N.subtype.comp (β.toMonoidHom.comp α.symm.toMonoidHom)
  choose A hA hAs hAr using fun ξ => fullOrbitSum O (S ξ) e₀ (γ ξ) (w ξ) (p ξ) (hp ξ) (CS ξ)
  choose D hD _ hDr using fun ξ => fullOrbitSum E (T ξ) e (γ ξ) (w ξ) (q ξ) (hq ξ) (CT ξ)
  let Λ := fun ξ => (q ξ : ℂ)⁻¹ • orbitAverage (γ ξ) (w ξ)
  have hsrc (f : SchwartzBruhat (∀ i, H i)) (x : ∀ i, H i) : src f (e₀ x) = f x := by
    dsimp only [src]
    rw [cosetTest_val, inv_one, one_mul]
    change SchwartzBruhat.extendZero hN _ (β (α.symm x) : M) = _
    rw [SchwartzBruhat.extendZero_apply_subtype]
    change f (α (β.symm (β (α.symm x)))) = f x
    rw [β.symm_apply_apply, α.apply_symm_apply]
  have htgt (g : SchwartzBruhat (∀ i, Z i)) (x : ∀ i, Z i) : tgt g (e x) = g x := by
    let δ := productOpenChart U ζ
    rw [show e x = (δ x).val from funext (he x)]
    change SchwartzBruhat.extendZero (isOpen_set_pi Set.finite_univ fun i _ => hU i)
      (Hecke.TestFunction.pullback δ.symm g) (δ x).val = _
    rw [SchwartzBruhat.extendZero_apply_subtype, Hecke.TestFunction.pullback_apply,
      δ.symm_apply_apply]
  have ht' : (↑(∏ i, t i) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ => ht i).ne'
  have hu : u * ↑(∏ i, t i) = (idx : ℂ) := div_mul_cancel₀ _ ht'
  have hmult (ξ : Ξ) : (p ξ : ℂ) * u = (q ξ : ℂ) := by
    apply mul_right_cancel₀ ht'
    rw [mul_assoc, hu]
    exact_mod_cast (hdeg ξ).symm
  have ha (ξ : Ξ) (f : SchwartzBruhat (∀ i, H i)) :
      A ξ (src f) = u * Λ ξ (fun y => O.productSum y f) := by
    apply mul_left_cancel₀ (show (p ξ : ℂ) ≠ 0 by exact_mod_cast (hp ξ).ne')
    rw [hAr ξ _ _ (hsrc f), ← mul_assoc, hmult]
    simp only [Λ, LinearMap.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (show (q ξ : ℂ) ≠ 0 by exact_mod_cast (hq ξ).ne')]
  have hd (ξ : Ξ) (g : SchwartzBruhat (∀ i, Z i)) :
      D ξ (tgt g) = Λ ξ (fun y => E.productSum y g) := by
    simp only [Λ, LinearMap.smul_apply, smul_eq_mul, ← hDr ξ _ _ (htgt g),
      inv_mul_cancel_left₀ (show (q ξ : ℂ) ≠ 0 by exact_mod_cast (hq ξ).ne')]
  refine ⟨A,D,Λ,hA,hD,?_,ha,hd,hu,?_⟩
  · intro ξ f g h
    exact hAs ξ f g fun x => h (β (α.symm x))
  · intro f g hfg ξ
    rw [← hA, ← hD, map_smul, smul_eq_mul, ha, hd, funext hfg]

end Langlands.Endoscopy.Tempered

import Langlands.Global.AdelicIntertwiningOperator
import Langlands.GroupScheme.Rational.StandardLeviTorusFactor
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Weyl representatives normalizing a maximal split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable {F : Type u} [Field F] [NumberField F]
  {G P M Q M' : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
/-- Let `i : T → G` be a monomorphism that is a maximal split torus of `G`, affine over `F`, and
let `(w, c)` be a Weyl conjugation from `(P, M)` to `(Q, M')`, where `l : M → P` is a rational Levi
subgroup and `l ≫ p`, `l' ≫ q` are closed subgroups of `G` with images `standardLevi i ν J` and
`standardLevi i ν J'`. Then there is a rational point `z` of `M` such that `w z` lies in
`normalizerPoints i`: the tori `T` and `w⁻¹ T w` of `M` are maximal split, hence conjugate under
`M(F)`. -/
theorem IsWeylConjugation.exists_mul_levi_mem_normalizerPoints [IsAffineHom G.X.hom]
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} {J J' : Set (characterLattice T)}
    {p : P ⟶ G} {l : M ⟶ P} {q : Q ⟶ G} {l' : M' ⟶ Q}
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hW : IsWeylConjugation p l q l' w c) (hl : IsRationalLeviSubgroup l)
    (hlpC : IsClosedSubgroup (l ≫ p))
    (hlp : SubgroupFunctor.range (l ≫ p) = standardLevi i ν J)
    (hlqC : IsClosedSubgroup (l' ≫ q))
    (hlq : SubgroupFunctor.range (l' ≫ q) = standardLevi i ν J') :
    ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X,
      w * (z ≫ (l ≫ p).hom.hom) ∈ normalizerPoints i := by
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpC
  have : IsClosedImmersion (l' ≫ q).hom.hom.left := hlqC
  have hrepL : (standardLevi i ν J).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, hlp⟩
  have hrepL' : (standardLevi i ν J').IsRepresentedBy (l' ≫ q) :=
    ⟨Over.mono_of_mono_left _, hlq⟩
  set τ := standardLeviTorusFactor i ν J hrepL with hτdef
  have hτ : τ ≫ l ≫ p = i := standardLeviTorusFactor_comp _ _ _ hrepL
  set τ' := standardLeviTorusFactor i ν J' hrepL' with hτ'def
  have hτ' : τ' ≫ l' ≫ q = i := standardLeviTorusFactor_comp _ _ _ hrepL'
  -- the torus `w⁻¹ T w` inside `M`
  have hf : (τ' ≫ c) ≫ l ≫ p = i ≫ (G.innerIso w).inv := by
    rw [Category.assoc, hW.comp_eq]
    simp only [← Category.assoc]
    rw [Category.assoc τ', hτ']
  have hτmax : IsMaximalSplitTorus τ := by
    apply IsMaximalSplitTorus.of_comp hlpC
    rw [hτ]
    exact hi
  have hfmax : IsMaximalSplitTorus (τ' ≫ c) := by
    apply IsMaximalSplitTorus.of_comp hlpC
    rw [hf]
    exact hi.comp_iso (G.innerIso w).symm
  obtain ⟨z, e, hze⟩ :=
    (maximalSplitTorusConjugacy F M hl.isConnectedReductive).1 T T τ (τ' ≫ c) hτmax hfmax
  refine ⟨z, ?_⟩
  have hconj : i ≫ (G.innerIso (w * (z ≫ (l ≫ p).hom.hom))).hom = e.hom ≫ i := by
    have h1 := congrArg (· ≫ (l ≫ p)) hze
    simp only [Category.assoc] at h1
    rw [innerIso_hom_comp, ← Category.assoc, hτ] at h1
    rw [innerIso_mul_hom, ← Category.assoc, h1]
    have h2 := congrArg (· ≫ (G.innerIso w).hom) hf
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    simp only [Category.assoc]
    rw [h2]
  let e' : T ≅ T :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  exact ⟨e', hconj⟩

end Langlands.Global.AdelicGroupPoints

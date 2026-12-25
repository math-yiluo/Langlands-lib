import Langlands.Stabilization.Geometric.UnipotentTestReturn
import Langlands.Stabilization.Geometric.UnipotentProjectionProof
import Langlands.Stabilization.Geometric.UnipotentMeasureSplittingProof

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s q

namespace Langlands.Stabilization.Geometric

/-- An elliptic product over a unipotent index belongs to the identity
part at the enlarged set. At all other products in the row both the
elliptic coefficient and the projected orbital measures vanish. -/
private theorem project_unipotent_product
    {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) {B : Type t} [Fintype B] (P : Y.D.UnipotentLifts B)
    (a : B → ℂ) (p : A.ζ.Part S) (hp : A.ζ.IsUnipotentPart S p)
    (hY : Y.C.EllipticInputs) (hI : Y.IdentityProducts)
    (h : ∀ f, (Y.C.ellipticVector p).val f = ∑ x, a x * OrbitalLift.value (P.measure x) f)
    (e : A.D.Γ) (he : e ∈ A.D.Γunip) (k : A.Z.unramifiedClasses A.V S) :
    P.ProjectsAt Y.C a (Y.I.product e k) := by
  by_cases hu : Y.I.product e k ∈ Y.D.Γunip
  · exact ((unipotentMeasureCoordinates P a p hp).2 Y.C).mp h _ hu
  have hz : Y.C.aEll (Y.I.product e k) = 0 := by
    by_contra hn
    exact hu (hI e he k (hY.1 _ hn).1)
  unfold DistributionBasis.UnipotentLifts.ProjectsAt
  rw [hz]
  symm
  refine Finset.sum_eq_zero fun b _ => ?_
  have hne : Y.D.orbital (P.rep b).orbitalClass ≠ Y.I.product e k :=
    fun hb => hu (hb ▸ P.unip b)
  simp [DistributionBasis.UnipotentLifts.coord, hne]

/-- The elliptic vector identities and the individual tensor identities
suffice to project the unipotent return relation. -/
theorem unipotentTestReturn : UnipotentTestReturnStatement.{u,v,w,r,t,s,q} := by
  rintro F _ _ _ A S L X W p E B _ P a C _ Q b ρ ind H _ U d σ j hp hY hZ ha hb hd
    hr hQ hU ht hs ⟨p', n⟩ hγ
  have he : p' = p := ((A.D.mem_Γunip_iff_part _).mp hγ).unique hp
  subst p'
  refine unipotentProjection X W ⟨⟨p, n⟩, hγ⟩ P a Q b ρ ind U d σ j
    (((unipotentMeasureCoordinates P a p hp).2 A.C).mp ha _ hγ) hY hZ
    (project_unipotent_product X.full Q.toUnipotentLifts b E.full E.full_unip hY
      E.full_products hb _ hγ) ?_ hr ?_ ?_
  · intro i e hres
    have hne : (L.levi i).indΓ e p ≠ 0 := by
      intro h0
      apply hres
      change (A.D.A p).repr ((L.levi i).indΓ e p) n = 0
      rw [h0, map_zero, Finsupp.zero_apply]
    exact project_unipotent_product (X.sub i) (U i).toUnipotentLifts (d i) (E.sub i)
      (E.sub_unip i) (hZ i) (E.sub_products i) (hd i) e (E.induction i e hne)
  · intro y
    exact ((unipotentMeasureSplitting P (ind y) (ρ y) p hp).1 X.full Q y X.unit
      (hQ y)).mp (ht y) n
  · intro i y
    obtain ⟨g, hg, h⟩ := hs i y
    exact ((unipotentMeasureSplitting P (j i y) (σ i y) p hp).2 (L.levi i) (X.sub i)
      (U i) y (X.r i ((U i).added y)) g hg (hU i y)).mp h n

end Langlands.Stabilization.Geometric

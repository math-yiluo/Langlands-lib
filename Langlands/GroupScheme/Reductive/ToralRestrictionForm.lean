import Langlands.GroupScheme.Torus.ToralCoordinates
import Langlands.GroupScheme.Lie.BilinearFormExtensionInvariance
import Langlands.GroupScheme.Lie.InvariantSecondForm
import Langlands.GroupScheme.Reductive.InvariantFormRoots
import Langlands.Ngo.ChevalleyTorus
import Langlands.Ngo.PrincipalHeightProof

/-! # Restriction of an invariant form to the toral Lie algebra

Let `G` be a split connected reductive group over a field `k` with a split pinning `p`, whose
maximal torus is `T`. Through the toral coordinates of `Langlands.GroupScheme.ToralCoordinates`,
the Lie algebra of `T` is `Hom(X^*(T), k)`. A bilinear form `D` on `Lie(G)(k)` restricts to a
bilinear form `toralForm p D` on `Hom(X^*(T), k)`. This file shows that the restriction of an
`Ad(G(k))`-invariant form is invariant under the Weyl group of the root datum of `p`, and that
the restriction of a symmetric nondegenerate form invariant under the bracket is
nondegenerate (in characteristic zero). It also shows that over an infinite field an
`Ad(G(k))`-invariant form on the Lie algebra of a connected reductive group is invariant under
the bracket. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.ToralRestrictionForm

open Langlands.GroupScheme.Lie Langlands.GroupScheme.ToralCoordinates

section Bracket

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

set_option maxHeartbeats 2000000 in
/-- **Bracket invariance.** Over an infinite field, a bilinear form on the Lie algebra of a
connected reductive group that is invariant under `Ad(G(k))` is invariant under the bracket. -/
theorem lie_invariant_of_adjoint [Infinite k] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (D : LinearMap.BilinForm k (Additive (lieKernel G k)))
    (hD : ∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
      D (adjoint G k g x) (adjoint G k g y) = D x y)
    (z x y : Additive (lieKernel G k)) : D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0 := by
  have h := formExtension_adjoint D hG hD (DualNumber k) z.toMul.val
    (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) x)
    (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) y)
  rw [InvariantSecondForm.adjoint_firstOrder G z x,
    InvariantSecondForm.adjoint_firstOrder G z y] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [formExtension_base, formExtension_base, formExtension_base, formExtension_base] at h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h2
  linear_combination h2

end Bracket

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

/-- The toral vectors of a split pinning, in toral coordinates: the vector of `Lie(G)(k)` coming
from the tangent vector of the torus whose character differentials are `U`. -/
def toralEmbedding : (characterLattice p.torus →+ k) →ₗ[k] Additive (lieKernel G k) :=
  haveI : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  (targetMapLinear p.inclusion k).comp (toralCoordEquiv p.isSplitTorus).symm.toLinearMap

/-- The toral embedding of `U` is the toral vector of any tangent vector with coordinates `U`. -/
theorem toralEmbedding_eq (ξ : lieKernel p.torus.toGrp k) (U : characterLattice p.torus →+ k)
    (hU : ∀ χ, (characterValue χ ξ.val : DualNumber k).snd = U χ) :
    toralEmbedding p U = Ngo.toralVector p ξ := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have hξ : (toralCoordEquiv p.isSplitTorus).symm U = Additive.ofMul ξ := by
    apply (toralCoordEquiv p.isSplitTorus).injective
    rw [LinearEquiv.apply_symm_apply]
    exact AddMonoidHom.ext fun χ => (hU χ).symm
  change targetMapLinear p.inclusion k ((toralCoordEquiv p.isSplitTorus).symm U) = _
  rw [hξ]
  rfl

/-- Every toral vector is a toral embedding. -/
theorem toralVector_eq (ξ : lieKernel p.torus.toGrp k) :
    Ngo.toralVector p ξ = toralEmbedding p (coord ξ) :=
  (toralEmbedding_eq p ξ (coord ξ) fun _ => rfl).symm

/-- The toral embedding is injective. -/
theorem toralEmbedding_injective : Function.Injective (toralEmbedding p) := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  intro U V h
  apply (toralCoordEquiv p.isSplitTorus).symm.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  have he := congrArg (fun v : Additive (lieKernel G k) => v.toMul.val) h
  exact (cancel_mono p.inclusion.hom.hom).mp he

/-- The toral vectors are exactly the vectors of weight zero for the maximal torus. -/
theorem range_toralEmbedding [LocallyOfFiniteType G.X.hom] :
    LinearMap.range (toralEmbedding p) = weightSpace p.inclusion 0 := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  rw [← Ngo.principalGrade_zero_eq_weightSpace p, Ngo.principalGrade, ite_eq_left rfl,
    SubgroupFunctor.lie_eq_range (SubgroupFunctor.range p.inclusion) k p.inclusion
      ⟨inferInstance, rfl⟩]
  apply le_antisymm
  · rintro _ ⟨U, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨ξ, rfl⟩
    refine ⟨toralCoord p.torus ξ, ?_⟩
    rw [toralEmbedding_eq p ξ.toMul (toralCoord p.torus ξ) fun _ => rfl]
    rfl

/-- The restriction of a bilinear form on `Lie(G)(k)` to the toral Lie algebra, in toral
coordinates. -/
def toralForm (D : LinearMap.BilinForm k (Additive (lieKernel G k))) :
    LinearMap.BilinForm k (characterLattice p.torus →+ k) :=
  D.compl₁₂ (toralEmbedding p) (toralEmbedding p)

theorem toralForm_apply (D : LinearMap.BilinForm k (Additive (lieKernel G k)))
    (U V : characterLattice p.torus →+ k) :
    toralForm p D U V = D (toralEmbedding p U) (toralEmbedding p V) := rfl

/-- The toral form on the coordinates of two tangent vectors of the torus is the form on their
toral vectors. -/
theorem toralForm_toralVector (D : LinearMap.BilinForm k (Additive (lieKernel G k)))
    (ξ ζ : lieKernel p.torus.toGrp k) (U V : characterLattice p.torus →+ k)
    (hU : ∀ χ, (characterValue χ ξ.val : DualNumber k).snd = U χ)
    (hV : ∀ χ, (characterValue χ ζ.val : DualNumber k).snd = V χ) :
    toralForm p D U V = D (Ngo.toralVector p ξ) (Ngo.toralVector p ζ) := by
  rw [toralForm_apply, toralEmbedding_eq p ξ U hU, toralEmbedding_eq p ζ V hV]

theorem toralForm_isSymm {D : LinearMap.BilinForm k (Additive (lieKernel G k))} (hD : D.IsSymm) :
    (toralForm p D).IsSymm :=
  ⟨fun U V => hD.eq (toralEmbedding p U) (toralEmbedding p V)⟩

/-- **Weyl invariance.** The toral restriction of an `Ad(G(k))`-invariant form is invariant under
the Weyl group of the root datum of the pinning. -/
theorem toralForm_weyl {D : LinearMap.BilinForm k (Additive (lieKernel G k))}
    (hD : ∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
      D (adjoint G k g x) (adjoint G k g y) = D x y)
    (w : p.rootDatum.weylGroup) (U V : characterLattice p.torus →+ k) :
    toralForm p D (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = toralForm p D U V := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : RootPairing.Equiv.weightHom p.rootDatum w.val ∈ weylImage p.inclusion := by
    rw [himage]
    exact Subgroup.mem_map.mpr ⟨w.val, w.property, rfl⟩
  obtain ⟨n, hn⟩ := hmem
  have hw : ∀ χ : characterLattice p.torus, w • χ = (normalizingAut p.inclusion n).inv ≫ χ :=
    fun χ => DFunLike.congr_fun hn.symm χ
  obtain ⟨e, he, -⟩ := Ngo.toralTangent k p.torus p.isSplitTorus
  let ξ := ((toralCoordEquiv p.isSplitTorus).symm U).toMul
  let ζ := ((toralCoordEquiv p.isSplitTorus).symm V).toMul
  have hU : ∀ χ, (characterValue χ ξ.val : DualNumber k).snd = U χ :=
    characterValue_toralCoordEquiv_symm p.isSplitTorus U
  have hV : ∀ χ, (characterValue χ ζ.val : DualNumber k).snd = V χ :=
    characterValue_toralCoordEquiv_symm p.isSplitTorus V
  obtain ⟨ξ', hξ', hξa⟩ := Ngo.Chevalley.normalizer_action p n w hw (he k ξ)
  obtain ⟨ζ', hζ', hζa⟩ := Ngo.Chevalley.normalizer_action p n w hw (he k ζ)
  have hU' : ∀ χ, (characterValue χ ξ'.val : DualNumber k).snd =
      U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom χ := by
    intro χ
    rw [← hξ' χ, AlgHom.comp_apply, Ngo.toralAction_linear, he k ξ, hU]
    rfl
  have hV' : ∀ χ, (characterValue χ ζ'.val : DualNumber k).snd =
      V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom χ := by
    intro χ
    rw [← hζ' χ, AlgHom.comp_apply, Ngo.toralAction_linear, he k ζ, hV]
    rfl
  rw [toralForm_toralVector p D ξ' ζ' _ _ hU' hV', toralForm_toralVector p D ξ ζ U V hU hV,
    ← hξa, ← hζa, hD]

/-- **Nondegeneracy.** In characteristic zero, the toral restriction of a symmetric
nondegenerate form invariant under the bracket is nondegenerate. -/
theorem toralForm_nondegenerate [CharZero k] [LocallyOfFiniteType G.X.hom]
    {D : LinearMap.BilinForm k (Additive (lieKernel G k))} (hDs : D.IsSymm)
    (hD : D.Nondegenerate) (hlie : ∀ z x y : Additive (lieKernel G k), D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0) :
    (toralForm p D).Nondegenerate := by
  classical
  have hsep : (toralForm p D).SeparatingLeft := by
    intro U hU
    have hx : toralEmbedding p U ∈ weightSpace p.inclusion 0 := by
      rw [← range_toralEmbedding p]
      exact LinearMap.mem_range_self _ U
    have hall : ∀ y, D (toralEmbedding p U) y = 0 := by
      intro y
      have hy : y ∈ ⨆ a, weightSpace p.inclusion a := by
        rw [(isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
          p.inclusion).submodule_iSup_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun y => D (toralEmbedding p U) y = 0) hy
        (fun a y hy => ?_) (map_zero _) (fun y z hy hz => by
          change D (toralEmbedding p U) (y + z) = 0
          rw [map_add, hy, hz, add_zero])
      by_cases ha : a = 0
      · subst ha
        rw [← range_toralEmbedding p] at hy
        obtain ⟨V, rfl⟩ := hy
        exact hU V
      · exact InvariantFormRoots.orth p.isSplitTorus p.inclusion D hlie hx hy
          (by rwa [zero_add])
    exact toralEmbedding_injective p ((hD.1 _ hall).trans (map_zero _).symm)
  exact ⟨hsep, fun V hV => hsep V fun U => by
    rw [(toralForm_isSymm p hDs).eq]
    exact hV U⟩

/-- Two symmetric adjoint-invariant forms are equal if they agree on all pairs of toral
vectors of a split pinning. -/
theorem eq_of_toralVector [CharZero k] [Infinite k] [LocallyOfFiniteType G.X.hom]
    {D E : LinearMap.BilinForm k (Additive (lieKernel G k))} (hDs : D.IsSymm) (hEs : E.IsSymm)
    (hD : ∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
      D (adjoint G k g x) (adjoint G k g y) = D x y)
    (hE : ∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
      E (adjoint G k g x) (adjoint G k g y) = E x y)
    (h : ∀ ξ ζ : lieKernel p.torus.toGrp k,
      D (Ngo.toralVector p ξ) (Ngo.toralVector p ζ) =
        E (Ngo.toralVector p ξ) (Ngo.toralVector p ζ)) : D = E := by
  have hD' := lie_invariant_of_adjoint p.isConnectedReductive D hD
  have hE' := lie_invariant_of_adjoint p.isConnectedReductive E hE
  apply sub_eq_zero.mp
  refine InvariantFormRoots.eq_zero_of_toral p.isConnectedReductive p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum (D - E)
    ⟨fun x y => by simp only [LinearMap.sub_apply, hDs.eq x y, hEs.eq x y]⟩ ?_ ?_
  · intro z x y
    simp only [LinearMap.sub_apply]
    linear_combination hD' z x y - hE' z x y
  · intro x hx y hy
    rw [← range_toralEmbedding p] at hx hy
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨V, rfl⟩ := hy
    have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
    obtain ⟨ξ, rfl⟩ := (toralCoordEquiv p.isSplitTorus).surjective U
    obtain ⟨ζ, rfl⟩ := (toralCoordEquiv p.isSplitTorus).surjective V
    change (D - E) (toralEmbedding p (coord ξ.toMul)) (toralEmbedding p (coord ζ.toMul)) = 0
    rw [← toralVector_eq, ← toralVector_eq]
    exact sub_eq_zero.mpr (h ξ.toMul ζ.toMul)

end Langlands.GroupScheme.ToralRestrictionForm

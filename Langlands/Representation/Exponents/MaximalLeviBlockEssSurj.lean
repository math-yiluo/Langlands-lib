import Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof
import Langlands.Representation.Exponents.NestedLeviJacquetExponents
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! # Essential surjectivity of induction onto a block

Supporting conditional lemma for Renard VII.1.3, Corollary (iii): every object `Y` of the
`G(F)`-block is isomorphic to `i_P^G X` with `X` the block part of `r_P Y`. The block is
abstract here: the inputs are the block splitting of `M(F)`-representations, the counit
properties of the Frobenius adjunction on the `M(F)`-block, the detection property (ii) and
the fact that induction maps the `M(F)`-block into the `G(F)`-block.
-/

noncomputable section

universe u v uG uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- If `i : A ⟶ Z` is injective and `i ≫ π = 0`, every subquotient of `A` is a subquotient of
the kernel of `π`. -/
theorem isSubquotient_kernel_of_comp_eq_zero {A Z X : SmoothRep.{0, uG, uV} ℂ G}
    (i : A ⟶ Z) (hi : Function.Injective (hom i)) (π : Z ⟶ X)
    (h : ∀ a : A, hom π (hom i a) = 0) {σ : SmoothRep.{0, uG, uV} ℂ G}
    (hσ : IsSubquotient σ A) : IsSubquotient σ (kernel π) := by
  let j : A.representation.IntertwiningMap (kernel π).representation :=
    { toLinearMap := (hom i).toLinearMap.codRestrict (hom π).ker.toSubmodule (fun a => h a)
      isIntertwining' := fun g => by
        ext a
        exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (hom i) g a) }
  refine smoothSubquotientTransitivity ℂ G _ _ _ hσ
    (IsSubrepresentation.isSubquotient ⟨ofHom j, ?_⟩)
  intro a b hab
  exact hi (congrArg Subtype.val hab)

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]

/-- Renard VII.1.3, Corollary (iii), essential surjectivity, for an abstract block. Fix a
predicate `Twist` on smooth representations of `M(F)` and object properties `InBlockM`,
`InBlockG`. Assume:

* `hclosed`: `InBlockG` is closed under subquotients;
* `hii`: every nonzero `Y` in `InBlockG` has an irreducible `Twist` subquotient of `r_P Y`;
* `ha`: `i_P` maps `InBlockM` into `InBlockG`;
* `hB1`: every `Z` has a surjection `π : Z ⟶ X` onto some `X` in `InBlockM` whose kernel has
  no irreducible `Twist` subquotient;
* `hε`: for `X` in `InBlockM`, the Frobenius counit `ε : r_P i_P X ⟶ X` (evaluation at `1`)
  is surjective, and every intertwiner from its kernel to an object of `InBlockM` is zero.

Then every `Y` in `InBlockG` is isomorphic to `i_P X` for some `X` in `InBlockM`. -/
theorem leviInduction_essSurj_of_blockInputs
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r)),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ (Twist : SmoothRep.{0, u, max u v} ℂ (rationalPoints M) → Prop)
        (InBlockM : ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M)))
        (InBlockG : ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints G))),
        (∀ Y Y' : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), InBlockG Y →
          SmoothRep.IsSubquotient Y' Y → InBlockG Y') →
        (∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), InBlockG Y → Nontrivial Y →
          ∃ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), σ.IsIrreducible ∧
            SmoothRep.IsSubquotient σ ((leviJacquetFunctor p l r hp hr hl hmul).obj Y) ∧
              Twist σ) →
        (∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X →
          InBlockG ((leviInductionFunctor p l r hp hr hl hmul).obj X)) →
        (∀ Z : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
          ∃ (X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) (π : Z ⟶ X), InBlockM X ∧
            Function.Surjective (SmoothRep.hom π) ∧
            ∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), σ.IsIrreducible →
              SmoothRep.IsSubquotient σ (SmoothRep.kernel π) → ¬ Twist σ) →
        (∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X →
          ∀ ε : (leviJacquetFunctor p l r hp hr hl hmul).obj
              ((leviInductionFunctor p l r hp hr hl hmul).obj X) ⟶ X,
            (∀ f : (leviInductionFunctor p l r hp hr hl hmul).obj X,
              SmoothRep.hom ε (Jacquet.Localization.mk
                  ((leviInductionFunctor p l r hp hr hl hmul).obj X).representation
                  (pointImage (r ≫ p)) 1 f) =
                Induction.eval (pointImage p)
                  (inducingRepresentation
                    (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
                    (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
                    (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X))
                  f 1) →
            Function.Surjective (SmoothRep.hom ε) ∧
              ∀ X' : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X' →
                ∀ (g : SmoothRep.kernel ε ⟶ X') (x : SmoothRep.kernel ε),
                  SmoothRep.hom g x = 0) →
        ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), InBlockG Y →
          ∃ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), InBlockM X ∧
            Nonempty ((leviInductionFunctor p l r hp hr hl hmul).obj X ≅ Y) := by
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U p l r hp hl hr hmul
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro Twist InBlockM InBlockG hclosed hii ha hB1 hε Y hY
  classical
  -- the block part `X` of `r_P Y`, and the adjunct `eta : Y → i_P X` of the projection
  obtain ⟨X, π, hX, hπs, hπk⟩ := hB1 ((leviJacquetFunctor p l r hp hr hl hmul).obj Y)
  obtain ⟨E, hE⟩ := leviFrobeniusReciprocity.{u, max u v, max u v} k G hG P M U p l r hp hl hr
    hmul Y X
  let eta := E.symm (SmoothRep.hom π)
  have hEeta : E eta = SmoothRep.hom π := E.apply_symm_apply _
  -- the counit `ε : r_P i_P X → X`
  obtain ⟨EX, hEX⟩ := leviFrobeniusReciprocity.{u, max u v, max u v} k G hG P M U p l r hp hl
    hr hmul ((leviInductionFunctor p l r hp hr hl hmul).obj X) X
  let ε : (leviJacquetFunctor p l r hp hr hl hmul).obj
      ((leviInductionFunctor p l r hp hr hl hmul).obj X) ⟶ X :=
    SmoothRep.ofHom (EX (Representation.IntertwiningMap.id _))
  obtain ⟨hεs, hεk⟩ := hε X hX ε (fun f => hEX _ f)
  -- naturality: `π = ε ∘ r_P eta`
  have hnat : ∀ z, SmoothRep.hom π z = SmoothRep.hom ε
      (SmoothRep.hom ((leviJacquetFunctor p l r hp hr hl hmul).map (SmoothRep.ofHom eta)) z) := by
    intro z
    obtain ⟨y, rfl⟩ := Jacquet.Localization.mk_surjective Y.representation
      (pointImage (r ≫ p)) 1 z
    rw [← hEeta, hE eta y]
    exact (hEX (Representation.IntertwiningMap.id _) (eta y)).symm
  -- `eta` is injective, by (ii) and the splitting
  have hinj : Function.Injective eta := by
    let K := SmoothRep.kernel (SmoothRep.ofHom eta)
    have hK : Subsingleton K := by
      by_contra hnt
      have hKnt : Nontrivial K := not_subsingleton_iff_nontrivial.mp hnt
      have hKG : InBlockG K := hclosed Y K hY
        (SmoothRep.subrepresentation_isSubrepresentation _).isSubquotient
      obtain ⟨σ, hσ, hσK, hσt⟩ := hii K hKG hKnt
      refine hπk σ hσ ?_ hσt
      refine SmoothRep.isSubquotient_kernel_of_comp_eq_zero
        ((leviJacquetFunctor p l r hp hr hl hmul).map (SmoothRep.kernelι (SmoothRep.ofHom eta)))
        (leviJacquetFunctor_map_injective p l r hp hl hr hmul _
          (SmoothRep.subtype_injective _ _)) π ?_ hσK
      intro z
      obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective K.representation
        (pointImage (r ≫ p)) 1 z
      change SmoothRep.hom π (Jacquet.Localization.mk Y.representation (pointImage (r ≫ p)) 1
        x.val) = 0
      rw [← hEeta, hE eta]
      have hx : eta x.val = 0 := x.property
      rw [hx]
      rfl
    intro a b hab
    have hmem : a - b ∈ (SmoothRep.hom (SmoothRep.ofHom eta)).ker := by
      change eta (a - b) = 0
      rw [map_sub, hab, sub_self]
    have h0 := congrArg Subtype.val (@Subsingleton.elim _ hK ⟨a - b, hmem⟩ 0)
    exact sub_eq_zero.mp h0
  -- `eta` is surjective, by (a), (ii) and the counit
  have hsurj : Function.Surjective eta := by
    let C := SmoothRep.cokernel (SmoothRep.ofHom eta)
    let q := SmoothRep.cokernelπ (SmoothRep.ofHom eta)
    have hq0 : ∀ y : Y, SmoothRep.hom q (eta y) = 0 := fun y =>
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
    have hC : Subsingleton C := by
      by_contra hnt
      have hCnt : Nontrivial C := not_subsingleton_iff_nontrivial.mp hnt
      have hCG : InBlockG C := hclosed _ C (ha X hX)
        (SmoothRep.IsQuotient.isSubquotient ⟨q, SmoothRep.mkQ_surjective _ _⟩)
      obtain ⟨σ, hσ, hσC, hσt⟩ := hii C hCG hCnt
      -- the block part `XC` of `r_P C`
      obtain ⟨XC, πC, hXC, -, hπCk⟩ := hB1 ((leviJacquetFunctor p l r hp hr hl hmul).obj C)
      -- `r_P C` is a quotient of `ker ε`
      let g := SmoothRep.kernelι ε ≫ (leviJacquetFunctor p l r hp hr hl hmul).map q
      have hgs : Function.Surjective (SmoothRep.hom g) := by
        intro c
        obtain ⟨c', rfl⟩ := Jacquet.Localization.mk_surjective C.representation
          (pointImage (r ≫ p)) 1 c
        obtain ⟨f, rfl⟩ := SmoothRep.mkQ_surjective _ _ c'
        let w : (leviJacquetFunctor p l r hp hr hl hmul).obj
            ((leviInductionFunctor p l r hp hr hl hmul).obj X) :=
          Jacquet.Localization.mk ((leviInductionFunctor p l r hp hr hl hmul).obj X).representation
            (pointImage (r ≫ p)) 1 f
        obtain ⟨z, hz⟩ := hπs (SmoothRep.hom ε w)
        let z' := SmoothRep.hom ((leviJacquetFunctor p l r hp hr hl hmul).map
          (SmoothRep.ofHom eta)) z
        have hz' : SmoothRep.hom ε z' = SmoothRep.hom ε w := by rw [← hnat z, hz]
        have hqz : SmoothRep.hom ((leviJacquetFunctor p l r hp hr hl hmul).map q) z' = 0 := by
          obtain ⟨y, rfl⟩ := Jacquet.Localization.mk_surjective Y.representation
            (pointImage (r ≫ p)) 1 z
          change Jacquet.Localization.mk C.representation (pointImage (r ≫ p)) 1
            (SmoothRep.hom q (eta y)) = 0
          rw [hq0 y, map_zero]
        refine ⟨⟨w - z', ?_⟩, ?_⟩
        · change SmoothRep.hom ε (w - z') = 0
          rw [map_sub, hz', sub_self]
        · change SmoothRep.hom ((leviJacquetFunctor p l r hp hr hl hmul).map q) (w - z') = _
          rw [map_sub, hqz, sub_zero]
          rfl
      -- so the projection of `r_P C` onto its block part vanishes, by the counit hypothesis
      have hπC0 : ∀ c, SmoothRep.hom πC c = 0 := by
        intro c
        obtain ⟨x, rfl⟩ := hgs c
        exact hεk XC hXC (g ≫ πC) x
      -- hence `σ` lies in the twist-free kernel of `πC`
      exact hπCk σ hσ (SmoothRep.isSubquotient_kernel_of_comp_eq_zero (𝟙 _) (fun _ _ h => h) πC
        hπC0 hσC) hσt
    intro f
    have h0 : SmoothRep.hom q f = 0 := @Subsingleton.elim _ hC _ _
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    exact ⟨y, hy⟩
  exact ⟨X, hX, ⟨(SmoothRep.mkIso (eta.ofBijective ⟨hinj, hsurj⟩)).symm⟩⟩

end Langlands.Aubert.General.RepresentedParabolic

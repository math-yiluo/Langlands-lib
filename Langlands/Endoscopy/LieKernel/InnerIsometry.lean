import Langlands.Endoscopy.LieKernel.TwistPairing
import Langlands.Endoscopy.LieTrace.CartanChart

/-! # Isometries of centralizers from inner identifications of tori

Let `φ : G_K ≅ S_K` be an isomorphism of base changes inducing `ψ : G(K) ≃* S(K)`, `B` an
`Ad(G(F))`-invariant form on the Lie algebra of `G` over `F`, and `D` a form on the Lie algebra
of `S` over `F` whose extension to `K` is the transport of `B` along `φ`. If the tori of charts
`X` of `x ∈ Lie(G)` and `Z` of `z ∈ Lie(S)` are identified by `a` and, on `K`-points,
`Z.i ∘ a = Ad(c) ∘ ψ ∘ X.i` for some `c ∈ S(K)`, then the identification of the centralizers of
`x` and `z` induced by `a` carries `B` to `D` (`RegularChart.isometry_of_inner`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.Lie
open Langlands.Endoscopy.LieTrace Langlands.Endoscopy.Weighted
  Langlands.Endoscopy.Weighted.RationalLie
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

variable {G S : GroupScheme (Spec (CommRingCat.of F))}

variable (K) in
/-- The base change of a smooth group scheme over `F` to a field extension `K` is reduced. -/
theorem isReduced_baseChange_of_smooth (M : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth M.X.hom] : IsReduced ((BC).obj M).X.left := by
  have : Smooth ((BC).obj M).X.hom := by
    change Smooth (pullback.snd M.X.hom (algebraBaseMap F K))
    exact MorphismProperty.pullback_snd _ _ inferInstance
  exact Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
    ((BC).obj M).X.hom

/-- The rational form of `dg = Ad(c) ∘ dφ ∘ df`: for `t` in the Lie algebra of `T` over `F`, the
image of `dg(t)` over `K` is `Ad(c)(dφ(df(t)))`, when `g(t) = c ψ(f(t)) c⁻¹` on `K`-points. -/
theorem lieKernelMapLinear_targetMapLinear_eq {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom T.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType T.X.hom] [IsReduced ((BC).obj T).X.left]
    [IsAlgClosed K] (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (f : T ⟶ G) (g : T ⟶ S) (c : S.affinePoints (CommAlgCat.of F K))
    (h : ∀ t : T.affinePoints (CommAlgCat.of F K),
      affinePointsTarget T g (CommAlgCat.of F K) t =
        c * ψ (affinePointsTarget T f (CommAlgCat.of F K) t) * c⁻¹)
    (t : Additive (lieKernel T F)) :
    lieKernelMapLinear S (Algebra.ofId F K) (Lie.targetMapLinear g F t) =
      adjoint S K c (baseChangeIsoDifferential F K φ
        (lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear f F t))) := by
  rw [← lieKernelHomLinear_map, ← lieKernelHomLinear_map]
  exact targetMapLinear_eq_adjoint_baseChangeIsoDifferential φ ψ hψ f g c h _

end Langlands.Endoscopy.LieKernel

namespace Langlands.Endoscopy.LieTrace

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.Lie
open Langlands.Endoscopy.LieKernel Langlands.Endoscopy.Weighted
  Langlands.Endoscopy.Weighted.RationalLie
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

variable {G S : GroupScheme (Spec (CommRingCat.of F))}

/-- The torus of a chart is smooth. -/
theorem RegularChart.smooth [IsAffineHom G.X.hom] {x : Space G} (X : RegularChart x) :
    Smooth X.T.toGrp.X.hom :=
  X.maximal.1.isConnectedReductive_of_fieldSplitting.smooth

variable (K) in
/-- The base change of the torus of a chart to a field extension is reduced. -/
theorem RegularChart.isReduced_baseChange [IsAffineHom G.X.hom] {x : Space G} (X : RegularChart x) :
    IsReduced ((BC).obj X.T.toGrp).X.left := by
  have := X.smooth
  exact isReduced_baseChange_of_smooth K X.T.toGrp

/-- If on `K`-points the identification `a` of the tori of two charts is the twist `ψ` followed
by conjugation by `c`, then the identification of centralizers induced by `a` carries `B` to any
form `D` over `F` whose extension to `K` is the transport of `B` along `φ`. -/
theorem RegularChart.isometry_of_inner [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [Infinite F] [IsAlgClosed K]
    (hG : IsConnectedReductive G) (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (hB : ∀ (g : Lie.AffinePoints G F) (x y : Additive (lieKernel G F)),
      B (adjoint G F g x) (adjoint G F g y) = B x y)
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (D : LinearMap.BilinForm F (Additive (lieKernel S F)))
    (hD : formExtension D K = transportedForm B φ)
    {x : Space G} {z : Space S} (X : RegularChart x) (Z : RegularChart z) (a : X.T ≅ Z.T)
    (c : S.affinePoints (CommAlgCat.of F K))
    (h : ∀ t : affinePoints X.T.toGrp (CommAlgCat.of F K),
      affinePointsTarget Z.T.toGrp Z.i (CommAlgCat.of F K)
          (affinePointsTarget X.T.toGrp (CommGroupScheme.groupHom a.hom) (CommAlgCat.of F K) t) =
        c * ψ (affinePointsTarget _ X.i (CommAlgCat.of F K) t) * c⁻¹) :
    ∃ e : Cartan G x ≃ₗ[F] Cartan S z, X.Induces Z a e ∧
      ∀ v w, D (e v).val (e w).val = B v.val w.val := by
  have := X.isAffineHom
  have := Z.isAffineHom
  have := X.smooth
  have := X.isReduced_baseChange K
  obtain ⟨e, he⟩ := X.exists_induces Z a
  refine ⟨e, he, fun v w => ?_⟩
  have hg : ∀ t : affinePoints X.T.toGrp (CommAlgCat.of F K),
      affinePointsTarget X.T.toGrp (CommGroupScheme.groupHom a.hom ≫ Z.i) (CommAlgCat.of F K) t =
        c * ψ (affinePointsTarget _ X.i (CommAlgCat.of F K) t) * c⁻¹ := fun t => by
    rw [← h t]
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have key : ∀ u : Cartan G x, lieKernelMapLinear S (Algebra.ofId F K) (e u).val =
      adjoint S K c (baseChangeIsoDifferential F K φ
        (lieKernelMapLinear G (Algebra.ofId F K) u.val)) := by
    intro u
    obtain ⟨t, ht1, ht2⟩ := he u
    have h1 : u.val = Lie.targetMapLinear X.i F (Additive.ofMul t) :=
      congrArg Additive.ofMul ht1.symm
    have h2 : (e u).val =
        Lie.targetMapLinear (CommGroupScheme.groupHom a.hom ≫ Z.i) F (Additive.ofMul t) := by
      rw [Lie.targetMapLinear_comp]
      exact congrArg Additive.ofMul ht2.symm
    rw [h1, h2]
    exact lieKernelMapLinear_targetMapLinear_eq φ ψ hψ X.i _ c hg _
  apply (algebraMap F K).injective
  rw [← formExtension_base D K, ← formExtension_base B K, key, key, hD,
    transportedForm_adjoint hG B hB φ ψ hψ, transportedForm_differential]

end Langlands.Endoscopy.LieTrace
